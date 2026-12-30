module

public import CodeCompletion.ClockFinite

/-! # A single finite Boolean table as input

For any finite index type K the list of arrows is fixed. Each column key
is either a flag or one bit at one of the four ports. The transition table
of the machine and its input affect only the computed Boolean table and
the finite index type. The semantics does not mention a machine, its
input, or any decoder.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion.Clock.Post
open Turing

variable {I J K : Type*} [Fintype I] [AddCommGroup I] [Fintype J] [AddCommGroup J]

/-- Satisfaction of a finite table and the fixed family of arrows. -/
structure Solution (I J : Type*) [Fintype I] [AddCommGroup I] [Fintype J] [AddCommGroup J]
    (T : Finset (Wire K → Bool)) where
  X : Masks I
  Y : Masks J
  bits : I → J → Wire K → Bool
  member : ∀ i j, bits i j ∈ T
  u : I → Bool
  v : J → Bool
  firstU : ∀ i j, bits i j (.inl .u) = u i
  firstV : ∀ i j, bits i j (.inl .v) = v j
  hu : ∃ i, u i
  hv : ∃ j, v j
  au : ∀ j, X.Arrow (fun i => value (u i)) (fun i => value (bits i j (.inl .ux)))
  av : ∀ i, Y.Arrow (fun j => value (v j)) (fun j => value (bits i j (.inl .vy)))
  ex : ∀ j, X.Arrow (fun i => value (bits i j (.inl .e)))
    (fun i => value (bits i j (.inl .ex)))
  ey : ∀ i, Y.Arrow (fun j => value (bits i j (.inl .e)))
    (fun j => value (bits i j (.inl .ey)))
  fixed : ∀ j, X.Arrow (fun i => value (bits i j (.inl .ey)))
    (fun i => value (bits i j (.inl .e)))
  lx : ∀ j, X.Arrow (fun i => value (bits i j (.inl .l)))
    (fun i => value (bits i j (.inl .lx)))
  ly : ∀ i, Y.Arrow (fun j => value (bits i j (.inl .l)))
    (fun j => value (bits i j (.inl .ly)))
  prev : ∀ j k, X.Arrow (fun i => value (bits i j (.inr (.prev,k))))
    (fun i => value (bits i j (.inr (.here,k))))
  succ : ∀ j k, X.Arrow (fun i => value (bits i j (.inr (.here,k))))
    (fun i => value (bits i j (.inr (.succ,k))))
  future : ∀ i k, Y.Arrow (fun j => value (bits i j (.inr (.here,k))))
    (fun j => value (bits i j (.inr (.future,k))))

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] [Fintype Γ] [Fintype Λ]
    [DecidableEq Γ] [DecidableEq Λ] {M : TM0.Machine Γ Λ} {w : List Γ}

def Display.solution (D : Display I J M w) : Solution I J (table M w) where
  X := D.X
  Y := D.Y
  bits := fun i j => observe (D.p i j)
  member := fun i j => (mem_table M w _).mpr ⟨_, D.good i j, rfl⟩
  u := D.u
  v := D.v
  firstU := D.firstU
  firstV := D.firstV
  hu := D.hu
  hv := D.hv
  au := D.au
  av := D.av
  ex := D.ex
  ey := D.ey
  fixed := D.fixed
  lx := D.lx
  ly := D.ly
  prev := by
    intro j k
    simp only [value_observe]
    exact D.prev j k
  succ := by
    intro j k
    simp only [value_observe]
    exact D.succ j k
  future := by
    intro i k
    simp only [value_observe]
    exact D.future i k

theorem Solution.halts (W : Solution I J (table M w)) :
    SubalgebraFreeness.Machine.Halts M w := by
  have ea (i : I) (j : J) := (mem_table M w _).mp (W.member i j)
  choose p hp he using ea
  apply Display.halts (I := I) (J := J)
  refine {
    X := W.X, Y := W.Y, p := p, good := hp
    u := W.u, v := W.v, hu := W.hu, hv := W.hv
    firstU := ?_, firstV := ?_, au := ?_, av := ?_, ex := ?_, ey := ?_, fixed := ?_
    lx := ?_, ly := ?_, prev := ?_, succ := ?_, future := ?_ }
  · simpa only [← he, observe] using W.firstU
  · simpa only [← he, observe] using W.firstV
  · simpa only [← he, observe] using W.au
  · simpa only [← he, observe] using W.av
  · simpa only [← he, observe] using W.ex
  · simpa only [← he, observe] using W.ey
  · simpa only [← he, observe] using W.fixed
  · simpa only [← he, observe] using W.lx
  · simpa only [← he, observe] using W.ly
  · simpa only [← he, value_observe] using W.prev
  · simpa only [← he, value_observe] using W.succ
  · simpa only [← he, value_observe] using W.future

/-- The special witness has equal orders at least two, the specified
singletons, and both marked coordinates at physical index one. -/
def Special (T : Finset (Wire K → Bool)) : Prop :=
  ∃ (n : ℕ) (_ : NeZero n), 2 ≤ n ∧ ∃ W : Solution (Fin n) (Fin n) T,
    W.X = Masks.singletons 1 ∧ W.Y = Masks.singletons 1 ∧
    W.u 1 = true ∧ W.v 1 = true

/-- The Boolean table admits an ordinary solution with no restriction
on the cycle lengths or on the real masks. -/
def Satisfiable (T : Finset (Wire K → Bool)) : Prop :=
  ∃ (n m : ℕ) (_ : NeZero n) (_ : NeZero m), Nonempty (Solution (Fin n) (Fin m) T)

theorem Special.satisfiable {T : Finset (Wire K → Bool)} (h : Special T) :
    Satisfiable T := by
  obtain ⟨n, hn, _, W, _⟩ := h
  exact ⟨n, n, hn, hn, ⟨W⟩⟩

theorem special_of_halts (h : SubalgebraFreeness.Machine.Halts M w) :
    Special (table M w) := by
  obtain ⟨n, ha⟩ := (exists_accepts_iff_halts M w).mpr h
  obtain ⟨t, he, _⟩ := (accepts_iff M w n).mp ha
  let inst : NeZero n := ⟨ha.1.ne'⟩
  refine ⟨n, inst, by omega, (Display.ofRun ha).solution, rfl, rfl, ?_, ?_⟩
  all_goals
    change Display.bit (Realization.mark (1 : Fin n)) = true
    simp [Display.bit, Realization.mark]

theorem table_iff_halts (M : TM0.Machine Γ Λ) (w : List Γ) :
    Satisfiable (table M w) ↔ SubalgebraFreeness.Machine.Halts M w := by
  constructor
  · rintro ⟨_, _, _, _, ⟨W⟩⟩
    exact W.halts
  · exact fun h => (special_of_halts h).satisfiable

end CodeCompletion.Clock.Post
