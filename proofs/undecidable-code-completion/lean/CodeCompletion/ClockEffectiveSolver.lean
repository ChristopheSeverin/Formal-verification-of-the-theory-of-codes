module

public import CodeCompletion.ClockEffectiveArrows

/-! # The finite exact-one and arrow problem

Only natural-number lists and pairs occur in the input. All marker names
are fixed. The negative semidecision obstruction is transferred to this
syntax, before introducing the grid gadgets.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective
open SubalgebraFreeness Universal Grid

structure Assignment (I J : Type) [Fintype I] [AddCommGroup I] [Fintype J] [AddCommGroup J]
    (e : Instructions) where
  X : Masks I
  Y : Masks J
  x : I → J → ℕ → Bool
  u : I → Bool
  v : J → Bool
  hu : ∃ i, u i
  hv : ∃ j, v j
  markedU : ∀ i j, x i j (marker .u) = u i
  markedV : ∀ i j, x i j (marker .v) = v j
  localTest : ∀ i j, Checks e.1 (x i j)
  along : ∀ p ∈ e.2.1, ∀ j,
    X.Arrow (fun i => value (x i j p.1)) (fun i => value (x i j p.2))
  across : ∀ p ∈ e.2.2, ∀ i,
    Y.Arrow (fun j => value (x i j p.1)) (fun j => value (x i j p.2))

def Solvable (e : Instructions) : Prop :=
  ∃ (i j : ℕ) (_ : NeZero i) (_ : NeZero j), Nonempty (Assignment (Fin i) (Fin j) e)

variable {I J : Type} [Fintype I] [AddCommGroup I] [Fintype J] [AddCommGroup J]
    {m : ℕ}

def toSolution (Z : Assignment I J (instructions m)) :
    Solution I J (table machine (Universal.input m)) := by
  have row {a b : Wire (Alphabet m)} (h : Along a b) (j : J) :=
    Z.along (key m a,key m b) ((mem_rowArrows m _).mpr ⟨a,b,h,rfl⟩) j
  have col {a b : Wire (Alphabet m)} (h : Across a b) (i : I) :=
    Z.across (key m a,key m b) ((mem_colArrows m _).mpr ⟨a,b,h,rfl⟩) i
  refine {
    X := Z.X, Y := Z.Y
    bits := fun i j => Z.x i j ∘ key m
    member := fun i j => (selector_correct m _).mp (Z.localTest i j)
    u := Z.u, v := Z.v
    hu := Z.hu, hv := Z.hv
    firstU := Z.markedU, firstV := Z.markedV
    au := ?_, av := ?_
    ex := row .diag, ey := col .diag, fixed := row .fixed
    lx := row .order, ly := col .order
    prev := fun j k => row (.prev k) j
    succ := fun j k => row (.succ k) j
    future := fun i k => col (.future k) i }
  · intro j
    have hu (i : I) : Z.x i j (key m (.inl .u)) = Z.u i := Z.markedU i j
    simpa only [hu, Function.comp_apply] using row .start j
  · intro i
    have hv (j : J) : Z.x i j (key m (.inl .v)) = Z.v j := Z.markedV i j
    simpa only [hv, Function.comp_apply] using col .start i

def ofSolution (W : Solution I J (table machine (Universal.input m))) :
    Assignment I J (instructions m) := by
  let x (i : I) (j : J) : ℕ → Bool := Function.extend (key m) (W.bits i j) (fun _ => false)
  have he (i : I) (j : J) (a : Wire (Alphabet m)) : x i j (key m a) = W.bits i j a :=
    (key_injective m).extend_apply _ _ _
  refine {
    X := W.X, Y := W.Y, x := x, u := W.u, v := W.v, hu := W.hu, hv := W.hv
    markedU := fun i j => (he i j (.inl .u)).trans (W.firstU i j)
    markedV := fun i j => (he i j (.inl .v)).trans (W.firstV i j)
    localTest := ?_, along := ?_, across := ?_ }
  · intro i j
    apply (selector_correct m _).mpr
    rw [show x i j ∘ key m = W.bits i j from funext (he i j)]
    exact W.member i j
  · intro p hp j
    obtain ⟨a,b,e,rfl⟩ := (mem_rowArrows m p).mp hp
    simp only [he]
    cases e with
    | start => simpa only [W.firstU] using W.au j
    | diag => exact W.ex j
    | fixed => exact W.fixed j
    | order => exact W.lx j
    | prev k => exact W.prev j k
    | succ k => exact W.succ j k
  · intro p hp i
    obtain ⟨a,b,e,rfl⟩ := (mem_colArrows m p).mp hp
    simp only [he]
    cases e with
    | start => simpa only [W.firstV] using W.av i
    | diag => exact W.ey i
    | order => exact W.ly i
    | future k => exact W.future i k

/-- Halting supplies the exact orders, singletons and distinguished
origins needed by the constructive direction on rectangles. -/
theorem special_instructions (h : CodeCompletion.Halts m) :
    ∃ (n : ℕ) (_ : NeZero n), 2 ≤ n ∧
      ∃ Z : Assignment (Fin n) (Fin n) (instructions m),
        Z.X = Masks.singletons 1 ∧ Z.Y = Masks.singletons 1 ∧
        Z.u 1 = true ∧ Z.v 1 = true := by
  obtain ⟨n,k,hn,W,hx,hy,hu,hv⟩ :=
    special_of_halts (M := machine) (w := Universal.input m) h
  exact ⟨n,k,hn,ofSolution W,hx,hy,hu,hv⟩

theorem instructions_iff (m : ℕ) : Solvable (instructions m) ↔ CodeCompletion.Halts m := by
  constructor
  · rintro ⟨_,_,_,_,⟨Z⟩⟩
    exact (toSolution Z).halts
  · intro h
    obtain ⟨n,k,_,Z,_⟩ := special_instructions h
    exact ⟨n,n,k,k,⟨Z⟩⟩

theorem no_negative_search : ¬ REPred (fun e => ¬ Solvable e) := by
  intro h
  have hcomp : REPred (fun m => ¬ Solvable (instructions m)) :=
    Partrec.comp h instructions_prim.to_comp
  exact CodeCompletion.no_negative_search (hcomp.of_eq fun m => not_congr (instructions_iff m))

theorem instructions_undecidable : ¬ ComputablePred Solvable :=
  fun h => no_negative_search h.not.to_re

end CodeCompletion.Clock.Post.Effective
