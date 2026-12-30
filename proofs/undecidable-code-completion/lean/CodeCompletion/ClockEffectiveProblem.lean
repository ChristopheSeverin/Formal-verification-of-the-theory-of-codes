module

public import CodeCompletion.ClockEffectiveTable

/-! # Semantics of numbered Boolean matrices

Changing the names of the tokens does not affect satisfiability. We give
the semantics on a single input type and prove the equivalence with the
original table under any faithful numbering.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective
open Turing

variable {A B I J Γ Λ : Type}

/-- A description denotes a satisfiable table if it presents such a table
in some finite token alphabet. Existence of a presentation is a promise
on the input, independent of the existence of solutions. -/
def WellFormed (d : Description) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (f : K → ℕ) (T : Finset (Wire K → Bool)), Presents d T f

def Feasible (d : Description) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (f : K → ℕ) (T : Finset (Wire K → Bool)),
    Presents d T f ∧ Satisfiable T

variable {d : Description} {T : Finset (Wire A → Bool)} {U : Finset (Wire B → Bool)}
    {f : A → ℕ} {g : B → ℕ}

/-- A solution pulls back along an arbitrary map preserving each row. -/
def pull [Fintype I] [AddCommGroup I] [Fintype J] [AddCommGroup J]
    (s : B → A) (hs : ∀ b ∈ T, b ∘ rename s ∈ U)
    (X : Solution I J T) : Solution I J U where
  X := X.X
  Y := X.Y
  bits i j := X.bits i j ∘ rename s
  member i j := hs _ (X.member i j)
  u := X.u
  v := X.v
  firstU := X.firstU
  firstV := X.firstV
  hu := X.hu
  hv := X.hv
  au := X.au
  av := X.av
  ex := X.ex
  ey := X.ey
  fixed := X.fixed
  lx := X.lx
  ly := X.ly
  prev j k := X.prev j (s k)
  succ j k := X.succ j (s k)
  future i k := X.future i (s k)

/-- The same column header forces the same token names in both tables.
Comparing the row lists then identifies the corresponding observations. -/
theorem Presents.transfer (h : Presents d T f) (k : Presents d U g) :
    ∃ s : B → A, ∀ b ∈ T, b ∘ rename s ∈ U := by
  obtain ⟨hf,c,_,hc,head₁,body₁⟩ := h
  obtain ⟨_,e,_,he,head₂,body₂⟩ := k
  have hh := head₂.symm.trans head₁
  have lift (z : B) : ∃ a : A, f a = g z := by
    have hm : Sum.inr (Port.here, g z) ∈ c.map (rename f) := by
      rw [← hh]
      exact List.mem_map.mpr ⟨.inr (.here,z), he _, rfl⟩
    obtain ⟨(p|⟨t,a⟩),_,eq⟩ := List.mem_map.mp hm
    · cases eq
    · exact ⟨a,(Prod.mk.inj (show (t,f a) = (Port.here, g z) from Sum.inr.inj eq)).2⟩
  choose s hs using lift
  have headers : e.map (rename s) = c := by
    apply List.map_injective_iff.mpr (rename_injective hf)
    rw [← hh, List.map_map]
    apply List.map_inj_left.mpr
    rintro (p|⟨t,a⟩) _
    · rfl
    · exact congrArg (fun u => Sum.inr (t,u)) (hs a)
  refine ⟨s, ?_⟩
  intro b hb
  obtain ⟨b',hb',eq⟩ := (body₂ _).mp ((body₁ _).mpr ⟨b,hb,rfl⟩)
  rw [← headers, List.map_map] at eq
  have hx : b' = b ∘ rename s := funext (fun z => List.map_inj_left.mp eq z (he z))
  exact hx ▸ hb'

theorem Presents.feasible_iff [Fintype A] (h : Presents d T f) :
    Feasible d ↔ Satisfiable T := by
  constructor
  · rintro ⟨_,_,_,_,k,n,m,hn,hm,⟨X⟩⟩
    obtain ⟨s,hs⟩ := k.transfer h
    exact ⟨n,m,hn,hm,⟨pull s hs X⟩⟩
  · exact fun sat => ⟨A, inferInstance, f, T, h, sat⟩

variable [Inhabited Γ] [Inhabited Λ] [Fintype Γ] [Fintype Λ]
    [DecidableEq Γ] [DecidableEq Λ] [Primcodable Γ] [Primcodable Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ)

theorem wellFormed_report : WellFormed (report M w) :=
  ⟨Token Γ Λ w, inferInstance, _, _, presents M w⟩

theorem feasible_report :
    Feasible (report M w) ↔ SubalgebraFreeness.Machine.Halts M w :=
  (presents M w).feasible_iff.trans (table_iff_halts M w)

end CodeCompletion.Clock.Post.Effective
