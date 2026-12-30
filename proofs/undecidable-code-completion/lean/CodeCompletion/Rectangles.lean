module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic

/-! # Exact-one equations and the private signals of Section 2

We work pointwise. A signal in a principal row or column records its
variant. A private signal is always at variant one. The two copies used
to separate incidences are dealt with independently of the filling.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion.Rectangles

open Finset

variable {I J H G Z : Type*}

/-- A finite truth table is checked by one selector equation and one
equation per argument. The truth table is allowed to be empty. -/
theorem truth_table (T : Finset (I → Bool)) (x : I → Bool) :
    x ∈ T ↔ ∃ s : (I → Bool) → ℕ, (∑ a ∈ T, s a) = 1 ∧
      ∀ i, (x i).toNat + (∑ a ∈ T, if a i then 0 else s a) = 1 := by
  classical
  constructor
  · intro hx
    refine ⟨fun a => if a = x then 1 else 0, by simp [hx], fun i => ?_⟩
    rw [sum_eq_single_of_mem x hx]
    · cases x i <;> simp
    · intro a _ ha
      simp [ha]
  · rintro ⟨s,hs,h⟩
    obtain ⟨a,ha,hpos⟩ : ∃ a ∈ T, s a ≠ 0 := by
      by_contra! h0
      rw [sum_eq_zero h0] at hs
      contradiction
    have split : s a + ∑ b ∈ T.erase a, s b = 1 := (add_sum_erase T s ha).trans hs
    have hz : ∑ b ∈ T.erase a, s b = 0 := by omega
    have hsa : s a = 1 := by omega
    have he : x = a := by
      funext i
      specialize h i
      rw [sum_eq_single_of_mem a ha] at h
      · cases ex : x i <;> cases ea : a i <;> simp_all
      · intro b hb hne
        have hle : s b ≤ ∑ c ∈ T.erase a, s c :=
          single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne,hb⟩)
        simp [show s b = 0 by omega]
    rwa [he]

/-- Every independently replicated exposure can avoid one particular
other copy, even when both copies project to the same signal. -/
theorem separate (E : I → H → Prop) (i : I) (h f : H × Bool) (hh : E i h.1)
    (hne : f ≠ h) :
    ∃ choice : H → Bool, (E i h.1 ∧ choice h.1 = h.2) ∧ ¬ (E i f.1 ∧ choice f.1 = f.2) := by
  classical
  refine ⟨fun g => if g = h.1 then h.2 else !f.2, ⟨hh,by simp⟩, ?_⟩
  rintro ⟨_,e⟩
  dsimp only at e
  split at e
  next he => exact hne (Prod.ext he e.symm)
  next => simp at e

/-- A private slot can be chosen in either colour while avoiding one signal. -/
structure Slots (I H : Type*) where
  row : I → Finset H
  slot : I → Bool → Bool → H
  color : H → Bool
  private_mem : ∀ i c d j, slot i c d ∈ row j ↔ i = j
  colored : ∀ i c d, color (slot i c d) = c
  different : ∀ i c, slot i c true ≠ slot i c false

namespace Slots

variable (A : Slots I H)

def choose (i : I) (c : Bool) (avoid : H) : H := by
  classical
  exact if A.slot i c false = avoid then A.slot i c true else A.slot i c false

theorem mem (i : I) (c : Bool) (x : H) (j : I) :
    A.choose i c x ∈ A.row j ↔ i = j := by
  unfold choose
  split <;> exact A.private_mem ..

theorem hue (i : I) (c : Bool) (x : H) : A.color (A.choose i c x) = c := by
  unfold choose
  split <;> exact A.colored ..

theorem avoid (i : I) (c : Bool) (x : H) : A.choose i c x ≠ x := by
  unfold choose
  split
  next h => rw [← h]; exact A.different i c
  next h => exact h

end Slots

section Place

variable [Fintype I] (A : Slots I H) (c : Bool) (x : H) (f : H → ℕ)

/-- Place the missing mass of each row on its selected private signal. -/
def correction (u : H) : ℕ := by
  classical
  exact ∑ i : I, if A.choose i c x = u then 1 - ∑ v ∈ A.row i, f v else 0

theorem correction_sum (i : I) :
    ∑ u ∈ A.row i, correction A c x f u = 1 - ∑ u ∈ A.row i, f u := by
  classical
  unfold correction
  rw [sum_comm]
  simp [sum_ite_eq, A.mem]

theorem correction_pos {u : H} (hp : 0 < correction A c x f u) :
    A.color u = c ∧ u ≠ x ∧ f u = 0 ∧ correction A c x f u = 1 := by
  classical
  obtain ⟨i,rfl⟩ : ∃ i, A.choose i c x = u := by
    by_contra! hn
    simp [correction, hn] at hp
  have he : correction A c x f (A.choose i c x) = 1 - ∑ v ∈ A.row i, f v := by
    unfold correction
    rw [sum_eq_single_of_mem i (mem_univ i), ite_eq_left rfl]
    intro j _ hji
    have hn : A.choose j c x ≠ A.choose i c x := by
      intro hh
      apply hji
      rw [← A.mem j c x i, hh]
      exact (A.mem i c x i).mpr rfl
    simp [hn]
  have hle : f (A.choose i c x) ≤ ∑ v ∈ A.row i, f v :=
    single_le_sum (f := f) (fun _ _ => Nat.zero_le _) ((A.mem i c x i).mpr rfl)
  exact ⟨A.hue .., A.avoid i c x, by omega, by omega⟩

end Place

section Auxiliary

variable [Fintype I] [Fintype J] [DecidableEq Z]
variable (A : Slots I H) (B : Slots J G) (F : H → G → ℕ) (h : Z → H) (g : Z → G)

/-- All intersections involving an auxiliary row or column. The three
unknown blocks correspond to the pairs (ξ, principal), (principal, ξ')
and (ξ, ξ'). The prescribed pair of rigid signals contributes exactly
on the diagonal. All remaining new pairs can be set to zero. -/
def Filled (L : Z → G → ℕ) (R : H → Z → ℕ) (D : Z → Z → ℕ) : Prop :=
  (∀ z j, (∑ y ∈ B.row j, F (h z) y) + (∑ y ∈ B.row j, L z y) = 1) ∧
  (∀ i w, (∑ x ∈ A.row i, F x (g w)) + (∑ x ∈ A.row i, R x w) = 1) ∧
  ∀ z w, F (h z) (g w) + L z (g w) + R (h z) w + D z w + (if z = w then 1 else 0) = 1

/-- An exact criterion for extending a partial filling. No hypothesis
about the shape, overlap or number of forbidden pairs is needed. -/
theorem fill_iff :
    (∃ L R D, Filled A B F h g L R D) ↔
    (∀ z j, (∑ y ∈ B.row j, F (h z) y) ≤ 1) ∧
    (∀ i w, (∑ x ∈ A.row i, F x (g w)) ≤ 1) ∧
    (∀ z w, F (h z) (g w) ≤ 1) ∧ (∀ z, F (h z) (g z) = 0) := by
  constructor
  · rintro ⟨L,R,D,hl,hr,hd⟩
    refine ⟨fun z j => ?_, fun i w => ?_, fun z w => ?_, fun z => ?_⟩
    · specialize hl z j; omega
    · specialize hr i w; omega
    · specialize hd z w; omega
    · specialize hd z z
      rw [ite_eq_left rfl] at hd
      omega
  · rintro ⟨hl,hr,hf,hz⟩
    let L (z : Z) := correction B (A.color (h z)) (g z) (F (h z))
    let R (x : H) (w : Z) := correction A (!B.color (g w)) (h w) (fun u => F u (g w)) x
    let mass (z w : Z) := F (h z) (g w) + L z (g w) + R (h z) w + (if z = w then 1 else 0)
    refine ⟨L,R,fun z w => 1 - mass z w, ?_, ?_, ?_⟩
    · intro z j
      rw [show (∑ y ∈ B.row j, L z y) = _ from correction_sum B _ _ _ j]
      exact Nat.add_sub_of_le (hl z j)
    · intro i w
      rw [show (∑ x ∈ A.row i, R x w) = _ from
        correction_sum A (!B.color (g w)) (h w) (fun u => F u (g w)) i]
      exact Nat.add_sub_of_le (hr i w)
    · intro z w
      have lpos (hp : 0 < L z (g w)) :
          B.color (g w) = A.color (h z) ∧ g w ≠ g z ∧ F (h z) (g w) = 0 ∧ L z (g w) = 1 :=
        correction_pos B _ _ _ hp
      have rpos (hp : 0 < R (h z) w) :
          A.color (h z) = (!B.color (g w)) ∧ h z ≠ h w ∧ F (h z) (g w) = 0 ∧ R (h z) w = 1 :=
        correction_pos A _ _ _ hp
      have bound : mass z w ≤ 1 := by
        unfold mass
        split
        next e =>
          subst w
          have a : L z (g z) = 0 := Nat.eq_zero_of_not_pos fun p => (lpos p).2.1 rfl
          have b : R (h z) z = 0 := Nat.eq_zero_of_not_pos fun p => (rpos p).2.1 rfl
          simp [hz,a,b]
        next =>
          have := hf z w
          by_cases l : 0 < L z (g w)
          · obtain ⟨el,_,e0,e1⟩ := lpos l
            have ez : R (h z) w = 0 := by
              apply Nat.eq_zero_of_not_pos
              intro p
              have impossible := el.trans (rpos p).1
              simp at impossible
            omega
          · by_cases r : 0 < R (h z) w
            · obtain ⟨_,_,e0,e1⟩ := rpos r
              omega
            · omega
      dsimp only [mass] at bound ⊢
      omega

end Auxiliary

end CodeCompletion.Rectangles
