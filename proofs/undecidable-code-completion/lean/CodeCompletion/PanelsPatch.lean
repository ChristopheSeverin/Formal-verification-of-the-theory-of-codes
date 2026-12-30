module

public import CodeCompletion.PanelsScheme

/-! # Completing the auxiliary intersections in physical coordinates

Private slots have full period and base variant. The sums that they
complement may depend on all variants of the opposite axis.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Grid.Panels

open Finset Reading
open scoped Classical

variable {I H G T : Type} {terms : I → Finset T} {n : ℕ}

namespace Exposure
variable (E : Exposure terms H)

theorem chosen (i : I) (c : Bool) (x : Principal I H) :
    ¬ E.principal.rigid (E.slots.choose i c x) ∧
    ∀ j, E.principal.variant j (E.slots.choose i c x) = false := by
  unfold Rectangles.Slots.choose
  split <;> exact ⟨id,fun _ => rfl⟩

/-- Fill the complement of each row on the chosen private slot. -/
def patch (c : Bool) (x : Principal I H) (f : Principal I H → ℤ → Prop)
    (b : Principal I H) (l : ℤ) : Prop :=
  ∃ i, E.slots.choose i c x = b ∧
    ∀ a ∈ E.principal.row i, ¬ f a (l - if E.principal.variant i a then 1 else 0)

theorem patch_pos (c : Bool) (x : Principal I H) (f : Principal I H → ℤ → Prop)
    (b : Principal I H) (l : ℤ) (hp : E.patch c x f b l) :
    E.slots.color b = c ∧ b ≠ x ∧ ¬ f b l ∧ ¬ E.principal.rigid b := by
  obtain ⟨i,rfl,h⟩ := hp
  have ha := h _ ((E.slots.mem i c x i).mpr rfl)
  rw [(E.chosen i c x).2 i] at ha
  exact ⟨E.slots.hue ..,E.slots.avoid i c x,by simpa using ha,(E.chosen i c x).1⟩

theorem patch_sum (c : Bool) (x : Principal I H) (f : Principal I H → ℤ → Prop)
    (i : I) (l : ℤ)
    (ub : (∑ a ∈ E.principal.row i,
      indicator (f a (l - if E.principal.variant i a then 1 else 0))) ≤ 1) :
    (∑ a ∈ E.principal.row i, indicator (f a (l - if E.principal.variant i a then 1 else 0))) +
    (∑ a ∈ E.principal.row i,
      indicator (E.patch c x f a (l - if E.principal.variant i a then 1 else 0))) = 1 := by
  let a := E.slots.choose i c x
  have ha : a ∈ E.principal.row i := (E.slots.mem i c x i).mpr rfl
  have uniq (b : Principal I H) (hb : b ∈ E.principal.row i) (t : ℤ)
      (hp : E.patch c x f b t) : b = a := by
    obtain ⟨j,rfl,_⟩ := hp
    have := (E.slots.mem j c x i).mp hb
    subst j
    rfl
  rw [sum_eq_single_of_mem (f := fun b =>
    indicator (E.patch c x f b (l - if E.principal.variant i b then 1 else 0))) a ha
      (fun b hb hn => by
        have h : ¬ E.patch c x f b (l - if E.principal.variant i b then 1 else 0) :=
          fun p => hn (uniq b hb _ p)
        simp [indicator,h])]
  have base : E.principal.variant i a = false := (E.chosen i c x).2 i
  simp only [base,Bool.false_eq_true,ite_false,sub_zero]
  by_cases h : ∀ b ∈ E.principal.row i, ¬ f b (l - if E.principal.variant i b then 1 else 0)
  · have hh : E.patch c x f a l := ⟨i,rfl,h⟩
    rw [sum_eq_zero (fun b hb => by simp [indicator,h b hb])]
    simp [indicator,hh]
  · have hh : ¬ E.patch c x f a l := by
      rintro ⟨j,hj,hp⟩
      have hm := ha
      rw [← hj] at hm
      have := (E.slots.mem j c x i).mp hm
      subst j
      exact h hp
    push Not at h
    obtain ⟨b,hb,hf⟩ := h
    have lo := single_le_sum (f := fun u =>
      indicator (f u (l - if E.principal.variant i u then 1 else 0))) (fun _ _ => Nat.zero_le _) hb
    have eq : indicator (f b (l - if E.principal.variant i b then 1 else 0)) = 1 := by
      simp [indicator,hf]
    rw [eq] at lo
    rw [le_antisymm ub lo]
    simp [indicator,hh]

end Exposure

end CodeCompletion.Grid.Panels
