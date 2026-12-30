module

public import CodeCompletion.PanelsPatch

/-! # The complete physical filling from principal tables

The asymmetric choice of colors prevents the two mixed corrections
from intersecting. Auxiliary pairs of free signals then carry the exact
remaining complement. Both assertions hold at every physical position.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Grid.Panels.Scheme

open Finset Reading
open scoped Classical

variable {I H G T : Type} {terms : I → Finset T} {n : ℕ}
variable (S : Scheme terms H G)
variable (P : Physical S.left.principal S.right.principal n)

def L (z : S.Test) (b : Principal I G) (k l : ℤ) :=
  S.right.patch (S.left.slots.color (S.fst z)) (S.snd z) (P.bit (S.fst z) · k ·) b l

def R (a : Principal I H) (w : S.Test) (k l : ℤ) :=
  S.left.patch (!S.right.slots.color (S.snd w)) (S.fst w) (fun u x => P.bit u (S.snd w) x l) a k

def missing (z w : S.Test) (k l : ℤ) : Prop :=
  z ≠ w ∧ ¬ P.bit (S.fst z) (S.snd w) k l ∧ ¬ S.L P z (S.snd w) k l ∧
    ¬ S.R P (S.fst z) w k l

def entry : Signal (Principal I H) S.Test → Signal (Principal I G) S.Test → ℤ → ℤ → Prop
  | .inl a, .inl b => P.bit a b
  | .inr (z,false), .inl b => S.L P z b
  | .inl a, .inr (w,false) => S.R P a w
  | .inr (z,false), .inr (w,false) => S.missing P z w
  | .inr (z,true), .inr (w,true) => fun _ _ => z = w
  | _, _ => fun _ _ => False

theorem physical_congr (a b) {k l k' l' : ℤ}
    (hk : k % n = k' % n) (hl : l % n = l' % n) :
    P.bit a b k l ↔ P.bit a b k' l' := by
  apply P.congr
  · unfold Axis.period
    split <;> simp [hk]
  · unfold Axis.period
    split <;> simp [hl]

theorem L_congr (z b) {k l k' l' : ℤ} (hk : k % n = k' % n) (hl : l % n = l' % n) :
    S.L P z b k l ↔ S.L P z b k' l' := by
  unfold L Exposure.patch
  refine exists_congr fun j => and_congr_right fun _ => ?_
  refine forall_congr' fun a => forall_congr' fun _ => not_congr ?_
  exact S.physical_congr P _ _ hk (Int.ModEq.sub hl (Int.ModEq.refl _))

theorem R_congr (a w) {k l k' l' : ℤ} (hk : k % n = k' % n) (hl : l % n = l' % n) :
    S.R P a w k l ↔ S.R P a w k' l' := by
  unfold R Exposure.patch
  refine exists_congr fun i => and_congr_right fun _ => ?_
  refine forall_congr' fun b => forall_congr' fun _ => not_congr ?_
  exact S.physical_congr P _ _ (Int.ModEq.sub hk (Int.ModEq.refl _)) hl

def extend : Physical S.leftAxis S.rightAxis n where
  bit := S.entry P
  congr := by
    rintro (a|⟨z,_|_⟩) (b|⟨w,_|_⟩) k l k' l' hk hl
    · exact P.congr a b k l k' l' hk hl
    · by_cases h : S.left.principal.rigid a
      · have ht (x y) : ¬ S.R P a w x y :=
          fun p => (S.left.patch_pos _ _ _ a x p).2.2.2 h
        simp [entry,ht]
      · apply S.R_congr P
        · simpa only [leftAxis,axis,Axis.period,h,ite_false] using hk
        · simpa [rightAxis,axis,Axis.period] using hl
    · rfl
    · by_cases h : S.right.principal.rigid b
      · have ht (x y) : ¬ S.L P z b x y :=
          fun p => (S.right.patch_pos _ _ _ b y p).2.2.2 h
        simp [entry,ht]
      · apply S.L_congr P
        · simpa [leftAxis,axis,Axis.period] using hk
        simpa only [rightAxis,axis,Axis.period,h,ite_false] using hl
    · simp [leftAxis,axis,Axis.period] at hk
      simp [rightAxis,axis,Axis.period] at hl
      simp only [entry,missing,S.physical_congr P _ _ hk hl,S.L_congr P _ _ hk hl,
        S.R_congr P _ _ hk hl]
    · rfl
    · rfl
    · rfl
    · rfl


theorem auxiliary (zero : ∀ z k l, ¬ P.bit (S.fst z) (S.snd z) k l)
    (z w : S.Test) (k l : ℤ) :
    indicator (P.bit (S.fst z) (S.snd w) k l) + indicator (S.L P z (S.snd w) k l) +
    indicator (S.R P (S.fst z) w k l) + indicator (S.missing P z w k l) +
    indicator (z = w) = 1 := by
  have hp (h : S.L P z (S.snd w) k l) :=
    S.right.patch_pos _ _ (P.bit (S.fst z) · k ·) (S.snd w) l h
  have hq (h : S.R P (S.fst z) w k l) :=
    S.left.patch_pos _ _ (fun u x => P.bit u (S.snd w) x l) (S.fst z) k h
  by_cases eq : z = w
  · subst w
    have a : ¬ S.L P z (S.snd z) k l := fun h => (hp h).2.1 rfl
    have b : ¬ S.R P (S.fst z) z k l := fun h => (hq h).2.1 rfl
    simp [missing,indicator,a,b,zero]
  by_cases a : S.L P z (S.snd w) k l
  · have b : ¬ S.R P (S.fst z) w k l := by
      intro b
      have := (hp a).1.trans (hq b).1
      simp at this
    simp [missing,indicator,a,b,eq,(hp a).2.2.1]
  by_cases b : S.R P (S.fst z) w k l
  · simp [missing,indicator,a,b,eq,(hq b).2.2.1]
  by_cases c : P.bit (S.fst z) (S.snd w) k l <;> simp [missing,indicator,a,b,c,eq]


theorem full {p : H → G → Prop}
    (exactP : P.Exact (origins p))
    (zero : ∀ z k l, ¬ P.bit (S.fst z) (S.snd z) k l)
    (low : ∀ z j (k l : ℤ), (∑ b ∈ S.right.principal.row j,
      indicator (P.bit (S.fst z) b k (l - if S.right.principal.variant j b then 1 else 0))) ≤ 1)
    (high : ∀ i w (k l : ℤ), (∑ a ∈ S.left.principal.row i,
      indicator (P.bit a (S.snd w) (k - if S.left.principal.variant i a then 1 else 0) l)) ≤ 1) :
    (S.extend P).Exact (S.prescribed p) := by
  constructor
  · rintro (a|⟨z,_|_⟩) (b|⟨w,_|_⟩) hp
    · exact exactP.1 a b hp
    all_goals first | exact hp | exact False.elim hp
  intro i j k l
  let f := fun a b => indicator ((S.extend P).bit a b
      (k - if S.leftAxis.variant i a then 1 else 0)
      (l - if S.rightAxis.variant j b then 1 else 0))
  have he : (∑ a ∈ S.leftAxis.row i, ∑ b ∈ S.rightAxis.row j, f a b) = 1 := by
    have iz : indicator False = 0 := by simp [indicator]
    dsimp only [f]
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [extend,leftAxis,rightAxis,axis,sum_map,Function.Embedding.inl_apply,entry]
        rw [← sum_attach]
        apply Eq.trans _ (exactP.2 i j k l)
        apply sum_congr rfl
        intro a _
        rw [← sum_attach]
        rfl
      | inr w =>
        simp [extend,leftAxis,rightAxis,axis,entry,iz,sum_add_distrib]
        exact S.left.patch_sum (!S.right.slots.color (S.snd w)) (S.fst w)
          (fun u x => P.bit u (S.snd w) x l) i k (high i w k l)
    | inr z =>
      cases j with
      | inl j =>
        simp [extend,leftAxis,rightAxis,axis,entry,iz]
        exact S.right.patch_sum (S.left.slots.color (S.fst z)) (S.snd z)
          (P.bit (S.fst z) · k ·) j l (low z j k l)
      | inr w =>
        simp [extend,leftAxis,rightAxis,axis,entry,iz]
        have := S.auxiliary P zero z w k l
        omega
  rw [← sum_attach] at he
  apply Eq.trans _ he
  apply sum_congr rfl
  intro a _
  symm
  rw [← sum_attach]
  rfl

end CodeCompletion.Grid.Panels.Scheme
