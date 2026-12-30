module

public import CodeCompletion.LiftMultiple

/-!
# Two-edge coefficients in the shape table

The table of outer marker weights acts on functions of the continuation
length. Its action on the cut function is precisely the previously defined
coefficient before allocation.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Lift.Transfer.Shape

open ThreeWordCodes ThreeWordCodes.WordSeries Multiple
open scoped ThreeWordCodes.WordSeries

variable {E I H : Type*} [Fintype I] [Fintype H] (B : Shape I H) (M : Markers I H)

def profile : Response where
  toFun f :=
    (M.origin : ℤ) * f 0 +
      (∑ i, V M i * f (B.a i).val) +
      (∑ i, (M.b i : ℤ) * f (B.z i).val) +
      (∑ i, (M.c i : ℤ) * f (B.c i).val) +
      ∑ s, (M.master s : ℤ) * f ((B.sig s).val + B.n*B.delay s)
  map_zero' := by simp
  map_add' f g := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring

theorem profile_one : B.profile M (fun _ => 1) =
    (M.origin : ℤ) + (∑ i, (M.m i : ℤ)) + (∑ i, (M.c i : ℤ)) +
      (∑ s, (M.master s : ℤ)) := by
  simp [profile,V,Finset.sum_sub_distrib]
  omega

theorem profile_cuts (G : ℕ → ℕ) (gamma k : ℕ) :
    B.profile M (cuts G gamma k) = B.before M G gamma k := rfl

variable (p q : Series E) (w : Word E) (y : E) (t : Word E) (z : E) (v : Word E)
    (G : ℕ → ℕ)

/-- All restrictions are local to the word being tested. The last two
fields record the complete signed effect of any spanning terms. -/
structure Attachment (left right : ℤ) : Prop where
  master : (p w : ℤ) = B.profile M (fun _ => 1)
  prefixes : ∀ i, i <+: t → (p (w ++ y :: i) : ℤ) = B.profile M (gate i.length)
  suffixes : ∀ j, j <:+ t → q (j ++ z :: v) = G j.length
  first : signed p (fun i => q (i ++ y :: (t ++ z :: v))) w = left
  last : signed (fun j => p (w ++ y :: (t ++ z :: j))) q v = right

variable {B M p q w y t z v G} {left right : ℤ}

theorem Attachment.value (h : B.Attachment M p q w y t z v G left right) :
    signed p q (w ++ y :: (t ++ z :: v)) =
      B.before M G (q v) t.length + left + right := by
  rw [attach p q w y t z v _ _ h.master h.prefixes h.suffixes,h.first,h.last,profile_cuts]
  ac_rfl

theorem Attachment.zero (h : B.Attachment M p q w y t z v G 0 0)
    (gap : t.length = 0) (quiet : B.Silent G) :
    0 ≤ signed p q (w ++ y :: (t ++ z :: v)) := by
  rw [h.value,gap,add_zero,add_zero]
  exact B.zero_gap M quiet _

theorem Attachment.positive (h : B.Attachment M p q w y t z v G left right)
    {d : ℕ} (gap : t.length = B.n * (d+1)) (quiet : B.Silent G)
    {A : Axis I H} (alloc : Allocation A (B.need G d) (B.capacity G (q v) d))
    (change : left + right = ∑ s, substitution M A s * alloc.share s) :
    0 ≤ signed p q (w ++ y :: (t ++ z :: v)) := by
  rw [h.value,gap,add_assoc,change]
  exact B.corrected M quiet _ _ alloc

theorem Attachment.positive_right (h : B.Attachment M p q w y t z v G left right)
    {d : ℕ} (gap : t.length = B.n * (d+1)) (quiet : B.Silent G)
    {A : Axis I H} {upper : Copy I H → ℕ} (alloc : Allocation A (B.need G d) upper)
    (change : left + right =
      (∑ s, (M.master s : ℤ) * ((upper s : ℤ) - B.capacity G (q v) d s)) +
      ∑ s, substitution M A s * alloc.share s) :
    0 ≤ signed p q (w ++ y :: (t ++ z :: v)) := by
  rw [h.value,gap,add_assoc,change,← add_assoc]
  exact B.right_corrected M quiet _ _ alloc

end CodeCompletion.Lift.Transfer.Shape
