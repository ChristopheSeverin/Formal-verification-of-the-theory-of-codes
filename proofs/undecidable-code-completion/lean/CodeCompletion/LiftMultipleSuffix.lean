module

public import CodeCompletion.LiftMultipleAllocation

/-!
# Suffixes in the attachment equation

The suffix read when a continuation fits inside the gap is an actual
numbered arc. When it does not fit, the coefficient is that of the
unchanged tail. These statements require no equality of series away
from the chosen path.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Lift.Cycle.Numbering.Continuation

open ThreeWordCodes ThreeWordCodes.WordSeries Vertex Multiple Transfer
open scoped ThreeWordCodes.WordSeries Classical

variable {E I S J U : Type*} {l : Layout I S} {r : Layout J U}
    {L : Numbering l} (R : Numbering r) {o : Orders I S} {p : Orders J U}

def gap (B : Series E) (j : Vertex J U → E) (z : E) (v : Word E) (n : ℕ) :=
  let t := R.arc origin origin n
  cuts (suffixes B (t.map j) z v) (B v) t.length

def tailValue (B : Series E) (j : Vertex J U → E) (z : E) (v : Word E)
    (u : Vertex J U) (n : ℕ) := B ((R.arc u origin n).map j ++ z :: v)

private theorem cuts_spelled (B : Series E) (j : Vertex J U → E) (z : E) (v : Word E)
    {t a b : Word (Vertex J U)} (eq : a ++ b = t) :
    cuts (suffixes B (t.map j) z v) (B v) t.length a.length = B (b.map j ++ z :: v) := by
  have pre : a <+: t := ⟨b,eq⟩
  have suf : b <:+ t := ⟨a,eq⟩
  have len : t.length - a.length = (b.map j).length := by simp [← eq]
  rw [cuts_eq,ite_eq_right (Nat.not_lt_of_ge pre.length_le),len,
    ← suffixes_eq B (t.map j) z v (b.map j) (suf.map j)]

theorem gap_origin (B : Series E) (j : Vertex J U → E) (z : E) (v : Word E) (d : ℕ) :
    gap R B j z v d (R.arc origin origin 0).length = tailValue R B j z v origin d :=
  cuts_spelled B j z v (by rw [R.arc_zero,List.nil_append])

theorem gap_value (B : Series E) (j : Vertex J U → E) (z : E) (v : Word E)
    (d k : ℕ) (u : Vertex J U) (hu : u ≠ origin) :
    gap R B j z v (d+1) (R.arc origin u k).length =
      if d < k then (B v : ℤ) else tailValue R B j z v u (d-k) := by
  by_cases lt : d < k
  · have ne : R.arc origin u 0 ≠ [] :=
      fun h => hu (arc_nil h).1.symm
    have pos := List.length_pos_iff.mpr ne
    rw [R.length_arc] at pos
    have le : (R.arc origin origin (d+1)).length < (R.arc origin u k).length := by
      rw [R.length_arc,R.length_arc]
      have e₀ := R.distance origin u 0
      have e₁ := R.distance origin u k
      have e₂ := R.distance origin origin (d+1)
      have bound := Nat.mul_le_mul_left R.N (show d+1 ≤ k from lt)
      rw [Nat.mul_add,Nat.mul_one] at bound
      simp only [Nat.mul_add,Nat.mul_one,Nat.mul_zero,Layout.cross,lt_self_iff_false,ite_false] at e₀ e₁ e₂
      omega
    rw [gap,cuts_eq,ite_eq_left le,ite_eq_left lt]
  · have extra : r.extra origin u origin = 1 := by
      have neq := mt (r.inj (a₁ := u) (a₂ := origin)) hu
      unfold Layout.extra Layout.cross
      split_ifs <;> omega
    rw [ite_eq_right lt]
    have eq : R.arc origin u k ++ R.arc u origin (d-k) = R.arc origin origin (d+1) := by
      rw [R.concatenate,extra]
      congr 1
      omega
    exact cuts_spelled B j z v eq

variable {R} [Fintype (Vertex I S)] (D : Continuation L R o p)

structure Routes (row : I → J) (project : S → U) (delay : S → ℕ) : Prop where
  neutral : D.q origin = R.arc origin origin 0
  ordinary : ∀ i, D.q (m i) = R.arc origin (a (row i)) 0
  twin : ∀ i, D.q (b i) = R.arc origin (z (row i)) 0
  rigid : ∀ i, D.q (c i) = R.arc origin (c (row i)) 0
  privateRow : ∀ s, D.q (delta s) = R.arc origin (signal (project s)) (delay s)

variable {D} {row : I → J} {project : S → U} {delay : S → ℕ}

theorem Routes.positive (h : D.Routes row project delay) (u : Vertex I S)
    (hu : u ≠ origin) : 0 < (D.q u).length := by
  rw [← D.constant u]
  apply List.length_pos_iff.mpr
  cases u <;> simp only [base,h.ordinary,h.twin,h.rigid,h.privateRow] <;>
    first | contradiction | (intro e; cases (arc_nil e).1)


variable [Fintype (Column o)]

/-- A zero gap with no corrections. -/
theorem Routes.zero (h : D.Routes row project delay) (u : Vertex I S) (k : ℕ)
    (A B : Series E) (w : Word E) (y : E) (j : Vertex J U → E)
    (z : E) (v : Word E)
    (localP : A w = L.P o (L.arc u origin k))
    (crossP : A (w ++ [y]) = D.correctP (L.arc u origin k) [])
    (quiet : B (z :: v) = 0)
    (noQ : ∀ i, i <:+ w → B (i ++ y :: z :: v) = 0)
    (noP : ∀ i, i <+: v → A (w ++ y :: z :: i) = 0) :
    0 ≤ signed A B (w ++ y :: z :: v) := by
  have e := D.attachment_turns A B w y j 0 z v _ (L.run_arc u origin k)
    localP (by simpa [R.arc_zero] using crossP)
    (by simpa [R.arc_zero] using noQ) (by simpa [R.arc_zero] using noP)
  simp only [R.arc_zero,List.map_nil,List.nil_append,Nat.mul_zero] at e
  rw [e]
  exact D.zero_gap u k _ _ h.positive quiet

def capacity (R : Numbering r) (B : Series E) (j : Vertex J U → E)
    (z : E) (v : Word E) (project : S → U) (delay : S → ℕ) (d : ℕ) (s : S) :=
  if d < delay s then B v else tailValue R B j z v (signal (project s)) (d-delay s)

variable [Fintype I] [Fintype S]

/-- At a positive gap all allocation tests are evaluated on literal
suffixes of the path. The correction at the far end may be zero, or it
may replace the initial capacity by a different bound for the share. -/
theorem Routes.positive_gap (h : D.Routes row project delay) (ho : Outer l o)
    (u : Vertex I S) (k : ℕ) (A B : Series E)
    (i : Vertex I S → E) (y : E) (j : Vertex J U → E) (d : ℕ) (z : E) (v : Word E)
    (share cap : S → ℕ) (bound : ∀ s, share s ≤ cap s)
    (localP : ∀ w, w <+: L.arc u origin k → A (w.map i) = L.P o w)
    (crossP : ∀ a, a <+: R.arc origin origin (d+1) →
      A ((L.arc u origin k).map i ++ y :: a.map j) =
        D.correctP (L.arc u origin k) a)
    (spanQ : ∀ w, w <:+ L.arc u origin k →
      B (w.map i ++ y :: ((R.arc origin origin (d+1)).map j ++ z :: v)) =
        L.weighted delta (fun _ => 0) share w)
    (neutral : tailValue R B j z v origin (d+1) = 0)
    (twin : ∀ a, tailValue R B j z v (.z (row a)) d = 0)
    (rigid : ∀ a, tailValue R B j z v (.c (row a)) d = 0)
    (dispatch : ∀ a, tailValue R B j z v (.a (row a)) d =
      ∑ s with incident o a s, share s)
    (far : signed (fun b => A ((L.arc u origin k).map i ++ y ::
      ((R.arc origin origin (d+1)).map j ++ z :: b))) B v =
        ∑ s, (L.token (delta s) (L.arc u origin k) : ℤ) *
          ((cap s : ℤ) - capacity R B j z v project delay d s)) :
    0 ≤ signed A B ((L.arc u origin k).map i ++ y ::
      ((R.arc origin origin (d+1)).map j ++ z :: v)) := by
  refine D.attachment_nonneg ho u k A B i y j _ z v (R.run_arc ..)
    share cap bound localP crossP spanQ ?_
  let f := gap R B j z v (d+1)
  have short (w : Vertex J U) (hw : w ≠ origin) :
      f (R.arc origin w 0).length = tailValue R B j z v w d := by
    simpa [f] using gap_value R B j z v d 0 w hw
  have long (s : S) :
      f (D.q (delta s)).length = capacity R B j z v project delay d s := by
    rw [h.privateRow]
    simpa [f,capacity,apply_ite (Nat.cast : ℕ → ℤ)] using
      gap_value R B j z v d (delay s) (signal (project s)) (by simp)
  have hn : f (D.q origin).length = 0 := by
    rw [h.neutral]
    exact (gap_origin R B j z v _).trans (by rw [neutral]; rfl)
  refine ⟨hn,?_,?_,?_,?_⟩
  · intro a
    change f (D.q (b a)).length = _
    rw [h.twin,short _ (by simp),twin]
    rfl
  · intro a
    change f (D.q (c a)).length = _
    rw [h.rigid,short _ (by simp),rigid]
    rfl
  · intro a
    change f (D.q (m a)).length = _
    rw [h.ordinary,short _ (by simp),dispatch]
  · rw [far]
    exact Finset.sum_congr rfl fun s _ =>
      congrArg (fun x => (L.token (delta s) (L.arc u origin k) : ℤ) * ((cap s : ℤ) - x))
        (long s).symm

end CodeCompletion.Lift.Cycle.Numbering.Continuation
