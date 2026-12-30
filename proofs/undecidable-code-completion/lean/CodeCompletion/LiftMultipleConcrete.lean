module

public import CodeCompletion.LiftMultipleShape
public import CodeCompletion.LiftContinuationFinite

/-!
# The transfer response from actual word series

The virtual coefficient of an ordinary row is its natural marker minus
the twin marker. Evaluating the resulting linear functional at a constant
recovers the master arcs. Evaluating it at a strict-prefix test recovers
the nonnegative transfer correction, without any coefficient assumption.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Lift.Cycle.Numbering

open ThreeWordCodes ThreeWordCodes.WordSeries Vertex Multiple
open scoped ThreeWordCodes.WordSeries Classical

variable {E I S J U : Type*} {l : Layout I S} {r : Layout J U}
    {L : Numbering l} {R : Numbering r} {o : Orders I S} {p : Orders J U}

theorem Column.parent_none (s : Column o) : s.parent = none ↔ master s.site := by
  obtain ⟨u,i,hu,hi⟩ := s
  cases u <;> simp [base] at hu <;> simp [Column.parent,master]

theorem master_fixed {v : Vertex I S} (hv : master v) : base v = v := by
  cases v <;> simp [master,base] at hv ⊢

namespace Continuation
variable [Fintype (Vertex I S)] (D : Continuation L R o p) [Fintype (Column o)]

def contribution (s : Column o) (f : ℕ → ℤ) : ℤ :=
  f (D.q s.site).length -
    (s.parent.map (fun t => f (D.q t.site).length)).getD 0

def response (x : Word (Vertex I S)) : Response where
  toFun f := ∑ s : Column o,
    (poly {L.arc s.site origin s.idx} x : ℤ) * D.contribution s f
  map_zero' := by
    apply Finset.sum_eq_zero
    intro s _
    cases h : s.parent <;> simp [contribution,h]
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    cases h : s.parent <;> simp [contribution,h] <;> ring

theorem response_apply (x : Word (Vertex I S)) (f : ℕ → ℤ) :
    D.response x f = ∑ s : Column o,
      (poly {L.arc s.site origin s.idx} x : ℤ) * D.contribution s f := rfl

omit [Fintype (Column o)] in
theorem contribution_one (s : Column o) :
    D.contribution s (fun _ => 1) = if master s.site then 1 else 0 := by
  rw [← s.parent_none]
  cases h : s.parent <;> simp [contribution,h]

theorem response_one (u : Vertex I S) (d : ℕ) :
    (L.P o (L.arc u origin d) : ℤ) = D.response (L.arc u origin d) (fun _ => 1) := by
  have match_arc (s : Column o) (h : L.arc u origin d = L.arc s.site origin s.idx) :
      u = s.site ∧ d = s.idx := by
    have e := L.terminal_inj (a₁ := (u,d)) (a₂ := (s.site,s.idx)) h
    exact Prod.mk.inj e
  rw [response_apply]
  by_cases hu : master u ∧ d < o.order u
  · have hm := (L.marker_test o u d).mpr hu
    let s : Column o := ⟨u,d,master_fixed hu.1,hu.2⟩
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · rw [contribution_one]
      simp [s,P,poly,hm,hu.1]
    · intro t _ ht
      have ne : L.arc u origin d ≠ L.arc t.site origin t.idx :=
        fun e => ht (Column.eq_iff.mpr (match_arc t e)).symm
      simp [poly,ne]
  · have hm := mt (L.marker_test o u d).mp hu
    have zero : L.P o (L.arc u origin d) = 0 := by simp [P,poly,hm]
    rw [zero,Int.natCast_zero]
    symm
    apply Finset.sum_eq_zero
    intro s _
    rw [contribution_one]
    by_cases h : L.arc u origin d = L.arc s.site origin s.idx
    · obtain ⟨rfl,rfl⟩ := match_arc s h
      have nh : ¬master s.site := fun a => hu ⟨a,s.lt⟩
      simp [nh]
    · simp [poly,h]

omit [Fintype (Column o)] in
theorem strict_gate {t : Word (Vertex J U)} {v : Vertex J U} (ht : R.Runs origin t v)
    (u : Vertex I S) : (strict (D.q u) t : ℤ) = gate t.length (D.q u).length := by
  by_cases h : t.length < (D.q u).length
  · simp [strict,gate,ht.prefix_of_length (D.run u) h.le,h]
  · simp [strict,gate,h]

omit [Fintype (Column o)] in
theorem expand_gate {t : Word (Vertex J U)} {v : Vertex J U} (ht : R.Runs origin t v)
    (s : Column o) : ((virtual o).expand (fun r => strict (D.q r.site) t) s : ℤ) =
      D.contribution s (gate t.length) := by
  unfold Central.Virtual.expand contribution
  change ((strict (D.q s.site) t -
    (s.parent.map (fun r => strict (D.q r.site) t)).getD 0 : ℕ) : ℤ) = _
  cases h : s.parent with
  | none => simp [D.strict_gate ht]
  | some a =>
    simp only [Option.map_some,Option.getD_some]
    rw [Int.natCast_sub (D.nested_prefix t s a h),D.strict_gate ht,D.strict_gate ht]

theorem response_gate (x : Word (Vertex I S)) {t : Word (Vertex J U)} {v : Vertex J U}
    (ht : R.Runs origin t v) :
    (D.correctP x t : ℤ) = D.response x (gate t.length) := by
  simp only [correctP,weighted,response_apply,Nat.cast_sum,Int.natCast_mul,D.expand_gate ht]


/-- The suffix of the given gap with exactly k letters. The value for
k beyond the gap does not enter the coefficient formula. -/
def suffixes (Q : Series E) (t : Word E) (z : E) (v : Word E) (k : ℕ) :=
  Q (t.drop (t.length - k) ++ z :: v)

theorem suffixes_eq (Q : Series E) (t : Word E) (z : E) (v : Word E)
    (j : Word E) (h : j <:+ t) : Q (j ++ z :: v) = suffixes Q t z v j.length := by
  unfold suffixes
  exact congrArg (fun x => Q (x ++ z :: v)) (List.suffix_iff_eq_drop.mp h)

/-- The transfer formula in the ambient edge alphabet. At the two
outside positions the spanning terms are retained at full generality. -/
theorem attachment (A B : Series E) (w : Word E) (y : E)
    (j : Vertex J U → E) (t : Word (Vertex J U)) (z : E) (v : Word E)
    (x : Word (Vertex I S)) {a : Vertex I S} {b : Vertex J U}
    (hx : L.Runs a x origin) (ht : R.Runs origin t b)
    (localP : A w = L.P o x)
    (crossP : ∀ i, i <+: t → A (w ++ y :: i.map j) = D.correctP x i) :
    signed A B (w ++ y :: (t.map j ++ z :: v)) =
      signed A (fun i => B (i ++ y :: (t.map j ++ z :: v))) w +
        D.response x (Transfer.cuts (suffixes B (t.map j) z v) (B v) t.length) +
        signed (fun i => A (w ++ y :: (t.map j ++ z :: i))) B v := by
  have one : (A w : ℤ) = D.response x (fun _ => 1) := by
    obtain ⟨d,rfl⟩ := hx.as_arc
    rw [localP,D.response_one]
  have pre (i : Word E) (hi : i <+: t.map j) :
      (A (w ++ y :: i) : ℤ) = D.response x (gate i.length) := by
    obtain ⟨k,hk,rfl⟩ := List.prefix_map_iff.mp hi
    obtain ⟨c,hc⟩ := ht.of_prefix hk
    rw [crossP k hk,D.response_gate x hc,List.length_map]
  simpa only [List.length_map] using
    Multiple.attach A B w y (t.map j) z v _ _ one pre (suffixes_eq B (t.map j) z v)

/-- In particular the middle word may be d full turns. For the uncorrected
series neither end contributes a spanning coefficient. -/
theorem attachment_turns (A B : Series E) (w : Word E) (y : E)
    (j : Vertex J U → E) (d : ℕ) (z : E) (v : Word E)
    (x : Word (Vertex I S)) {a : Vertex I S}
    (hx : L.Runs a x origin)
    (localP : A w = L.P o x)
    (crossP : ∀ i, i <+: R.arc origin origin d → A (w ++ y :: i.map j) = D.correctP x i)
    (noQ : ∀ i, i <:+ w → B (i ++ y :: ((R.arc origin origin d).map j ++ z :: v)) = 0)
    (noP : ∀ i, i <+: v → A (w ++ y :: ((R.arc origin origin d).map j ++ z :: i)) = 0) :
    let t := (R.arc origin origin d).map j
    signed A B (w ++ y :: (t ++ z :: v)) =
      D.response x (Transfer.cuts (suffixes B t z v) (B v) (R.N * d)) := by
  dsimp only
  have len : (R.arc origin origin d).length = R.N * d := by
    rw [R.length_arc]
    simp [dist,Layout.cross]
  rw [D.attachment A B w y j _ z v x hx (R.run_arc ..) localP crossP,
    signed_right_zero A _ w noQ,signed_left_zero _ B v noP,zero_add,add_zero,len]

end Continuation
end CodeCompletion.Lift.Cycle.Numbering
