module

public import CodeCompletion.LiftResidues

/-!
# Single transfers on numbered cycles

An outer cycle of order one feeds an arbitrary inner cycle. For each
outer row the stable continuation series factors as a specified path q
followed by Q. Only coefficients on paths from the inner origin are
needed. The P correction supplies strict prefixes of q. The Q correction
restores the contacts still missing on a short outer arc.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Lift.Cycle.Numbering

open ThreeWordCodes ThreeWordCodes.WordSeries Vertex
open scoped ThreeWordCodes.WordSeries Classical

variable {E I S J U : Type*} {l : Layout I S} {r : Layout J U}

abbrev Q (R : Numbering r) (p : Orders J U) := poly (R.language (right p))

def V (R : Numbering r) (p : Orders J U) :=
  kleene (poly (R.turns p)) ⋆ R.P p

theorem V_nil (R : Numbering r) (p : Orders J U) : R.V p [] = 1 := by
  simp [V,P,poly,R.left_empty]

theorem QV (R : Numbering r) (p : Orders J U) (x : Word (Vertex J U))
    (h : x.IsChain R.follows) : (R.Q p ⋆ R.V p) x = 1 := by
  rw [V,← conv_assoc]
  exact R.whole p x h

theorem atom_prepend (g : Series E) (x y : Word E) :
    (poly {x} ⋆ g) (x ++ y) = g y := by
  have rev : backwards (poly {x}) = poly {x.reverse} := by
    funext w
    have e : w.reverse = x ↔ w = x.reverse := List.reverse_eq_iff
    by_cases h : w = x.reverse <;> simp [backwards,poly,e,h]
  have h := atom_append (backwards g) y.reverse x.reverse
  rw [← rev,← backwards_conv,backwards,backwards,List.reverse_append,
    List.reverse_reverse,List.reverse_reverse] at h
  exact h

theorem Runs.prefix_of_length {R : Numbering r} {u v w : Vertex J U}
    {x y : Word (Vertex J U)} (p : R.Runs u x v) (q : R.Runs u y w)
    (len : x.length ≤ y.length) : x <+: y := by
  induction p generalizing y with
  | nil => exact List.nil_prefix
  | cons _ ih =>
    cases q with
    | nil => simp at len
    | cons h =>
      obtain ⟨z,e⟩ := ih h (by simpa using len)
      exact ⟨z,by rw [List.cons_append,e]⟩

theorem Runs.of_prefix {R : Numbering r} {u v : Vertex J U} {x y : Word (Vertex J U)}
    (p : R.Runs u y v) (h : x <+: y) : ∃ t, R.Runs u x t := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨t,a,_⟩ := p.split
  exact ⟨t,a⟩

def strict (x : Word E) : Series E :=
  fun y => if y <+: x ∧ y.length < x.length then 1 else 0

/-- Among paths from the same origin, every path either contains the
designated prefix or is one of its strict prefixes. -/
theorem prefix_cover (R : Numbering r) (p : Orders J U) {v w : Vertex J U}
    {x y : Word (Vertex J U)} (hx : R.Runs origin x v) (hy : R.Runs origin y w) :
    ((poly {x} ⋆ R.Q p) ⋆ R.V p) y + strict x y = 1 := by
  rw [conv_assoc]
  by_cases le : x.length ≤ y.length
  · have hs : strict x y = 0 := by simp [strict,Nat.not_lt_of_ge le]
    rw [hs,Nat.add_zero]
    obtain ⟨z,rfl⟩ := hx.prefix_of_length hy le
    obtain ⟨_,_,endrun⟩ := hy.split
    rw [atom_prepend,R.QV p z endrun.chain]
  · have lt := Nat.lt_of_not_ge le
    have hs : strict x y = 1 := by simp [strict,hy.prefix_of_length hx lt.le,lt]
    have zero : (poly {x} ⋆ R.Q p ⋆ R.V p) y = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨a,b,e,ha,_⟩ := conv_pos.mp h
      have ea : a = x := by
        by_contra hn
        simp [poly,hn] at ha
      exact le (ea ▸ (show a <+: y from ⟨b,e⟩).length_le)
    rw [zero,hs]

variable (L : Numbering l) (R : Numbering r) (o : Orders I S) (p : Orders J U)
    [Fintype (Vertex I S)]

structure Continuation (L : Numbering l) (R : Numbering r)
    (o : Orders I S) (p : Orders J U) where
  T : Vertex I S → Series (Vertex J U)
  q : Vertex I S → Word (Vertex J U)
  dest : Vertex I S → Vertex J U
  rigid : ∀ v, o.order v = 1
  run : ∀ u, R.Runs origin (q u) (dest u)
  constant : ∀ u, q (base u) = q u
  nested : ∀ i, (q (m i)).length ≤ (q (b i)).length
  sum : ∀ u y t, R.Runs origin y t →
    (∑ v with allowed o u v, T v y) = (poly {q u} ⋆ R.Q p) y

namespace Continuation
variable {L R o p} (D : Continuation L R o p)

/-- Restrict prescribed continuations to words starting at the inner
origin. This makes the support assertion independent of other words. -/
def term (v : Vertex I S) : Series (Vertex J U) :=
  fun y => if ∃ t, R.Runs origin y t then D.T v y else 0

theorem term_eq (v : Vertex I S) {y : Word (Vertex J U)} {t : Vertex J U}
    (hy : R.Runs origin y t) : D.term v y = D.T v y :=
  ite_eq_left ⟨t,hy⟩

def stable (u : Vertex I S) : Series (Vertex J U) :=
  fun y => ∑ v with allowed o u v, D.term v y

def actual (a : Vertex I S × ℕ) : Series (Vertex J U) :=
  fun y => ∑ v, (L.columns o id (fun _ => 0)).actual a v * D.term v y

def target (x : Word (Vertex I S)) : Series (Vertex J U) :=
  fun y => L.weighted id (fun _ => 0) (fun v => D.term v y) x

def correctQ (x : Word (Vertex I S)) : Series (Vertex J U) :=
  fun y => L.extend (fun a => D.stable a.1 y - D.actual a y) x

theorem stable_eq (u : Vertex I S) {y : Word (Vertex J U)} {t : Vertex J U}
    (hy : R.Runs origin y t) : D.stable u y = (poly {D.q u} ⋆ R.Q p) y := by
  simp only [stable,D.term_eq _ hy,D.sum u y t hy]


theorem stable_matrix (a : Vertex I S × ℕ) (y : Word (Vertex J U)) :
    D.stable a.1 y =
      ∑ v, (L.columns o id (fun _ => 0)).stable (classify o a) v * D.term v y := by
  obtain ⟨u,d⟩ := a
  rw [stable,Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [columns_stable]
  by_cases h : allowed o u v <;>
    simp [Central.Timing.limit,timing,D.rigid,Nat.ModEq,Nat.mod_one,h]

theorem actual_le (a : Vertex I S × ℕ) (y : Word (Vertex J U)) :
    D.actual a y ≤ D.stable a.1 y := by
  rw [D.stable_matrix a]
  exact Finset.sum_le_sum fun v _ =>
    Nat.mul_le_mul_right _ ((L.columns o id (fun _ => 0)).sub a v)

theorem restore (u : Vertex I S) (d : ℕ) :
    (fun y => (L.W o ⋆ fun x => D.target x y) (L.arc u origin d)) +
      D.correctQ (L.arc u origin d) = D.stable u := by
  funext y
  rw [Pi.add_apply,correctQ,extend_terminal]
  change (L.W o ⋆ L.weighted id (fun _ => 0) (fun v => D.term v y)) (L.arc u origin d) +
    (D.stable u y - D.actual (u,d) y) = D.stable u y
  rw [columns_actual]
  exact Nat.add_sub_of_le (D.actual_le (u,d) y)

theorem restored_paths (u : Vertex I S) {y : Word (Vertex J U)} {t : Vertex J U}
    (hy : R.Runs origin y t) :
    (D.stable u ⋆ R.V p) y + strict (D.q u) y = 1 := by
  have eq : (D.stable u ⋆ R.V p) y = ((poly {D.q u} ⋆ R.Q p) ⋆ R.V p) y := by
    refine Connector.restrict ?_ (fun _ _ => rfl)
    intro x hx
    obtain ⟨v,hv⟩ := hy.of_prefix hx
    exact D.stable_eq u hv
  rw [eq]
  exact prefix_cover R p (D.run u) hy

theorem nested_prefix (y : Word (Vertex J U)) (s t : Column o)
    (h : (virtual o).parent s = some t) : strict (D.q t.site) y ≤ strict (D.q s.site) y := by
  obtain ⟨⟨i,hs,ht⟩,_⟩ := (Column.parent_iff s t).mp h
  rw [hs,ht]
  have sub := (D.run (m i)).prefix_of_length (D.run (b i)) (D.nested i)
  by_cases hy : y <+: D.q (m i) ∧ y.length < (D.q (m i)).length
  · have hb := And.intro (hy.1.trans sub) (hy.2.trans_le (D.nested i))
    simp [strict,hy,hb]
  · simp [strict,hy]

variable [Fintype (Column o)]

def correctP (x : Word (Vertex I S)) (y : Word (Vertex J U)) : ℕ :=
  L.weighted Column.site Column.idx
    ((virtual o).expand fun s => strict (D.q s.site) y) x

theorem recover (u : Vertex I S) (d : ℕ) (y : Word (Vertex J U)) :
    (L.W o ⋆ (fun x => D.correctP x y)) (L.arc u origin d) = strict (D.q u) y := by
  show (L.W o ⋆ L.weighted Column.site Column.idx
    ((virtual o).expand fun s => strict (D.q s.site) y)) (L.arc u origin d) = _
  rw [L.column_sum o,(virtual o).recover _ (D.nested_prefix y)]
  exact congrArg (fun x => strict x y) (D.constant u)

/-- One transfer, on every arc ending and every path beginning at the
corresponding origin. -/
theorem bridge (u : Vertex I S) (d : ℕ) {y : Word (Vertex J U)} {t : Vertex J U}
    (hy : R.Runs origin y t) :
    let x := L.arc u origin d
    (L.W o ⋆ (fun i => (D.target i ⋆ R.V p) y)) x +
      (D.correctQ x ⋆ R.V p) y + (L.W o ⋆ (fun i => D.correctP i y)) x = 1 := by
  dsimp only
  rw [Connector.interchange,← Pi.add_apply,← add_conv,D.restore,D.recover]
  exact D.restored_paths u hy


/-- Inversion at a single connector in local direction. The left input
may be any word ending at the outer origin, including the empty word,
and likewise for a word starting at the inner origin. -/
theorem extract {x : Word (Vertex I S)} {y : Word (Vertex J U)}
    {u : Vertex I S} {v : Vertex J U} (hx : L.Runs u x origin) (hy : R.Runs origin y v) :
    D.target x y + ((L.P o ⋆ (fun i => D.correctQ i y)) x + (D.correctP x ⋆ R.Q p) y) =
      ((L.P o ⋆ letters) ⋆ (fun i => D.correctQ i y)) x +
        (L.P o x * R.Q p y + ((D.correctP x ⋆ letters) ⋆ R.Q p) y) := by
  obtain ⟨d,rfl⟩ := hx.as_arc
  refine Connector.extract D.target D.correctP D.correctQ _ _
    (L.W_nil o) (R.V_nil p) (L.factor o u d) ?_ ?_
  · intro w hw
    obtain ⟨a,b,e⟩ := hw
    rw [← e] at hy
    obtain ⟨_,q,_⟩ := hy.split
    obtain ⟨_,_,p'⟩ := q.split
    exact R.QV p _ p'.chain
  · intro z hz w hw
    obtain ⟨a,k,rfl⟩ := L.suffix_terminal u d hz
    obtain ⟨t,ht⟩ := hy.of_prefix hw
    exact D.bridge a k ht

end Continuation
end CodeCompletion.Lift.Cycle.Numbering
