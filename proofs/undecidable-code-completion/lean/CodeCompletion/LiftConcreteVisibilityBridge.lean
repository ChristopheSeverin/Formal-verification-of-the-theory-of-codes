module

public import CodeCompletion.LiftConcreteVisibilityColumns
public import CodeCompletion.LiftConnector

/-!
# Concrete connector coefficients

The two-cycle series are functions of the words on either side of the
distinguished letter. Right words are reversed. The correction terms have
finite support, because a nonzero coefficient has a witness in the finite
set of exceptional indices. The inversion uses only cuts of actual runs.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Lift.Cycle.Numbering

open ThreeWordCodes ThreeWordCodes.WordSeries Vertex
open scoped ThreeWordCodes.WordSeries Classical

variable {I S J T M N : Type*} {l : Layout I S} {r : Layout J T}
    (B : Numbering l) (o : Orders I S)

def terminal (a : Vertex I S × ℕ) := B.arc a.1 origin a.2

theorem terminal_inj : Function.Injective B.terminal := by
  rintro ⟨u,d⟩ ⟨v,e⟩ h
  change B.arc u origin d = B.arc v origin e at h
  have p := B.run_arc u origin d
  rw [h] at p
  obtain rfl := p.same_start (B.run_arc v origin e)
  exact Prod.ext rfl (B.arc_inj h)

/-- Extend a function on terminal arcs by zero on every other word. -/
def extend (f : Vertex I S × ℕ → ℕ) : Series (Vertex I S) :=
  fun x => if h : ∃ t, B.terminal t = x then f h.choose else 0

theorem extend_terminal (f : Vertex I S × ℕ → ℕ) (u : Vertex I S) (d : ℕ) :
    B.extend f (B.arc u origin d) = f (u,d) := by
  have h : ∃ t, B.terminal t = B.arc u origin d := ⟨(u,d),rfl⟩
  rw [extend,dite_eq_left h]
  exact congrArg f (B.terminal_inj (a₂ := (u,d)) h.choose_spec)

theorem extend_pos {f : Vertex I S × ℕ → ℕ} {x : Word (Vertex I S)}
    (h : 0 < B.extend f x) : ∃ t, 0 < f t ∧ B.terminal t = x := by
  unfold extend at h
  split at h
  next e => exact ⟨_,h,e.choose_spec⟩
  next => contradiction

theorem weighted_pos [Fintype M] {site : M → Vertex I S} {delay weight : M → ℕ}
    {x : Word (Vertex I S)} (h : 0 < B.weighted site delay weight x) :
    ∃ i, 0 < weight i ∧ B.arc (site i) origin (delay i) = x := by
  by_contra hn
  have zero : B.weighted site delay weight x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hw : 0 < weight i
    · have ne : x ≠ B.arc (site i) origin (delay i) := fun e => hn ⟨i,hw,e.symm⟩
      simp [poly,ne]
    · simp [Nat.eq_zero_of_not_pos hw]
  exact h.ne' zero

theorem suffix_terminal (u : Vertex I S) (d : ℕ) {x : Word (Vertex I S)}
    (h : x <:+ B.arc u origin d) : ∃ v k, x = B.arc v origin k := by
  obtain ⟨a,e⟩ := h
  have p := B.run_arc u origin d
  rw [← e] at p
  obtain ⟨v,_,q⟩ := p.split
  exact ⟨v,q.as_arc⟩

theorem W_nil : B.W o [] = 1 := by simp [W,poly,B.right_empty]

abbrev P : Series (Vertex I S) := poly (B.language (left o))

theorem factor (u : Vertex I S) (d : ℕ) (x : Word (Vertex I S))
    (h : x <:+: B.arc u origin d) : (B.W o ⋆ B.P o) x = 1 := by
  obtain ⟨a,b,e⟩ := h
  have p := B.run_arc u origin d
  rw [← e] at p
  obtain ⟨w,q,_⟩ := p.split
  obtain ⟨v,_,t⟩ := q.split
  exact B.whole o _ t.chain

/-- Finite left and right marker tables and the matrix of prescribed
pairs. The concrete word functions below are defined even for a matrix
that fails the stable covering test. -/
structure Link (l : Layout I S) (r : Layout J T) (o : Orders I S) (p : Orders J T)
    (M N : Type*) where
  L : Numbering l
  R : Numbering r
  leftSite : M → Vertex I S
  leftDelay : M → ℕ
  rightSite : N → Vertex J T
  rightDelay : N → ℕ
  tx : M → N → ℕ

namespace Link
variable {o} {p : Orders J T} (D : Link l r o p M N)
    [Fintype M] [Fintype N]

abbrev leftTable := D.L.columns o D.leftSite D.leftDelay
abbrev rightTable := D.R.columns p D.rightSite D.rightDelay

def leftMarker (i : M) := D.L.arc (D.leftSite i) origin (D.leftDelay i)
def rightMarker (j : N) := D.R.arc (D.rightSite j) origin (D.rightDelay j)

/-- Coefficient on a word with the connector removed at the indicated cut. -/
def target (x : Word (Vertex I S)) : Series (Vertex J T) :=
  backwards fun y => ∑ i, D.R.weighted D.rightSite D.rightDelay (D.tx i) y *
    poly {D.leftMarker i} x

def correctP (x : Word (Vertex I S)) (y : Word (Vertex J T)) : ℕ :=
  D.L.weighted D.leftSite D.leftDelay
    (fun i => D.R.extend (Central.Px D.rightTable D.tx i) y.reverse) x

variable [Fintype (Column p)]

def correctQ (x : Word (Vertex I S)) : Series (Vertex J T) :=
  backwards (D.R.weighted Column.site Column.idx
    (fun t => D.L.extend (fun a => Central.Qx D.leftTable D.rightTable D.tx (virtual p) a t) x))

omit [Fintype (Column p)] in
theorem target_column (x : Word (Vertex I S)) (v : Vertex J T) (e : ℕ) :
    (D.target x ⋆ backwards (D.R.W p)) (D.R.arc v origin e).reverse =
      D.L.weighted D.leftSite D.leftDelay (Central.Tw D.rightTable D.tx (v,e)) x := by
  rw [target,← backwards_conv,backwards,List.reverse_reverse,finite_conv]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.R.columns_actual,Nat.mul_comm]
  apply congrArg (poly {D.leftMarker i} x * ·)
  exact Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _

omit [Fintype (Column p)] in
theorem termP (u : Vertex I S) (v : Vertex J T) (d e : ℕ) :
    (D.L.W o ⋆ (fun x => D.correctP x (D.R.arc v origin e).reverse))
      (D.L.arc u origin d) =
      ∑ i, D.leftTable.actual (u,d) i * Central.Px D.rightTable D.tx i (v,e) := by
  simp only [correctP,List.reverse_reverse,extend_terminal]
  exact D.L.columns_actual o _ _ _ _ _

theorem termQ (u : Vertex I S) (v : Vertex J T) (d e : ℕ) :
    (D.correctQ (D.L.arc u origin d) ⋆ backwards (D.R.W p)) (D.R.arc v origin e).reverse =
      ∑ t, Central.Qx D.leftTable D.rightTable D.tx (virtual p) (u,d) t *
        (virtual p).weight t (D.rightTable.cls (v,e)) := by
  simp only [correctQ,extend_terminal,← backwards_conv,backwards,List.reverse_reverse]
  exact D.R.column_sum p _ _ _


/-- The two matrix assertions needed to invert the connector. -/
structure Balanced : Prop where
  stable : Central.Stable D.leftTable D.rightTable D.tx
  mono : ∀ a s t, (virtual p).parent s = some t →
    Central.G D.leftTable D.rightTable D.tx a t ≤ Central.G D.leftTable D.rightTable D.tx a s

omit [Fintype (Column p)] in
/-- The phase-table evaluation supplies the two matrix assertions. -/
theorem balanced_of_evaluation {H G : Type*}
    (ev : Central.Evaluation H G D.leftTable D.rightTable D.tx (virtual p)) :
    D.Balanced := ⟨ev.stable,ev.monotone⟩

/-- The bridge identity with both outside series evaluated on actual words. -/
theorem bridge (h : D.Balanced) (u : Vertex I S) (v : Vertex J T) (d e : ℕ) :
    let x := D.L.arc u origin d
    let y := (D.R.arc v origin e).reverse
    (D.L.W o ⋆ (fun i => (D.target i ⋆ backwards (D.R.W p)) y)) x +
      (D.correctQ x ⋆ backwards (D.R.W p)) y +
      (D.L.W o ⋆ (fun i => D.correctP i y)) x = 1 := by
  dsimp only
  simp only [target_column,termP,termQ,columns_actual]
  exact h.stable.bridge (virtual p) h.mono (u,d) (v,e)

/-- Connector inversion on the arc pair. This has the natural-number
form with both subtracted coefficients moved to the left-hand side. -/
theorem extract (h : D.Balanced) (u : Vertex I S) (v : Vertex J T) (d e : ℕ) :
    let x := D.L.arc u origin d
    let y := (D.R.arc v origin e).reverse
    let a := D.L.P o
    let b := backwards (D.R.P p)
    D.target x y + ((a ⋆ (fun i => D.correctQ i y)) x + (D.correctP x ⋆ b) y) =
      ((a ⋆ letters) ⋆ (fun i => D.correctQ i y)) x +
        (a x * b y + ((D.correctP x ⋆ letters) ⋆ b) y) := by
  dsimp only
  refine Connector.extract (W := D.L.W o) (V := backwards (D.R.W p))
    D.target D.correctP D.correctQ _ _ (D.L.W_nil o) (D.R.W_nil p) (D.L.factor o u d) ?_ ?_
  · intro y hy
    rw [← backwards_conv]
    exact D.R.factor p v e _ (by simpa using hy.reverse)
  · intro x hx y hy
    obtain ⟨i,k,rfl⟩ := D.L.suffix_terminal u d hx
    obtain ⟨j,t,eq⟩ := D.R.suffix_terminal v e (x := y.reverse) (by simpa using hy.reverse)
    rw [← List.reverse_reverse y,eq]
    exact D.bridge h i j k t

omit [Fintype (Column p)] in
theorem finiteP : Set.Finite {z : Word (Vertex I S) × Word (Vertex J T) | 0 < D.correctP z.1 z.2} := by
  apply ((Central.Px_finite (r := D.rightTable) (tx := D.tx)).image
    (fun z => (D.leftMarker z.1,(D.R.terminal z.2).reverse))).subset
  rintro ⟨x,y⟩ h
  obtain ⟨i,hi,hx⟩ := D.L.weighted_pos h
  obtain ⟨a,ha,hy⟩ := D.R.extend_pos hi
  exact ⟨(i,a),ha,Prod.ext hx (by simp [hy])⟩

theorem finiteQ (h : D.Balanced) : Set.Finite {z : Word (Vertex I S) × Word (Vertex J T) | 0 < D.correctQ z.1 z.2} := by
  apply ((h.stable.Qx_finite (virtual p)).image
    (fun z => (D.L.terminal z.1,(D.R.arc z.2.site origin z.2.idx).reverse))).subset
  rintro ⟨x,y⟩ hz
  obtain ⟨i,hi,hy⟩ := D.R.weighted_pos hz
  obtain ⟨a,ha,hx⟩ := D.L.extend_pos hi
  exact ⟨(a,i),ha,Prod.ext hx (by simp [hy])⟩


end Link

theorem weighted_iff [Fintype M] (site : M → Vertex I S) (delay weight : M → ℕ)
    (x : Word (Vertex I S)) :
    0 < B.weighted site delay weight x ↔
      ∃ i, 0 < weight i ∧ B.arc (site i) origin (delay i) = x := by
  refine ⟨B.weighted_pos,?_⟩
  rintro ⟨i,hi,rfl⟩
  have bound : poly {B.arc (site i) origin (delay i)} (B.arc (site i) origin (delay i)) *
      weight i ≤ B.weighted site delay weight (B.arc (site i) origin (delay i)) :=
    Finset.single_le_sum (f := fun j => poly {B.arc (site j) origin (delay j)}
      (B.arc (site i) origin (delay i)) * weight j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [poly,Set.mem_singleton_iff,ite_true,Nat.one_mul] at bound
  exact hi.trans_le bound

theorem extend_iff (f : Vertex I S × ℕ → ℕ) (x : Word (Vertex I S)) :
    0 < B.extend f x ↔ ∃ t, 0 < f t ∧ B.terminal t = x := by
  refine ⟨B.extend_pos,?_⟩
  rintro ⟨⟨u,d⟩,h,rfl⟩
  exact h.trans_eq (B.extend_terminal f u d).symm

namespace Link
variable {o} {p : Orders J T} (D : Link l r o p M N)
    [Fintype M] [Fintype N]

theorem target_iff (x : Word (Vertex I S)) (y : Word (Vertex J T)) :
    0 < D.target x y ↔
      ∃ i j, 0 < D.tx i j ∧ D.leftMarker i = x ∧ (D.rightMarker j).reverse = y := by
  have eq : D.target x y = D.L.weighted D.leftSite D.leftDelay
      (fun i => D.R.weighted D.rightSite D.rightDelay (D.tx i) y.reverse) x :=
    Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _
  rw [eq,weighted_iff]
  constructor
  · rintro ⟨i,hi,hx⟩
    obtain ⟨j,hj,hy⟩ := D.R.weighted_pos hi
    exact ⟨i,j,hj,hx,by simp [rightMarker,hy]⟩
  · rintro ⟨i,j,hj,hx,hy⟩
    refine ⟨i,(D.R.weighted_iff _ _ _ _).mpr ⟨j,hj,?_⟩,hx⟩
    rw [← hy,List.reverse_reverse]
    rfl

theorem finite_target :
    Set.Finite {z : Word (Vertex I S) × Word (Vertex J T) | 0 < D.target z.1 z.2} := by
  apply (Set.finite_range
    (fun z : M × N => (D.leftMarker z.1,(D.rightMarker z.2).reverse))).subset
  rintro ⟨x,y⟩ h
  obtain ⟨i,j,_,hx,hy⟩ := (D.target_iff x y).mp h
  exact ⟨(i,j),Prod.ext hx hy⟩

theorem correctP_iff (x : Word (Vertex I S)) (y : Word (Vertex J T)) :
    0 < D.correctP x y ↔ ∃ i a, 0 < Central.Px D.rightTable D.tx i a ∧
      D.leftMarker i = x ∧ (D.R.terminal a).reverse = y := by
  rw [correctP,weighted_iff]
  constructor
  · rintro ⟨i,hi,hx⟩
    obtain ⟨a,ha,hy⟩ := D.R.extend_pos hi
    exact ⟨i,a,ha,hx,by simp [hy]⟩
  · rintro ⟨i,a,ha,hx,hy⟩
    exact ⟨i,(D.R.extend_iff _ _).mpr ⟨a,ha,by rw [← hy,List.reverse_reverse]⟩,hx⟩

variable [Fintype (Column p)]

theorem correctQ_iff (x : Word (Vertex I S)) (y : Word (Vertex J T)) :
    0 < D.correctQ x y ↔ ∃ a t, 0 < Central.Qx D.leftTable D.rightTable D.tx (virtual p) a t ∧
      D.L.terminal a = x ∧ (D.R.arc t.site origin t.idx).reverse = y := by
  rw [correctQ,backwards,weighted_iff]
  constructor
  · rintro ⟨i,hi,hy⟩
    obtain ⟨a,ha,hx⟩ := D.L.extend_pos hi
    exact ⟨a,i,ha,hx,by simp [hy]⟩
  · rintro ⟨a,t,ha,hx,hy⟩
    exact ⟨t,(D.L.extend_iff _ _).mpr ⟨a,ha,hx⟩,by rw [← hy,List.reverse_reverse]⟩


private theorem first_le {E : Type*} (q : Series E) (unit : q [] = 1)
    (f : Series E) (x : Word E) : f x ≤ (q ⋆ f) x := by
  cases x with
  | nil => simp [unit]
  | cons a x => rw [conv_cons,unit,Nat.one_mul]; exact Nat.le_add_right _ _

private theorem last_le {E : Type*} (q : Series E) (unit : q [] = 1)
    (f : Series E) (x : Word E) : f x ≤ (f ⋆ q) x := by
  induction x generalizing f with
  | nil => simp [unit]
  | cons a x ih => exact (ih (shift a f)).trans (Nat.le_add_left _ _)

/-- Even when two indices might name identical words, stability and
monotonicity rule out every collision of terms with positive weight. -/
theorem binary (h : D.Balanced) (x : Word (Vertex I S)) (y : Word (Vertex J T)) :
    D.target x y + D.correctQ x y + D.correctP x y ≤ 1 := by
  have terminal (u : Vertex I S) (v : Vertex J T) (d e : ℕ) :
      let a := D.L.arc u origin d
      let b := (D.R.arc v origin e).reverse
      D.target a b + D.correctQ a b + D.correctP a b ≤ 1 := by
    let a := D.L.arc u origin d
    let b := (D.R.arc v origin e).reverse
    let g := backwards (D.R.W p)
    have unit : g [] = 1 := D.R.W_nil p
    have t := (last_le g unit (D.target a) b).trans
      (first_le (D.L.W o) (D.L.W_nil o) (fun i => (D.target i ⋆ g) b) a)
    have q := last_le g unit (D.correctQ a) b
    have c := first_le (D.L.W o) (D.L.W_nil o) (fun i => D.correctP i b) a
    exact (Nat.add_le_add (Nat.add_le_add t q) c).trans_eq (D.bridge h u v d e)
  by_cases ht : 0 < D.target x y
  · obtain ⟨i,j,_,rfl,rfl⟩ := (D.target_iff x y).mp ht
    exact terminal (D.leftSite i) (D.rightSite j) (D.leftDelay i) (D.rightDelay j)
  by_cases hq : 0 < D.correctQ x y
  · obtain ⟨⟨u,d⟩,t,_,rfl,rfl⟩ := (D.correctQ_iff x y).mp hq
    exact terminal u t.site d t.idx
  by_cases hp : 0 < D.correctP x y
  · obtain ⟨i,⟨v,e⟩,_,rfl,rfl⟩ := (D.correctP_iff x y).mp hp
    exact terminal (D.leftSite i) v (D.leftDelay i) e
  omega

end Link
end CodeCompletion.Lift.Cycle.Numbering
