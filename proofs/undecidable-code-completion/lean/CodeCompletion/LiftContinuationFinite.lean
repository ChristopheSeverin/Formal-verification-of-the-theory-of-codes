module

public import CodeCompletion.LiftContinuation

/-!
# Finite support of single-transfer series

A nonzero outer correction has a witness in the exceptional set of the
outer visibility table. Its continuation is one of finitely many paths.
For the other correction the inner word must be a strict prefix of a
specified path. The bridge identity also precludes collisions.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Lift.Cycle.Numbering.Continuation

open ThreeWordCodes ThreeWordCodes.WordSeries Vertex
open scoped ThreeWordCodes.WordSeries Classical

variable {E I S J U : Type*} {l : Layout I S} {r : Layout J U}
    {L : Numbering l} {R : Numbering r} {o : Orders I S} {p : Orders J U}
    [Fintype (Vertex I S)] (D : Continuation L R o p)

theorem target_iff (x : Word (Vertex I S)) (y : Word (Vertex J U)) :
    0 < D.target x y ↔ ∃ v, 0 < D.term v y ∧ L.arc v origin 0 = x :=
  L.weighted_iff id (fun _ => 0) _ _

theorem correctQ_iff (x : Word (Vertex I S)) (y : Word (Vertex J U)) :
    0 < D.correctQ x y ↔ ∃ a, D.actual a y < D.stable a.1 y ∧ L.terminal a = x := by
  rw [correctQ,extend_iff]
  exact exists_congr fun a => and_congr_left' (by omega)

theorem term_le (v : Vertex I S) (y : Word (Vertex J U)) : D.term v y ≤ D.stable v y :=
  Finset.single_le_sum (f := fun t => D.term t y) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨0,right_unit o v⟩⟩)

theorem stable_run {u : Vertex I S} {y : Word (Vertex J U)} (h : 0 < D.stable u y) :
    ∃ t, R.Runs origin y t := by
  by_contra hn
  simp [stable,term,hn] at h

theorem stable_finite :
    Set.Finite {y | ∃ u, 0 < D.stable u y} := by
  let paths (u : Vertex I S) :=
    (fun z => D.q u ++ z) '' R.language (right p)
  apply (Set.finite_iUnion (f := paths)
    (fun u => (R.right_finite p).image (fun z => D.q u ++ z))).subset
  rintro y ⟨u,hu⟩
  obtain ⟨t,ht⟩ := D.stable_run hu
  rw [D.stable_eq u ht] at hu
  obtain ⟨a,b,e,ha,hb⟩ := conv_pos.mp hu
  have ea : a = D.q u := by by_contra h; simp [poly,h] at ha
  have mem : b ∈ R.language (right p) := by by_contra h; simp [Q,poly,h] at hb
  exact Set.mem_iUnion.mpr ⟨u,b,mem,ea ▸ e⟩

theorem finite_target :
    Set.Finite {z : Word (Vertex I S) × Word (Vertex J U) | 0 < D.target z.1 z.2} := by
  apply ((Set.finite_range (fun v => L.arc v origin 0)).prod D.stable_finite).subset
  rintro ⟨x,y⟩ h
  obtain ⟨v,hv,rfl⟩ := (D.target_iff x y).mp h
  exact ⟨⟨v,rfl⟩,v,hv.trans_le (D.term_le v y)⟩

theorem finiteQ :
    Set.Finite {z : Word (Vertex I S) × Word (Vertex J U) | 0 < D.correctQ z.1 z.2} := by
  let A := L.columns o id (fun _ => 0)
  apply ((A.finite.image L.terminal).prod D.stable_finite).subset
  rintro ⟨x,y⟩ h
  obtain ⟨a,ha,rfl⟩ := (D.correctQ_iff x y).mp h
  refine ⟨⟨a,?_,rfl⟩,a.1,(Nat.zero_le _).trans_lt ha⟩
  intro eq
  have eq' : A.actual a = A.stable (A.cls a) := eq
  rw [D.stable_matrix a] at ha
  exact ha.ne (Finset.sum_congr rfl fun v _ => congrArg (· * D.term v y) (congrFun eq' v))

variable [Fintype (Column o)]

theorem correctP_iff (x : Word (Vertex I S)) (y : Word (Vertex J U)) :
    0 < D.correctP x y ↔ ∃ t,
      0 < (virtual o).expand (fun s => strict (D.q s.site) y) t ∧
        L.arc t.site origin t.idx = x :=
  L.weighted_iff Column.site Column.idx _ _

theorem prefix_of_correctP (x : Word (Vertex I S)) (y : Word (Vertex J U))
    (h : 0 < D.correctP x y) :
    ∃ t : Column o, y <+: D.q t.site ∧ y.length < (D.q t.site).length ∧
      L.arc t.site origin t.idx = x := by
  obtain ⟨t,ht,rfl⟩ := (D.correctP_iff x y).mp h
  have hs : 0 < strict (D.q t.site) y := ht.trans_le (Nat.sub_le ..)
  unfold strict at hs
  split at hs
  next h => exact ⟨t,h.1,h.2,rfl⟩
  next => contradiction

theorem finiteP :
    Set.Finite {z : Word (Vertex I S) × Word (Vertex J U) | 0 < D.correctP z.1 z.2} := by
  have fin : Set.Finite (⋃ t : Column o, {y | y ∈ (D.q t.site).inits}) :=
    Set.finite_iUnion fun _ => List.finite_toSet _
  apply ((Set.finite_range (fun t : Column o => L.arc t.site origin t.idx)).prod fin).subset
  rintro ⟨x,y⟩ h
  obtain ⟨t,ht,_,rfl⟩ := D.prefix_of_correctP x y h
  exact ⟨⟨t,rfl⟩,Set.mem_iUnion.mpr ⟨t,(List.mem_inits ..).mpr ht⟩⟩


theorem supported (x : Word (Vertex I S)) (y : Word (Vertex J U))
    (h : 0 < D.target x y + D.correctQ x y + D.correctP x y) :
    (∃ u, L.Runs u x origin) ∧ ∃ v, R.Runs origin y v := by
  by_cases ht : 0 < D.target x y
  · obtain ⟨u,hu,rfl⟩ := (D.target_iff x y).mp ht
    exact ⟨⟨u,L.run_arc ..⟩,D.stable_run (hu.trans_le (D.term_le u y))⟩
  by_cases hq : 0 < D.correctQ x y
  · obtain ⟨a,ha,rfl⟩ := (D.correctQ_iff x y).mp hq
    exact ⟨⟨_,L.run_arc a.1 origin a.2⟩,D.stable_run ((Nat.zero_le _).trans_lt ha)⟩
  obtain ⟨t,hy,_,rfl⟩ := D.prefix_of_correctP x y (by omega)
  exact ⟨⟨_,L.run_arc ..⟩,(D.run t.site).of_prefix hy⟩

private theorem first_le (q : Series E) (unit : q [] = 1)
    (f : Series E) (x : Word E) : f x ≤ (q ⋆ f) x := by
  cases x with
  | nil => simp [unit]
  | cons a x => rw [conv_cons,unit,Nat.one_mul]; exact Nat.le_add_right _ _

private theorem last_le (q : Series E) (unit : q [] = 1)
    (f : Series E) (x : Word E) : f x ≤ (f ⋆ q) x := by
  induction x generalizing f with
  | nil => simp [unit]
  | cons a x ih => exact (ih (shift a f)).trans (Nat.le_add_left _ _)

/-- The three polynomials have disjoint support and binary coefficients. -/
theorem binary (x : Word (Vertex I S)) (y : Word (Vertex J U)) :
    D.target x y + D.correctQ x y + D.correctP x y ≤ 1 := by
  by_cases h : 0 < D.target x y + D.correctQ x y + D.correctP x y
  · obtain ⟨⟨u,hx⟩,v,hy⟩ := D.supported x y h
    obtain ⟨d,rfl⟩ := hx.as_arc
    let a := L.arc u origin d
    have t := (last_le (R.V p) (R.V_nil p) (D.target a) y).trans
      (first_le (L.W o) (L.W_nil o) (fun i => (D.target i ⋆ R.V p) y) a)
    have q := last_le (R.V p) (R.V_nil p) (D.correctQ a) y
    have c := first_le (L.W o) (L.W_nil o) (fun i => D.correctP i y) a
    exact (Nat.add_le_add (Nat.add_le_add t q) c).trans_eq (D.bridge u d hy)
  omega

end CodeCompletion.Lift.Cycle.Numbering.Continuation
