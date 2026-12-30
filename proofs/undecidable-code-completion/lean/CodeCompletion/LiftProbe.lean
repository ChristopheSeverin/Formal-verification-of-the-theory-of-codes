module

public import CodeCompletion.LiftConcreteVisibilityBridge

/-! # The polynomial of a terminal probe

Each row selects one of its contacts. At a terminal arc the selected
contact contributes precisely when its cost has been reached. The finite
set of earlier arcs is the entire right correction. We calculate the
coefficient by cancellation on suffixes of actual runs.
-/

@[expose] public noncomputable section

namespace CodeCompletion.Lift.Cycle.Numbering

open ThreeWordCodes ThreeWordCodes.WordSeries Vertex
open scoped ThreeWordCodes.WordSeries Classical

variable {E I S : Type*} {l : Layout I S}

private theorem conv_eq_on_cuts {p q r : Series E} {w : Word E}
    (h : ∀ x y, x ++ y = w → 0 < p x → q y = r y) :
    (p ⋆ q) w = (p ⋆ r) w := by
  induction w generalizing p with
  | nil =>
    by_cases hz : 0 < p []
    · simp [h [] [] rfl hz]
    · simp [Nat.eq_zero_of_not_pos hz]
  | cons a w ih =>
    rw [conv_cons,conv_cons]
    refine congrArg₂ Nat.add ?_ (ih (p := shift a p) ?_)
    · by_cases hz : 0 < p []
      · rw [h [] _ rfl hz]
      · simp [Nat.eq_zero_of_not_pos hz]
    · exact fun x y e => h (a :: x) y (congrArg (List.cons a) e)

structure Selector (o : Orders I S) where
  selected : Set (Vertex I S)
  meet : ∀ u, ∃! v, allowed o u v ∧ v ∈ selected

namespace Selector

variable {o : Orders I S} (D : Selector o) (B : Numbering l)

def target (u : Vertex I S) := (D.meet u).choose

theorem hit (u : Vertex I S) : allowed o u (D.target u) ∧ D.target u ∈ D.selected :=
  (D.meet u).choose_spec.1

def cost (u : Vertex I S) := charge o l u (D.target u)

def C : Set (Word (Vertex I S)) :=
  {x | ∃ v ∈ D.selected, ∃ k < o.order v, B.arc v origin k = x}

def Q : Set (Word (Vertex I S)) :=
  {x | ∃ u d, d < D.cost (l := l) u ∧ B.arc u origin d = x}

theorem memC (u : Vertex I S) (d : ℕ) :
    B.arc u origin d ∈ D.C B ↔ u ∈ D.selected ∧ d < o.order u := by
  refine ⟨?_,fun h => ⟨u,h.1,d,h.2,rfl⟩⟩
  rintro ⟨v,hv,k,hk,e⟩
  have eq := B.terminal_inj (a₁ := (v,k)) (a₂ := (u,d)) e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨hv,hk⟩

theorem memQ (u : Vertex I S) (d : ℕ) :
    B.arc u origin d ∈ D.Q B ↔ d < D.cost (l := l) u := by
  refine ⟨?_,fun h => ⟨u,d,h,rfl⟩⟩
  rintro ⟨v,k,hk,e⟩
  have eq := B.terminal_inj (a₁ := (v,k)) (a₂ := (u,d)) e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact hk

theorem finiteQ : (D.Q B).Finite := by
  let _ : Finite (Vertex I S) := B.vertex_finite
  exact (Set.finite_range (fun t : Σ u, Fin (D.cost (l := l) u) =>
    B.arc t.1 origin t.2.val)).subset (by
      rintro x ⟨u,d,hd,rfl⟩
      exact ⟨⟨u,⟨d,hd⟩⟩,rfl⟩)

theorem finiteC : (D.C B).Finite := by
  let _ : Finite (Vertex I S) := B.vertex_finite
  exact (Set.finite_range (fun t : Σ u, Fin (o.order u) =>
    B.arc t.1 origin t.2.val)).subset (by
      rintro x ⟨u,_,d,hd,rfl⟩
      exact ⟨⟨u,⟨d,hd⟩⟩,rfl⟩)

theorem bridge (u : Vertex I S) (d : ℕ) :
    (B.W o ⋆ poly (D.C B)) (B.arc u origin d) + poly (D.Q B) (B.arc u origin d) = 1 := by
  let v := D.target u
  let c := D.cost (l := l) u
  have step (x y : Word (Vertex I S)) (e : x ++ y = B.arc u origin d)
      (hx : 0 < B.W o x) (hy : y ∈ D.C B) :
      ∃ k, k < o.order v ∧ y = B.arc v origin k ∧ Visible (o.order v) c k d := by
    obtain ⟨w,hw,k,hk,rfl⟩ := hy
    have pos : 0 < (B.W o ⋆ poly {B.arc w origin k}) (B.arc u origin d) :=
      conv_pos.mpr ⟨_,_,e,hx,by simp [poly]⟩
    obtain ⟨ha,hv⟩ := (B.atom_positive o _ _ _ _).mp pos
    have ew : w = v := (D.meet u).unique ⟨ha,hw⟩ (D.hit u)
    subst w
    exact ⟨k,hk,rfl,hv⟩
  by_cases le : c ≤ d
  · have miss : B.arc u origin d ∉ D.Q B := mt (D.memQ B _ _).mp (not_lt_of_ge le)
    obtain ⟨k,⟨hk,vis⟩,uniq⟩ := Visible.unique_natural (n := o.order v) (order_pos o v) le
    have eq : (B.W o ⋆ poly (D.C B)) (B.arc u origin d) =
        (B.W o ⋆ poly {B.arc v origin k}) (B.arc u origin d) := by
      apply conv_eq_on_cuts
      intro x y e hx
      have iff : y ∈ D.C B ↔ y = B.arc v origin k := by
        constructor
        · intro hy
          obtain ⟨j,hj,rfl,hv⟩ := step _ _ e hx hy
          rw [uniq j ⟨hj,hv⟩]
        · rintro rfl
          exact (D.memC B _ _).mpr ⟨(D.hit u).2,hk⟩
      simp only [poly,iff,Set.mem_singleton_iff]
    rw [eq,B.atom_coefficient,ite_eq_left ⟨(D.hit u).1,vis⟩]
    simp [poly,miss]
  · have early : B.arc u origin d ∈ D.Q B := (D.memQ B _ _).mpr (Nat.lt_of_not_ge le)
    have z : (B.W o ⋆ poly (D.C B)) (B.arc u origin d) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨x,y,e,hx,hy⟩ := conv_pos.mp pos
      by_cases h : y ∈ D.C B
      · obtain ⟨k,hk,_,hv⟩ := step _ _ e hx h
        exact le ((Visible.natural hk).mp hv).1
      · simp [poly,h] at hy
    simp [z,poly,early]

theorem coefficient (u : Vertex I S) (d : ℕ) :
    let x := B.arc u origin d
    poly (D.C B) x + (B.P o ⋆ poly (D.Q B)) x =
      B.P o x + ((B.P o ⋆ letters) ⋆ poly (D.Q B)) x := by
  have e : ∀ v, v <:+ B.arc u origin d →
      (B.W o ⋆ poly (D.C B)) v + poly (D.Q B) v = 1 + (B.W o ⋆ 0) v := by
    intro v hv
    obtain ⟨a,k,rfl⟩ := B.suffix_terminal u d hv
    rw [D.bridge]
    have z : (B.W o ⋆ 0) (B.arc a origin k) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨_,_,_,_,bad⟩ := conv_pos.mp pos
      exact (lt_irrefl 0) bad
    rw [z,Nat.add_zero]
  simpa only [Nat.mul_one,Pi.zero_apply,Nat.add_zero] using
    Connector.eliminate (B.W_nil o) (B.factor o u d) e

end Selector
end CodeCompletion.Lift.Cycle.Numbering
