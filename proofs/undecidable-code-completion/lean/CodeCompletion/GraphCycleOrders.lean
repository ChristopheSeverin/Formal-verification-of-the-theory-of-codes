module

public import CodeCompletion.GraphArcsOrder
public import CodeCompletion.GraphViewPanels

/-! # The orders and incidences of the four compiled cycles

An ordinary signal has a private master of order n, including when
the signal itself is rigid. The two vertices of a control pair are
both rigid. On an outer cycle every order is one.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Reading.Graph Lift.Cycle Grid.Replicate Grid.Replicate.Blocks
open scoped Classical

variable {I H : Type} {n : ℕ}

def RigidFirst (A : Grid.Axis I H) : Prop :=
  ∀ i h, h ∈ A.row i → A.rigid h → A.variant i h = false

def controlDelay (i j : I) := if i = j then some (0 : ℕ) else none

def innerOrders (A : Grid.Axis I H) (hn : 2 ≤ n) (hr : RigidFirst A) :
    Orders I (H ⊕ I) where
  n := n
  positive := by omega
  period := Sum.elim (A.period n) (fun _ => 1)
  pos := by
    rintro (a|i)
    · let _ : NeZero n := ⟨by omega⟩
      exact A.period_pos a
    · exact Nat.one_pos
  divides := by
    rintro (a|i)
    · change A.period n a ∣ n
      unfold Grid.Axis.period
      split <;> simp
    · exact one_dvd _
  master := Sum.elim (fun _ => n) (fun _ => 1)
  master_pos := by rintro (a|i) <;> simp; omega
  master_dvd := by rintro (a|i) <;> simp
  dvd_master := by
    rintro (a|i)
    · change A.period n a ∣ n
      unfold Grid.Axis.period
      split <;> simp
    · exact one_dvd _
  delay i := Sum.elim
    (fun a => if a ∈ A.row i then some (A.variant i a).toNat else none)
    (controlDelay i)
  lt := by
    rintro i (a|k) j hj
    · by_cases ha : a ∈ A.row i
      · simp only [Sum.elim_inl,ite_eq_left ha,Option.some.injEq] at hj
        subst j
        change (A.variant i a).toNat < A.period n a
        unfold Grid.Axis.period
        split
        next h => rw [hr i a ha h]; decide
        next => have := Bool.toNat_le (A.variant i a); omega
      · simp [ha] at hj
    · simp [controlDelay,ite_eq_iff] at hj
      simp [← hj.2]

def outerOrders (A : Grid.Axis I H) : Orders I (Copy A ⊕ I) where
  n := 1
  positive := Nat.one_pos
  period _ := 1
  pos _ := Nat.one_pos
  divides _ := dvd_refl _
  master _ := 1
  master_pos _ := Nat.one_pos
  master_dvd _ := dvd_refl _
  dvd_master _ := dvd_refl _
  delay i := Sum.elim (fun w => if exposed A i w then some 0 else none) (controlDelay i)
  lt := by
    rintro i (w|k) j hj <;> simp [controlDelay,ite_eq_iff] at hj <;> omega

variable {A : Grid.Axis I H} (hn : 2 ≤ n) (hr : RigidFirst A)

theorem inner_rigid (x : Vertex I (H ⊕ I)) (hx : Phase.Rigid (vertexPhase x)) :
    (innerOrders A hn hr).order x = 1 := by
  rcases x with _|i|i|i|i|i|(h|i)|(h|i) <;> first | rfl | exact False.elim hx

theorem inner_rigid_signal (a : H) (ha : A.rigid a) :
    (innerOrders A hn hr).order (.signal (.inl a)) = 1 := by
  change A.period n a = 1
  simp [Grid.Axis.period,ha]

theorem outer_one (x : Vertex I (Copy A ⊕ I)) : (outerOrders A).order x = 1 := by
  cases x <;> rfl

theorem inner_delay (i : I) (a : H) (k : ℕ) :
    (innerOrders A hn hr).delay i (.inl a) = some k ↔
      a ∈ A.row i ∧ (A.variant i a).toNat = k := by
  simp [innerOrders,ite_eq_iff]

theorem outer_delay (i : I) (a : Copy A) (k : ℕ) :
    (outerOrders A).delay i (.inl a) = some k ↔ exposed A i a ∧ 0 = k := by
  simp [outerOrders,ite_eq_iff]

theorem offset_eq (s : Bool) : s.toNat + 1 = Grid.offset s := by cases s <;> rfl

section Compiled
open Clock.Post.Effective Clock.Post.Effective.Links
open Clock.Post.Effective.Links.Layout

theorem panel_first (d : Bool) (e : Instructions) : RigidFirst (side d e) := by
  rintro (i|z) (a|b) ha h <;> try rfl
  rcases a with a|p
  · obtain ⟨t,ht,rfl⟩ := ((exposure e d).mem i a).mp
      (by simpa [side,Grid.Panels.axis] using ha)
    change (exposure e d).principal.variant i (.inl ((exposure e d).name t)) = false
    rw [(exposure e d).variant ht]
    change Links.rigid d (name d t) at h
    change mode d t = false
    rcases t with ((x|⟨a,p,b⟩)|x) <;> first | rfl | exact False.elim h
  · rfl

theorem normalized_first (A : Grid.Axis I H) (h : RigidFirst A) :
    RigidFirst (normalized A) := by
  intro i a ha he
  exact h i.1 a.1.val ((mem_prune A _ _).mp ((Grid.Replicate.mem _ _ _).mp ha).1) he

theorem left_first (e : Instructions) : RigidFirst (Links.A e) :=
  normalized_first _ (panel_first false e)

theorem right_first (e : Instructions) : RigidFirst (Links.B e) :=
  normalized_first _ (panel_first true e)

end Compiled
end CodeCompletion.GraphCode
