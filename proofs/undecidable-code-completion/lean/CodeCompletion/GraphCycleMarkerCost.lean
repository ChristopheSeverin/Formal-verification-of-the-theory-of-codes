module

public import CodeCompletion.GraphCycleRows

/-! # Costs in the row including the neutral origin

The optional signal name gives a uniform statement of the central
delay table at every vertex, including the neutral origin. The period
and offset assigned to the absent signal need no assumption.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Lift.Central

variable {I H G : Type} [Nonempty I] {A : Grid.Axis I H} {n : ℕ}
    {u w : Node I H} {e p : Option H → ℕ}

theorem mark_left (h : reaches A u w) (target : Marker G)
    (he : ∀ a ∈ A.row (row u), e (some a) = Grid.offset (A.variant (row u) a))
    (hp : ∀ a, p (some a) = A.period n a) :
    innerCost true A n u w + literal p (mark w) target =
      leftCost e p (mark u) (mark w) target := by
  cases u with
  | origin =>
    change w = .origin at h
    subst w
    cases target <;> simp [mark,innerCost,literal,leftCost]
  | m i | a i =>
    rcases h with rfl|rfl|⟨(a|j),ha,rfl⟩
    · rfl
    · rfl
    · exact (he a ha).symm
    · cases target <;> rfl
  | b i | z i => rcases h with rfl|rfl|rfl <;> rfl
  | c i => rcases h with rfl|rfl <;> rfl
  | signal t | delta t =>
    rcases t with a|i <;> rcases h with rfl|rfl
    all_goals try rfl
    all_goals cases target <;> simp [mark,innerCost,literal,leftCost,hp]

theorem mark_right (h : reaches A u w)
    (he : ∀ a ∈ A.row (row u), e (some a) = Grid.offset (A.variant (row u) a))
    (hp : ∀ a, p (some a) = A.period n a) :
    innerCost false A n u w = rightCost e p (mark u) (mark w) := by
  cases u with
  | origin =>
    change w = .origin at h
    subst w
    rfl
  | m i | a i =>
    rcases h with rfl|rfl|⟨(a|j),ha,rfl⟩
    · rfl
    · rfl
    · exact (he a ha).symm
    · rfl
  | b i | z i => rcases h with rfl|rfl|rfl <;> rfl
  | c i => rcases h with rfl|rfl <;> rfl
  | signal t | delta t =>
    rcases t with a|i <;> rcases h with rfl|rfl <;> first | rfl | exact (hp a).symm

/-- Literal extra delays start at the computed left contact cost. -/
theorem live_left {M : Type} (hn : 2 ≤ n) (hr : RigidFirst A)
    (site : M → Node I H) (delay : M → ℕ) (u : Node I H) (d : ℕ) (m : M)
    (target : Marker G) (k : ℕ)
    (hd : delay m = literal p (mark (site m)) target + k)
    (hk : k < (innerOrders A hn hr).order (site m))
    (he : ∀ a ∈ A.row (row u), e (some a) = Grid.offset (A.variant (row u) a))
    (hp : ∀ a, p (some a) = A.period n a) :
    let T := timing A (innerOrders A hn hr) (innerCost true A n) site delay
    T.live (u,d) m = T.limit (u,d) m *
      (1 - early d (leftCost e p (mark u) (mark (site m)) target)) := by
  let T := timing A (innerOrders A hn hr) (innerCost true A n) site delay
  by_cases h : reaches A u (site m)
  · have eq := T.first_contact (u,d) m hd hk
    simpa only [T,timing,mark_left h target he hp] using eq
  · simp [Timing.live,Timing.limit,timing,h]

end CodeCompletion.GraphCode
