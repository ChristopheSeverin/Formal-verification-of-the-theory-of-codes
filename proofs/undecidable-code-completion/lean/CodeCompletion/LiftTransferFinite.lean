module

public import CodeCompletion.LiftTransferBridge

/-! # Finite support of the connector corrections

The gap d+1 has at most two turns wherever a correction occurs. Each
correction is binary, and a right private copy active at its gap
automatically supplies the continuation of weight one used by the
subsequent left attachment.
-/

@[expose] public section
noncomputable section

namespace CodeCompletion.Lift.Transfer

open Central

variable {I J H G : Type*}

theorem early_lag {d : ℕ} (late : 2 ≤ d) (s : Bool) : early d (lag s) = 0 := by
  have le : lag s ≤ d := by cases s <;> simp [lag] <;> omega
  simp [early,Nat.not_lt_of_le le]

theorem early_one {d : ℕ} (late : 2 ≤ d) : early d 1 = 0 := by
  simp [early,show ¬d < 1 by omega]

/-- At every gap requiring a private column on the right, the entire
intervening path is a strict prefix of the private transfer. -/
theorem right_private_prefix (B : Shape I H) (h : H) (s : Bool)
    (delay : B.delay (.inl (h,s)) = lag s) (e : ℕ) :
    Shape.strictPrefix ((B.sig (.inl (h,s))).val + B.n * B.delay (.inl (h,s)))
      (B.n * (e+1)) = early e (lag s) := by
  have lo := B.ps (.inl (h,s))
  have hi := (B.sig (.inl (h,s))).isLt
  rw [delay]
  unfold Shape.strictPrefix early
  by_cases active : e < lag s
  · have := Nat.mul_le_mul_left B.n (show e+1 ≤ lag s from active)
    rw [ite_eq_left (by omega),ite_eq_left active]
  · have := Nat.mul_le_mul_left B.n (Nat.le_of_not_gt active)
    rw [Nat.mul_add,Nat.mul_one,ite_eq_right (by omega),ite_eq_right active]

section Left

variable [Fintype I] [Fintype H]

theorem Left.late {d : ℕ} (late : 2 ≤ d) (R : Rectangle I J H G) (A : Axis I H)
    (j : J) (e : ℤ) (period : H → ℕ) (v : Row G)
    (edges : ∀ i h, h ∈ A.row i → R.eta i h = A.eta i h)
    (rows : ∀ i, R.left i = A.row i) (later : H → Bool → ℕ)
    (a : Copy I H) :
    (Left.allocation R A j e period v d edges rows later).share a = 0 := by
  change A.assign (Left.ord R j e v d) (Left.ctl R A j e v d) a = 0
  rcases a with ⟨h,s⟩|i
  · simp [Axis.assign,Left.ord,early_lag late]
  · have two : early d 2 = 0 := by simp [early,Nat.not_lt_of_le late]
    cases v <;> simp [Axis.assign,Left.ctl,Slice.controlShare,early_one late,two]

theorem Probe.late {A : Axis I H} {d : ℕ} (late : 2 ≤ d)
    (P : Probe A) (delay : ℕ) (le : delay ≤ 1) (later : Copy I H → ℕ)
    (a : Copy I H) : (P.allocation delay d later).share a = 0 := by
  change A.assign (fun h s => P.selected h * early d (lag s))
    (fun i => P.control i * early d delay) a = 0
  have no : early d delay = 0 := by simp [early,show ¬d < delay by omega]
  rcases a with ⟨h,s⟩|i <;> simp [Axis.assign,early_lag late,no]

end Left

theorem Right.late [Fintype J] [Fintype G] {e : ℕ} (late : 2 ≤ e)
    (R : Rectangle I J H G) (A : Axis J G)
    (i : I) (d : ℤ) (period : G → ℕ) (x : Marker H)
    (edges : ∀ j g, g ∈ A.row j → R.eta' j g = A.eta j g)
    (rows : ∀ j, R.right j = A.row j) (a : Copy J G) :
    (Right.allocation R A i d period x e edges rows).share a = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply ((Right.allocation R A i d period x e edges rows).available a).trans
  rcases a with ⟨g,s⟩|j <;> simp [Right.cap,early_lag late]

/-- For any finite family of tails and any finite copy set, a correction
with this gap bound has finite support. -/
theorem finite_gap {T C : Type*} [Fintype T] [Fintype C]
    (weight : T → C → ℕ → ℕ) (late : ∀ t c d, 2 ≤ d → weight t c d = 0) :
    Set.Finite {p : T × C × ℕ | 0 < weight p.1 p.2.1 p.2.2} := by
  apply (Set.finite_range
    (fun p : T × C × Fin 2 => (p.1,p.2.1,p.2.2.val))).subset
  rintro ⟨t,c,d⟩ h
  have small : d < 2 := by
    by_contra hn
    simp [late _ _ _ (Nat.le_of_not_gt hn)] at h
  exact ⟨(t,c,⟨d,small⟩),rfl⟩

end CodeCompletion.Lift.Transfer
