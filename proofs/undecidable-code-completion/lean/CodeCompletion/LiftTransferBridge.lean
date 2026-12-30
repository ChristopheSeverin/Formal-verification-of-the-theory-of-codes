module

public import CodeCompletion.LiftTransferPaths
public import CodeCompletion.LiftCentralVisibility

/-! # The single-transfer and probe coefficients

All inner paths starting at the origin of a cycle are indexed by length.
The actual outer arcs need not form a finite set. The exceptional set in
the visibility matrix controls the support of both right corrections.
-/

@[expose] public section
noncomputable section

namespace CodeCompletion.Lift.Transfer

open Finset Central
open scoped Classical

variable {U S M : Type*} [Fintype M]

/-- Selection of one natural marker in each stable row. -/
def Selected (l : Visibility U S M) (C : M → ℕ) : Prop :=
  ∀ s, ∑ m, l.stable s m * C m = 1

def probeQ (l : Visibility U S M) (C : M → ℕ) (u : U) :=
  1 - ∑ m, l.actual u m * C m

namespace Selected
variable {l : Visibility U S M} {C : M → ℕ}

theorem bridge (hit : Selected l C) (u : U) :
    (∑ m, l.actual u m * C m) + probeQ l C u = 1 := by
  apply Nat.add_sub_of_le
  rw [← hit (l.cls u)]
  exact sum_le_sum fun m _ => Nat.mul_le_mul_right _ (l.sub u m)

theorem finite (hit : Selected l C) : Set.Finite {u | 0 < probeQ l C u} := by
  apply l.finite.subset
  intro u hu eq
  have he : l.actual u = l.stable (l.cls u) := eq
  change 0 < probeQ l C u at hu
  rw [probeQ,he,hit (l.cls u)] at hu
  omega

theorem binary (hit : Selected l C) (u : U) : probeQ l C u ≤ 1 :=
  (Nat.le_add_left _ _).trans (hit.bridge u).le

end Selected

/-- Stable and actual transfer continuations. -/
def Y (l : Visibility U S M) (T : M → ℕ → ℕ) (s : S) (k : ℕ) :=
  ∑ m, l.stable s m * T m k

def Yw (l : Visibility U S M) (T : M → ℕ → ℕ) (u : U) (k : ℕ) :=
  ∑ m, l.actual u m * T m k

def Qy (l : Visibility U S M) (T : M → ℕ → ℕ) (u : U) (k : ℕ) :=
  Y l T (l.cls u) k - Yw l T u k

def Py (b : Virtual S) (len : S → ℕ) (s : S) (k : ℕ) :=
  b.expand (fun t => Shape.strictPrefix (len t) k) s

/-- For each class, Y followed by the inner factor is one copy of each
path from the end of the designated prefix. This is the cycle identity
applied to the continuations from that class. -/
structure Continuations (l : Visibility U S M) (T : M → ℕ → ℕ)
    (len : S → ℕ) (W : ℕ → ℕ → ℕ) : Prop where
  diagonal : ∀ k, W k k = 1
  factor : ∀ s n, (∑ k ∈ range (n+1), Y l T s k * W k n) = if len s ≤ n then 1 else 0
  finite : ∃ K, ∀ m k, K ≤ k → T m k = 0

variable {l : Visibility U S M} {T : M → ℕ → ℕ} {len : S → ℕ} {W : ℕ → ℕ → ℕ}

theorem restore (u : U) (k : ℕ) : Yw l T u k + Qy l T u k = Y l T (l.cls u) k :=
  Nat.add_sub_of_le (sum_le_sum fun m _ => Nat.mul_le_mul_right _ (l.sub u m))

theorem Continuations.binary (h : Continuations l T len W) (u : U) (k : ℕ) :
    Qy l T u k ≤ 1 := by
  have le : Y l T (l.cls u) k * W k k ≤
      ∑ j ∈ range (k+1), Y l T (l.cls u) j * W j k :=
    single_le_sum (f := fun j => Y l T (l.cls u) j * W j k)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self _))
  rw [h.diagonal,Nat.mul_one,h.factor] at le
  exact (Nat.sub_le ..).trans (le.trans (by split <;> decide))

theorem Continuations.finite_Qy (h : Continuations l T len W) :
    Set.Finite {z : U × ℕ | 0 < Qy l T z.1 z.2} := by
  obtain ⟨K,hK⟩ := h.finite
  let bad := {u | l.actual u ≠ l.stable (l.cls u)}
  have : Fintype bad := l.finite.fintype
  apply (Set.finite_range (fun p : bad × Fin K => (p.1.val,p.2.val))).subset
  rintro ⟨u,k⟩ hk
  have ne : u ∈ bad := by
    intro eq
    have e : l.actual u = l.stable (l.cls u) := eq
    simp [Qy,Y,Yw,e] at hk
  have lt : k < K := by
    by_contra hn
    have e (m : M) := hK m k (Nat.le_of_not_gt hn)
    simp [Qy,Y,e] at hk
  exact ⟨(⟨u,ne⟩,⟨k,lt⟩),rfl⟩

omit [Fintype M] in
theorem binary_Py (b : Virtual S) (s : S) (k : ℕ) : Py b len s k ≤ 1 := by
  apply (Nat.sub_le ..).trans
  change Shape.strictPrefix (len s) k ≤ 1
  unfold Shape.strictPrefix
  split <;> decide

omit [Fintype M] in
theorem finite_Py [Fintype S] (b : Virtual S) :
    Set.Finite {z : S × ℕ | 0 < Py b len z.1 z.2} := by
  let K := univ.sup len
  apply (Set.finite_range (fun p : S × Fin K => (p.1,p.2.val))).subset
  rintro ⟨s,k⟩ h
  have lt : k < len s := by
    by_contra hn
    simp [Py,Virtual.expand,Shape.strictPrefix,hn] at h
  exact ⟨(s,⟨k,lt.trans_le (le_sup (mem_univ s))⟩),rfl⟩

/-- The two transfer terms restore Y. The virtual correction supplies
just the strict prefixes missing from the first two terms. -/
theorem Continuations.bridge [Fintype S] (h : Continuations l T len W)
    (b : Virtual S) (mono : ∀ s t, b.parent s = some t → len t ≤ len s)
    (u : U) (n : ℕ) :
    (∑ k ∈ range (n+1), Yw l T u k * W k n) +
    (∑ k ∈ range (n+1), Qy l T u k * W k n) +
    (∑ s, Py b len s n * b.weight s (l.cls u)) = 1 := by
  have le (s t : S) (e : b.parent s = some t) :
      Shape.strictPrefix (len t) n ≤ Shape.strictPrefix (len s) n := by
    have := mono s t e
    unfold Shape.strictPrefix
    split_ifs <;> omega
  unfold Py
  rw [b.recover _ le,← sum_add_distrib]
  simp only [← Nat.add_mul,restore,h.factor,Shape.strictPrefix]
  split_ifs <;> omega


/-- The factor property used in the transfer follows from the local cycle
factorization after translating lengths by the length of the prefix q.
Here Q is the row of Q at the last phase of that prefix. -/
theorem of_cycle (Q : S → ℕ → ℕ)
    (diag : ∀ k, W k k = 1) (fin : ∃ K, ∀ m k, K ≤ k → T m k = 0)
    (spell : ∀ s k, Y l T s k = if len s ≤ k then Q s (k-len s) else 0)
    (cycle : ∀ s n, (∑ k ∈ range (n+1), Q s k * W (len s + k) (len s + n)) = 1) :
    Continuations l T len W := by
  refine ⟨diag,?_,fin⟩
  intro s n
  by_cases le : len s ≤ n
  · rw [ite_eq_left le]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_assoc,sum_range_add]
    have zero : (∑ k ∈ range (len s), Y l T s k * W k (len s + m)) = 0 := by
      apply sum_eq_zero
      intro k hk
      simp [spell,Nat.not_le_of_lt (mem_range.mp hk)]
    rw [zero,Nat.zero_add]
    exact (sum_congr rfl (fun k _ => by simp [spell])).trans (cycle s m)
  · rw [ite_eq_right le]
    apply sum_eq_zero
    intro k hk
    have := mem_range.mp hk
    simp [spell,show ¬len s ≤ k by omega]

/-- At the terminal probe the right cycle has only its identity. The
proposed word is obtained by the zero left correction and the missing
marker correction on the right. -/
theorem Selected.coefficients {C : M → ℕ} (hit : Selected l C) :
    Set.Finite {u | 0 < probeQ l C u} ∧ (∀ u, probeQ l C u ≤ 1) ∧
    ∀ u, (∑ m, l.actual u m * C m) + probeQ l C u = 1 :=
  ⟨hit.finite,hit.binary,hit.bridge⟩


/-- Action of the visibility matrix on a signed marker vector. -/
def action (l : Visibility U S M) (X : M → ℤ) (u : U) :=
  ∑ m, (l.actual u m : ℤ) * X m

/-- The extra right attachment term G in Q changes the initial master
column S to the stable private column L. The inverse is the action of
P(1-A), so its negative is the required coefficient operation. -/
theorem private_gain {V T N : Type*} [Fintype N]
    {r : Visibility V T N} {tx : M → N → ℕ} (h : Stable l r tx)
    (master : M → ℕ) (ones : ∀ u, ∑ m, l.actual u m * master m = 1)
    (inv : (U → ℤ) → M → ℤ) (inverse : Function.LeftInverse inv (action l))
    (t : T) (m : M) :
    -inv (fun u => (Central.G l r tx u t : ℤ)) m =
      (L r tx t m : ℤ) - master m := by
  let X (m : M) := (master m : ℤ) - L r tx t m
  have act : action l X = fun u => (Central.G l r tx u t : ℤ) := by
    funext u
    have e := congrArg (Nat.cast : ℕ → ℤ) (h.masters master ones u t)
    simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul] at e
    unfold action X
    rw [eq_sub_iff_add_eq.mpr e]
    simp only [mul_sub,sum_sub_distrib]
  rw [← act,inverse X]
  exact neg_sub ..

end CodeCompletion.Lift.Transfer
