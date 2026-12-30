module

public import CodeCompletion.LiftCentralRows
public import Mathlib.Order.Bounds.Basic

/-! # Visibility matrices and finite corrections

Turn counts may be arbitrarily large, whereas the sets of phases and
markers are finite. The cost criterion bounds all exceptional arcs.
-/

@[expose] public section
noncomputable section

namespace CodeCompletion.Lift.Central

open Finset
open scoped Classical

variable {U S M V T N : Type*}

/-- A finite family of markers and the Q contacts to them. A contact
cost includes any turn added by concatenating the two shortest arcs. -/
structure Timing (U M : Type*) where
  allowed : U → M → Prop
  cost : U → M → ℕ
  period : M → ℕ
  delay : M → ℕ
  own : ∀ m, ∃ u, allowed u m

namespace Timing

variable (A : Timing U M)

def live (a : U × ℕ) (m : M) : ℕ :=
  if A.allowed a.1 m ∧ Cycle.Visible (A.period m) (A.cost a.1 m) (A.delay m) a.2
    then 1 else 0

def limit (a : U × ℕ) (m : M) : ℕ :=
  if A.allowed a.1 m ∧ Nat.ModEq (A.period m) (A.cost a.1 m + A.delay m) a.2
    then 1 else 0

theorem delayed (a : U × ℕ) (m : M) :
    A.live a m = A.limit a m * (1 - early a.2 (A.cost a.1 m + A.delay m)) := by
  unfold live limit early
  rw [Cycle.Visible.criterion]
  by_cases le : A.cost a.1 m + A.delay m ≤ a.2
  · simp [le,Nat.not_lt_of_le le]
  · simp [le,Nat.lt_of_not_ge le]

theorem sub (a : U × ℕ) (m : M) : A.live a m ≤ A.limit a m := by
  rw [delayed]
  simpa using Nat.mul_le_mul_left (A.limit a m) (Nat.sub_le 1 (early a.2 (A.cost a.1 m + A.delay m)))

theorem own_limit (m : M) : ∃ a : U × ℕ, A.limit a m = 1 := by
  obtain ⟨u,hu⟩ := A.own m
  exact ⟨(u,A.cost u m + A.delay m),by simp [limit,hu,Nat.ModEq]⟩

theorem exceptions [Finite U] [Finite M] :
    Set.Finite {a | A.live a ≠ A.limit a} := by
  have : Fintype U := Fintype.ofFinite U
  have : Fintype M := Fintype.ofFinite M
  obtain ⟨b,hb⟩ := (Set.finite_range
    (fun p : U × M => A.cost p.1 p.2 + A.delay p.2)).bddAbove
  apply (Set.finite_range (fun p : U × Fin b => (p.1,p.2.val))).subset
  rintro ⟨u,d⟩ he
  have lt : d < b := by
    by_contra hn
    apply he
    funext m
    have le : A.cost u m + A.delay m ≤ b := hb ⟨(u,m),rfl⟩
    rw [delayed]
    simp [early,show ¬d < A.cost u m + A.delay m by omega]
  exact ⟨(u,⟨d,lt⟩),rfl⟩

/-- Compress the stable rows by any classification that preserves their
coefficients. The exceptional set is still finite. -/
def compress [Finite U] [Finite M] (cls : U × ℕ → S) (stable : S → M → ℕ)
    (agree : ∀ a, A.limit a = stable (cls a)) : Visibility (U × ℕ) S M where
  cls := cls
  actual := A.live
  stable := stable
  sub a m := by rw [← agree]; exact A.sub _ _
  seen m := by
    obtain ⟨a,ha⟩ := A.own_limit m
    exact ⟨cls a,by rw [← agree]; exact ha⟩
  finite := by simp only [← agree]; exact A.exceptions

/-- The phase and residue modulo any common multiple of the orders always
provide such a finite classification. -/
def residues [Finite U] [Finite M] {n : ℕ} (hn : 0 < n)
    (dvd : ∀ m, A.period m ∣ n) : Visibility (U × ℕ) (U × Fin n) M := by
  refine A.compress (fun a => (a.1,⟨a.2%n,Nat.mod_lt _ hn⟩))
    (fun a => A.limit (a.1,a.2.val)) ?_
  intro a
  funext m
  have e : Nat.ModEq (A.period m) (A.cost a.1 m + A.delay m) a.2 ↔
      Nat.ModEq (A.period m) (A.cost a.1 m + A.delay m) (a.2%n) := by
    simp [Nat.ModEq,Nat.mod_mod_of_dvd _ (dvd m)]
  simp only [limit,e]


/-- Any marker containing a literal extra delay p and a remaining natural
index k < n first appears at the cost plus p. -/
theorem first_contact (a : U × ℕ) (m : M) {p k : ℕ}
    (delay : A.delay m = p+k) (hk : k < A.period m) :
    A.live a m = A.limit a m * (1 - early a.2 (A.cost a.1 m + p)) := by
  let c := A.cost a.1 m + p
  have onset : A.cost a.1 m + A.delay m = c + k := by unfold c; omega
  by_cases le : c ≤ a.2
  · have eq : A.live a m = A.limit a m := by
      unfold live limit
      rw [Cycle.Visible.criterion,onset]
      by_cases good : Nat.ModEq (A.period m) (c + k) a.2
      · have congr : Nat.ModEq (A.period m) k (a.2-c) :=
          Nat.ModEq.add_left_cancel' c (by rwa [Nat.add_sub_of_le le])
        have same : k = (a.2-c) % A.period m := by
          simpa [Nat.ModEq,Nat.mod_eq_of_lt hk] using congr
        have hle : c + k ≤ a.2 := by
          have := Nat.mod_le (a.2-c) (A.period m)
          omega
        simp [hle]
      · simp [good]
    rw [eq]
    simp [early,show ¬a.2 < A.cost a.1 m + p from Nat.not_lt_of_le le]
  · have small : a.2 < A.cost a.1 m + p := Nat.lt_of_not_ge le
    rw [delayed]
    simp [early,small,show a.2 < A.cost a.1 m + A.delay m by omega]

end Timing


variable {H G : Type*}
variable [Fintype M] [Fintype N]

/-- Relation between concrete marker indices and a phase table. The `collect`
field groups stable contacts by the two phases, keeping their multiplicities.
The `cost` field identifies the first occurrence of each active left marker.
It need only hold after the right class has been selected. -/
structure Evaluation (H G : Type*) (l : Visibility U S M) (r : Visibility V T N)
    (tx : M → N → ℕ) (b : Virtual T) where
  onto : Function.Surjective l.cls
  phase : M → Marker H
  phase' : N → Marker G
  start : U → Marker H
  turns : U → ℕ
  col : T → Row G
  slice : U → T → Slice H G
  eta : U → H → ℕ
  period : H → ℕ
  bound : ∀ u t h, h ∈ (slice u t).left → eta u h ≤ 2
  paired : ∀ s t, b.parent s = some t →
    virtual.parent (col s) = some (col t) ∧ ∀ u, slice u s = slice u t
  collect : ∀ u t (f : Marker H → Marker G → ℕ),
    (∑ m, l.stable (l.cls u) m *
      (∑ n, tx m n * r.stable t n * f (phase m) (phase' n))) =
    (slice u t).count (classOf (start u)) (col t)
      (fun x y => (slice u t).entry x y * f x y)
  cost : ∀ u t m n, 0 < tx m n → 0 < r.stable t n →
    l.actual u m = l.stable (l.cls u) m *
      (1 - early (turns u) (leftCost (eta u) period (start u) (phase m) (phase' n)))

namespace Evaluation

variable {l : Visibility U S M} {r : Visibility V T N}
    {tx : M → N → ℕ} {b : Virtual T} (A : Evaluation H G l r tx b)
include A

theorem stable : Stable l r tx := by
  intro s t
  obtain ⟨u,rfl⟩ := A.onto s
  simpa using (A.collect u t (fun _ _ => 1)).trans
    (by simpa using (A.slice u t).unique_stable (classOf (A.start u)) (A.col t))

/-- The actual matrix deficit is the one computed by the finite table. -/
theorem deficit (u : U) (t : T) : Central.G l r tx u t =
    (A.slice u t).deficit (A.eta u) A.period (A.start u) (A.col t) (A.turns u) := by
  unfold Central.G Slice.deficit
  rw [← A.collect u t (fun x y => 1 - early (A.turns u)
    (leftCost (A.eta u) A.period (A.start u) x y))]
  apply congrArg (1 - ·)
  refine sum_congr rfl fun m _ => ?_
  unfold L
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  by_cases p : 0 < tx m n
  · by_cases q : 0 < r.stable t n
    · rw [A.cost _ _ _ _ p q]
      ac_rfl
    · simp [Nat.eq_zero_of_not_pos q]
  · simp [Nat.eq_zero_of_not_pos p]

theorem monotone (u : U) (s t : T) (h : b.parent s = some t) :
    Central.G l r tx u t ≤ Central.G l r tx u s := by
  obtain ⟨hcol,hsame⟩ := A.paired s t h
  rw [A.deficit,A.deficit,hsame u]
  exact (A.slice u t).monotone _ _ (A.bound u t) _ _ _ _ hcol

/-- Finite binary corrections with the required bridge identity. -/
theorem completion [Fintype T] :
    Set.Finite {z : M × V | 0 < Px r tx z.1 z.2} ∧
    Set.Finite {z : U × T | 0 < Qx l r tx b z.1 z.2} ∧
    (∀ m n, tx m n ≤ 1) ∧ (∀ m w, Px r tx m w ≤ 1) ∧
    (∀ u t, Qx l r tx b u t ≤ 1) ∧
    ∀ u w, (∑ m, l.actual u m * Tw r tx w m) +
      (∑ t, Qx l r tx b u t * b.weight t (r.cls w)) +
      (∑ m, l.actual u m * Px r tx m w) = 1 :=
  ⟨Px_finite,A.stable.Qx_finite b,A.stable.tx_le,A.stable.Px_le,Qx_le b,
    A.stable.bridge b A.monotone⟩

end Evaluation


/-- The nonnegative marker basis. The ordinary and twin rows use
the marker of m and that of b respectively. -/
def representative : Row G → Marker G
  | .ordinary => .m
  | .twin => .b
  | .rigid => .c
  | .control => .f
  | .priv g => .delta g

theorem representative_cost (eta period : G → ℕ) (u : Marker G) (s : Row G) :
    rightCost eta period u (representative s) = 0 := by
  cases s <;> cases u <;> rfl

/-- On each stable row, the natural basis has exactly the visibility
used by the bridge identity. No transient term changes these entries. -/
theorem representative_seen (B : Finset G) (s t : Row G) :
    see B t (fun y => if y = representative s then 1 else 0) = virtual.weight s t := by
  cases s <;> cases t <;> simp [see,representative,Virtual.weight,virtual,eq_comm]

/-- Summing all virtual basis elements removes the b marker and keeps
each master marker once. -/
theorem sum_virtual (s : Row G) :
    virtual.expand (fun _ => 1) s = if s = .twin then 0 else 1 := by
  cases s <;> simp [Virtual.expand,virtual]

end CodeCompletion.Lift.Central
