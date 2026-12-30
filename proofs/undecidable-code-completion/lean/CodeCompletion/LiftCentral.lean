module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Ring.Basic

/-! # The central connector

Rows of the left and right visibility matrices are indexed by actual arcs
(which may form infinite sets). Their stable limits are indexed by finitely
many classes. The columns are indexed by the finite marker sets. A marker
may occur with a literal delay outside its natural range. We work with
natural coefficients, including the subtraction at a virtual marker.
-/

@[expose] public section
noncomputable section

namespace CodeCompletion.Lift.Central

open Finset

/-- Visibility data for one side of the connector. The exceptional set
accounts for the finite initial segments that have not yet stabilized. -/
structure Visibility (U S M : Type*) where
  cls : U → S
  actual : U → M → ℕ
  stable : S → M → ℕ
  sub : ∀ u m, actual u m ≤ stable (cls u) m
  seen : ∀ m, ∃ s, stable s m = 1
  finite : Set.Finite {u | actual u ≠ stable (cls u)}

/-- The virtual marker for an ordinary column is the difference of two
markers. The second marker also appears in the twin column. The map
`parent` sends the twin to the ordinary column, with no other links. -/
structure Virtual (S : Type*) where
  parent : S → Option S
  short : ∀ s t, parent s = some t → parent t = none

variable {U V S T M N : Type*}

namespace Virtual
open scoped Classical

variable (b : Virtual T)

/-- Visibility of a natural marker on a given right arc. -/
def weight (s t : T) : ℕ :=
  (if s = t then 1 else 0) + (if b.parent t = some s then 1 else 0)

/-- Rewrite a sum of virtual markers in the natural basis. -/
def expand (g : T → ℕ) (s : T) : ℕ :=
  g s - ((b.parent s).map g).getD 0

theorem recover [Fintype T] (g : T → ℕ)
    (mono : ∀ s t, b.parent s = some t → g t ≤ g s) (t : T) :
    ∑ s, b.expand g s * b.weight s t = g t := by
  unfold weight
  simp only [Nat.mul_add,sum_add_distrib,mul_ite,Nat.mul_one,Nat.mul_zero]
  cases h : b.parent t with
  | none => simp [expand,h]
  | some s =>
    have h' := b.short _ _ h
    simpa [expand,h,h',Nat.add_comm] using Nat.sub_add_cancel (mono _ _ h)

end Virtual

variable [Fintype M] [Fintype N]

/-- Every pair of stable rows selects exactly one marker pair. -/
def Stable (l : Visibility U S M) (r : Visibility V T N) (tx : M → N → ℕ) : Prop :=
  ∀ s t, ∑ m, l.stable s m * (∑ n, tx m n * r.stable t n) = 1

variable (l : Visibility U S M) (r : Visibility V T N) (tx : M → N → ℕ)

/-- Left markers against a stable right class. -/
def L (t : T) (m : M) := ∑ n, tx m n * r.stable t n

/-- Left markers against an actual right suffix. -/
def Tw (w : V) (m : M) := ∑ n, tx m n * r.actual w n

/-- Missing left markers, indexed by the entire right suffix. -/
def Px (m : M) (w : V) := L r tx (r.cls w) m - Tw r tx w m

/-- Deficit against a stable right class at an actual left arc. -/
def G (u : U) (t : T) := 1 - ∑ m, l.actual u m * L r tx t m

/-- Right correction in the natural basis. -/
def Qx (b : Virtual T) (u : U) (t : T) := b.expand (G l r tx u) t

omit [Fintype M] in
theorem Tw_le (w : V) (m : M) : Tw r tx w m ≤ L r tx (r.cls w) m :=
  sum_le_sum (fun n _ => Nat.mul_le_mul_left _ (r.sub w n))

variable {l r tx}

theorem Stable.L_le (h : Stable l r tx) (t : T) (m : M) : L r tx t m ≤ 1 := by
  obtain ⟨s,hs⟩ := l.seen m
  have bound : l.stable s m * L r tx t m ≤ ∑ a, l.stable s a * L r tx t a :=
    single_le_sum (f := fun a => l.stable s a * L r tx t a)
      (fun _ _ => Nat.zero_le _) (mem_univ m)
  simpa [hs] using bound.trans (h s t).le

theorem Stable.tx_le (h : Stable l r tx) (m : M) (n : N) : tx m n ≤ 1 := by
  obtain ⟨t,ht⟩ := r.seen n
  have bound : tx m n * r.stable t n ≤ L r tx t m :=
    single_le_sum (f := fun a => tx m a * r.stable t a)
      (fun _ _ => Nat.zero_le _) (mem_univ n)
  simpa [ht] using bound.trans (h.L_le t m)

theorem Stable.Px_le (h : Stable l r tx) (m : M) (w : V) : Px r tx m w ≤ 1 :=
  (Nat.sub_le ..).trans (h.L_le _ _)

theorem Stable.total_le (h : Stable l r tx) (u : U) (t : T) :
    ∑ m, l.actual u m * L r tx t m ≤ 1 := by
  rw [← h (l.cls u) t]
  exact sum_le_sum fun m _ => Nat.mul_le_mul_right _ (l.sub u m)

theorem Stable.G_identity (h : Stable l r tx) (u : U) (t : T) :
    (∑ m, l.actual u m * L r tx t m) + G l r tx u t = 1 :=
  Nat.add_sub_of_le (h.total_le u t)

theorem Qx_le (b : Virtual T) (u : U) (t : T) : Qx l r tx b u t ≤ 1 :=
  (Nat.sub_le ..).trans (Nat.sub_le ..)

theorem Px_finite : Set.Finite {z : M × V | 0 < Px r tx z.1 z.2} := by
  let bad := {w | r.actual w ≠ r.stable (r.cls w)}
  have : Fintype bad := r.finite.fintype
  apply (Set.finite_range (fun p : M × bad => (p.1,p.2.val))).subset
  rintro ⟨m,w⟩ hw
  refine ⟨(m,⟨w,?_⟩),rfl⟩
  intro eq
  have he : r.actual w = r.stable (r.cls w) := eq
  simp [Px,Tw,L,he] at hw

theorem Stable.Qx_finite [Finite T] (h : Stable l r tx) (b : Virtual T) :
    Set.Finite {z : U × T | 0 < Qx l r tx b z.1 z.2} := by
  let bad := {u | l.actual u ≠ l.stable (l.cls u)}
  have : Fintype bad := l.finite.fintype
  have : Fintype T := Fintype.ofFinite T
  apply (Set.finite_range (fun p : bad × T => (p.1.val,p.2))).subset
  rintro ⟨u,t⟩ hu
  refine ⟨(⟨u,?_⟩,t),rfl⟩
  intro eq
  have he : l.actual u = l.stable (l.cls u) := eq
  have hz : G l r tx u t = 0 := by
    unfold G
    rw [he,show (∑ m, l.stable (l.cls u) m * L r tx t m) = 1 from h _ _]
  change 0 < G l r tx u t - _ at hu
  omega


/-- The bridge identity in the column at w. The three terms are
`W_l T_x W_r`, `Q_x W_r` and `W_l P_x`. The two outside factors of
the right-hand side have coefficient one on every arc. -/
theorem Stable.bridge [Fintype T] (h : Stable l r tx) (b : Virtual T)
    (mono : ∀ u s t, b.parent s = some t → G l r tx u t ≤ G l r tx u s)
    (u : U) (w : V) :
    (∑ m, l.actual u m * Tw r tx w m) +
    (∑ t, Qx l r tx b u t * b.weight t (r.cls w)) +
    (∑ m, l.actual u m * Px r tx m w) = 1 := by
  unfold Qx
  rw [b.recover _ (mono u),Nat.add_right_comm,← sum_add_distrib]
  have e (m : M) : l.actual u m * Tw r tx w m + l.actual u m * Px r tx m w =
      l.actual u m * L r tx (r.cls w) m := by
    rw [← Nat.mul_add,Px,Nat.add_sub_of_le (Tw_le ..)]
  simp only [e]
  exact h.G_identity _ _


omit [Fintype M] in
/-- Exact expansion of the P correction as a sum over late right
markers. Each summand keeps the original left marker. -/
theorem Px_losses (m : M) (w : V) :
    Px r tx m w = ∑ n, tx m n * (r.stable (r.cls w) n - r.actual w n) := by
  apply Nat.sub_eq_of_eq_add'
  unfold L Tw
  rw [← sum_add_distrib]
  exact sum_congr rfl fun n _ => by
    rw [← Nat.mul_add,Nat.add_sub_of_le (r.sub w n)]

/-- G counts precisely the stable contacts lost on the left. -/
theorem Stable.losses (h : Stable l r tx) (u : U) (t : T) :
    G l r tx u t =
      ∑ m, (l.stable (l.cls u) m - l.actual u m) * L r tx t m := by
  unfold G
  apply Nat.sub_eq_of_eq_add'
  rw [← sum_add_distrib]
  have eq (m : M) : l.actual u m * L r tx t m +
      (l.stable (l.cls u) m - l.actual u m) * L r tx t m =
      l.stable (l.cls u) m * L r tx t m := by
    rw [← Nat.add_mul,Nat.add_sub_of_le (l.sub u m)]
  simp only [eq]
  exact (h _ _).symm

/-- Natural-coefficient form of `G = W_l(S_l-L)` for a column of
all master markers S, characterized by `W_l S = Ω_l`. -/
theorem Stable.masters (h : Stable l r tx) (S' : M → ℕ)
    (master : ∀ u, ∑ m, l.actual u m * S' m = 1) (u : U) (t : T) :
    G l r tx u t + (∑ m, l.actual u m * L r tx t m) =
      ∑ m, l.actual u m * S' m := by
  rw [master,Nat.add_comm]
  exact h.G_identity _ _

/-- Multiplication by the two inverses extracts the prescribed
single-connector coefficient. This identity holds in any associative
ring, without any commutation of path factors. The equations involving
Ω use only paths incident with the connector. -/
theorem extract {A : Type*} [Ring A]
    (Wl Wr Pl Qr Al Ar Ωl Ωr z Tz Pz Qz : A)
    (leftT : Pl * (1-Al) * Wl * Tz = Tz) (leftP : Pl * (1-Al) * Wl * Pz = Pz)
    (rightT : Tz * (Wr * ((1-Ar) * Qr)) = Tz) (rightQ : Qz * (Wr * ((1-Ar) * Qr)) = Qz)
    (src : Pl * (1-Al) * Ωl * z = Pl * z)
    (dst : z * Ωr * ((1-Ar) * Qr) = z * Qr)
    (bridge : Wl * Tz * Wr + Qz * Wr + Wl * Pz = Ωl * z * Ωr) :
    Tz = Pl * z * Qr + Pl * (Al-1) * Qz + Pz * (Ar-1) * Qr := by
  let a := Pl * (1-Al)
  let b := (1-Ar) * Qr
  have eq := congrArg (fun x : A => a * x * b) bridge
  change a * (Wl * Tz * Wr + Qz * Wr + Wl * Pz) * b = a * (Ωl * z * Ωr) * b at eq
  have e₁ : a * (Wl * Tz * Wr) * b = Tz := by
    rw [← mul_assoc a _ Wr,← mul_assoc a Wl Tz,leftT,mul_assoc Tz Wr b,rightT]
  have e₂ : a * (Qz * Wr) * b = a * Qz := by
    rw [mul_assoc a (Qz * Wr) b,mul_assoc Qz Wr b,rightQ]
  have e₃ : a * (Wl * Pz) * b = Pz * b := by
    rw [← mul_assoc a Wl Pz,leftP]
  have e₄ : a * (Ωl * z * Ωr) * b = Pl * z * Qr := by
    rw [← mul_assoc a _ Ωr,← mul_assoc a Ωl z,src,
      mul_assoc Pl z Ωr,mul_assoc Pl _ b,dst,← mul_assoc Pl z Qr]
  simp only [mul_add,add_mul,e₁,e₂,e₃,e₄] at eq
  have split : Tz = Pl * z * Qr - Pz * b - a * Qz := by
    rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq]
    exact eq
  rw [split,show Al - 1 = -(1-Al) by rw [neg_sub],
    show Ar - 1 = -(1-Ar) by rw [neg_sub]]
  simp only [a,b,mul_neg,neg_mul,sub_eq_add_neg,mul_assoc]
  rw [add_right_comm]

end CodeCompletion.Lift.Central
