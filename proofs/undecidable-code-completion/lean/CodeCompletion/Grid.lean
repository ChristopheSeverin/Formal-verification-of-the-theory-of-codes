module

public import CodeCompletion.ReadingTests
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Simultaneous extraction of the rectangle system

A single signal can occur in many rows with either variant. We infer one
order per signal and one mask per variant, and the same binary matrix
works in all intersections. This distinction matters when reconstructing
the common convolution operators.
-/

@[expose] public section
namespace CodeCompletion.Grid

open ThreeWordCodes Reading InformationTheory

variable {I J H G : Type}

structure Axis (I H : Type) where
  row : I → Finset H
  variant : I → H → Bool
  rigid : H → Prop

structure Values (A : Axis I H) where
  n : H → ℕ
  pos : ∀ h, 0 < n h
  fixed : ∀ h, A.rigid h → n h = 1
  mask : H → Bool → ℕ → Prop
  used : ∀ i h, h ∈ A.row i → ∃ c, c < n h ∧ mask h (A.variant i h) c

variable {A : Axis I H} {B : Axis J G}

abbrev Values.Index (U : Values A) (i : I) := (h : ↥(A.row i)) × Fin (U.n h.val)

structure Data (A : Axis I H) (B : Axis J G) where
  U : Values A
  V : Values B
  F : H → G → ℤ → ℤ → Prop
  periodic : ∀ h g s t, F h g s t ↔ F h g (s % U.n h) (t % V.n g)

def Data.term (D : Data A B) (i : I) (j : J) (k l : ℤ)
    (t : D.U.Index i × D.V.Index j) : Prop :=
  D.U.mask t.1.1.val (A.variant i t.1.1.val) t.1.2.val ∧
  D.V.mask t.2.1.val (B.variant j t.2.1.val) t.2.2.val ∧
  D.F t.1.1.val t.2.1.val (k - t.1.2.val) (l - t.2.2.val)

/-- Equation (R), with one summand for each pair of signal residues. -/
def Data.Solves (D : Data A B) (pins : H → G → Prop) : Prop :=
  (∀ h g, pins h g → D.F h g 0 0) ∧
  ∀ i j k l, (∑ t, indicator (D.term i j k l t)) = 1

/-- The order-independent data on one side of the central connector. -/
structure Side (A : Axis I H) where
  front : I → ℕ → List Bool
  source : H → Bool → ℕ → List Bool
  turn : List Bool
  first : H → List Bool
  last : H → List Bool
  split : ∀ h, turn = first h ++ last h
  early : ∀ h, (first h).length < turn.length
  distinct : Function.Injective fun h => (first h).length
  padding : ∀ i N, ∃ p, front i N = List.replicate N true ++ p

namespace Side

variable (S : Side A)

def cycle (h : H) := S.last h ++ S.first h

def row (i : I) : Row Bool ↥(A.row i) where
  front := S.front i
  source h := S.source h.val (A.variant i h.val)
  turn := S.turn
  first h := S.first h.val
  last h := S.last h.val
  split h := S.split h.val
  early h := S.early h.val
  distinct := fun _ _ e => Subtype.ext (S.distinct e)
  order _ := 1
  positive _ := Nat.one_pos

structure Tests (M : Set (List Bool)) (b : ℕ) : Prop where
  rigid : ∀ h, A.rigid h → S.cycle h ∈ M
  entries : ∀ i, (S.row i).Entries M
  signals : ∀ h, SignalTest M false true b (S.cycle h)
  transfer : ∀ i h, h ∈ A.row i → ∃ d e, S.source h (A.variant i h) d ++ S.first h ++
    wordPow (S.cycle h) e ∈ M

variable {M : Set (List Bool)} {b : ℕ}

def hasResidue (M : Set (List Bool)) (n : H → ℕ) (h : H) (s : Bool) (c : ℕ) : Prop :=
  ∃ d e, e % n h = c ∧
    S.source h s d ++ S.first h ++ wordPow (S.cycle h) e ∈ Products M

theorem infer_values (hM : IsUniquelyDecodable M) (bound : ∀ w ∈ M, w.length ≤ b)
    (tests : S.Tests M b) :
    ∃ U : Values A, U.mask = S.hasResidue M U.n ∧
      ∀ i, ((S.row i).withOrders (fun h => U.n h.val) (fun h => U.pos h.val)).Prepared M := by
  have hex (h : H) := ((tests.signals h).order hM bound).exists
  choose n hn using hex
  have fixed (h : H) (r : A.rigid h) : n h = 1 :=
    rigid_order hM (tests.rigid h r) (hn h).2
  have used (i : I) (h : H) (hh : h ∈ A.row i) :
      ∃ c, c < n h ∧ S.hasResidue M n h (A.variant i h) c := by
    obtain ⟨d,e,ht⟩ := tests.transfer i h hh
    exact ⟨e % n h, Nat.mod_lt _ (hn h).1, d, e, rfl,
      SmallestNoncompletable.mem_star_of_mem ht⟩
  exact ⟨⟨n, fun h => (hn h).1, fixed, S.hasResidue M n, used⟩, rfl,
    fun i => ⟨fun h => (hn h.val).2, tests.entries i⟩⟩

end Side

variable (L : Side A) (R : Side B) (x : List Bool)

structure Tests (pins : H → G → Prop) (M : Set (List Bool)) (b : ℕ) : Prop where
  left : L.Tests M b
  right : R.Tests (backward M) b
  cross : ∀ i j, WindowTests (L.row i) (R.row j) M false true b x
  prescribed : ∀ h g, pins h g → L.last h ++ x ++ (R.last g).reverse ∈ M

theorem extract {pins : H → G → Prop} {M : Set (List Bool)} {b : ℕ}
    (hM : IsMaximalCode M) (ho : [true] ∈ M) (hb : 0 < b)
    (bound : ∀ w ∈ M, w.length ≤ b) (tests : Tests L R x pins M b) :
    ∃ D : Data A B, D.Solves pins := by
  obtain ⟨U,hu,hL⟩ := L.infer_values hM.1 bound tests.left
  obtain ⟨V,hv,hR⟩ := R.infer_values (backward_code hM.1) (backward_bound bound) tests.right
  let F (h : H) (g : G) (s t : ℤ) := ∃ p q : ℕ,
    (p : ℤ) % U.n h = s % U.n h ∧ (q : ℤ) % V.n g = t % V.n g ∧
    wordPow (L.cycle h) p ++ L.last h ++ x ++
      (wordPow (R.cycle g) q ++ R.last g).reverse ∈ Products M
  have per (h : H) (g : G) (s t : ℤ) : F h g s t ↔ F h g (s % U.n h) (t % V.n g) := by
    simp [F]
  refine ⟨⟨U,V,F,per⟩, ?_, ?_⟩
  · intro h g hp
    refine ⟨0,0,rfl,rfl,?_⟩
    simpa using SmallestNoncompletable.mem_star_of_mem (tests.prescribed h g hp)
  · intro i j k l
    have hc := central_of_windows (L.row i) (R.row j) hM (by decide : false ≠ true)
      ho hb bound (L.padding i) (R.padding j) (tests.cross i j)
    have e := rectangle_sum _ _ hM.1 (hL i) (hR j) hc k l
    simp only [Data.term, hu, hv]
    exact e

namespace Data

variable {D : Data A B} {pins : H → G → Prop}

theorem unique (h : D.Solves pins) (i : I) (j : J) (k l : ℤ)
    {t u : D.U.Index i × D.V.Index j} (ht : D.term i j k l t)
    (hu : D.term i j k l u) : t = u := by
  classical
  by_contra hn
  have he := h.2 i j k l
  let f := fun v => indicator (D.term i j k l v)
  have hk : f u ≤ ∑ v ∈ Finset.univ.erase t, f v :=
    Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨Ne.symm hn, Finset.mem_univ _⟩)
  have hs : f t + ∑ v ∈ Finset.univ.erase t, f v = 1 :=
    (Finset.add_sum_erase _ f (Finset.mem_univ t)).trans he
  have ft : f t = 1 := by simp [f, indicator, ht]
  have fu : f u = 1 := by simp [f, indicator, hu]
  omega

/-- A nonzero entry can be observed at some translate, because both masks
are inhabited for the actual variants in this rectangle. -/
theorem observe {i : I} {j : J} {h : H} {g : G} (hi : h ∈ A.row i) (hj : g ∈ B.row j)
    {s t : ℤ} (hf : D.F h g s t) :
    ∃ k l, ∃ u : D.U.Index i × D.V.Index j,
      D.term i j k l u ∧ u.1.1.val = h ∧ u.2.1.val = g := by
  obtain ⟨c,hc,mc⟩ := D.U.used i h hi
  obtain ⟨d,hd,md⟩ := D.V.used j g hj
  refine ⟨s+c,t+d,⟨⟨⟨h,hi⟩,⟨c,hc⟩⟩,⟨⟨g,hj⟩,⟨d,hd⟩⟩⟩,⟨mc,md,?_⟩,rfl,rfl⟩
  simpa using hf

/-- One pinned rigid pair forces every other matrix in the same
intersection to vanish at every entry, not only at the origin. -/
theorem forced_zero (hd : D.Solves pins)
    {i : I} {j : J} {a h : H} {b g : G} (ha : a ∈ A.row i) (hb : b ∈ B.row j)
    (ra : A.rigid a) (rb : B.rigid b) (pin : pins a b)
    (hi : h ∈ A.row i) (hj : g ∈ B.row j) (ne : (h,g) ≠ (a,b))
    (s t : ℤ) : ¬ D.F h g s t := by
  intro hf
  obtain ⟨k,l,u,hu,eh,eg⟩ := observe hi hj hf
  obtain ⟨c,hc,mc⟩ := D.U.used i a ha
  obtain ⟨d,hl,md⟩ := D.V.used j b hb
  let r : D.U.Index i × D.V.Index j := ⟨⟨⟨a,ha⟩,⟨c,hc⟩⟩,⟨⟨b,hb⟩,⟨d,hl⟩⟩⟩
  have hr : D.term i j k l r := by
    refine ⟨mc,md,?_⟩
    change D.F a b (k - c) (l - d)
    rw [D.periodic, D.U.fixed a ra, D.V.fixed b rb]
    simpa using hd.1 a b pin
  have eu := unique hd i j k l hu hr
  apply ne
  rw [← eh, ← eg, eu]

end Data
end CodeCompletion.Grid
