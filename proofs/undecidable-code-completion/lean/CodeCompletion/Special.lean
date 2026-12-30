module

public import CodeCompletion.Channels

/-! # Singleton masks and physical coordinates

For the forward construction one can work entirely with ordinary Boolean
tables. This section performs the change of coordinates, including when
either signal is rigid and when 2 reduces to zero.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion

open Reading Grid Finset

def SpecialAxis {I H : Type} {A : Grid.Axis I H} (U : Grid.Values A) (n : ℕ) : Prop :=
  (∀ h, ¬ A.rigid h → U.n h = n) ∧
  ∀ i h, h ∈ A.row i → ∀ c, c < U.n h →
    (U.mask h (A.variant i h) c ↔ c = (if A.variant i h then 2 else 1) % U.n h)

namespace Grid

variable {I J H G : Type} {A : Axis I H} {B : Axis J G} {n : ℕ} [NeZero n]

def Axis.period (A : Axis I H) (n : ℕ) (h : H) : ℕ := by
  classical
  exact if A.rigid h then 1 else n

theorem Axis.period_pos (A : Axis I H) (h : H) : 0 < A.period n h := by
  unfold period
  split
  · exact Nat.one_pos
  · exact NeZero.pos _

def offset (s : Bool) : ℕ := if s then 2 else 1

def Axis.values (A : Axis I H) (n : ℕ) [NeZero n] : Values A where
  n := A.period n
  pos := A.period_pos
  fixed h e := by simp [period,e]
  mask h s c := c = offset s % A.period n h
  used i h _ := ⟨_,Nat.mod_lt (offset (A.variant i h)) (A.period_pos h),rfl⟩

theorem Axis.special (A : Axis I H) : SpecialAxis (A.values n) n := by
  refine ⟨fun h hn => ?_, fun _ _ _ _ _ => Iff.rfl⟩
  simp [values,period,hn]

/-- F in physical coordinates. A rigid signal imposes period one, so
the coordinate on that axis does not matter. -/
structure Physical (A : Axis I H) (B : Axis J G) (n : ℕ) where
  bit : H → G → ℤ → ℤ → Prop
  congr : ∀ h g x y x' y', x % (A.period n h : ℤ) = x' % (A.period n h : ℤ) →
    y % (B.period n g : ℤ) = y' % (B.period n g : ℤ) → (bit h g x y ↔ bit h g x' y')

namespace Physical

variable (P : Physical A B n)

def data : Data A B where
  U := A.values n
  V := B.values n
  F h g x y := P.bit h g (1+x) (1+y)
  periodic h g s t := by
    apply P.congr
    · exact (Int.ModEq.add_left 1 (show s ≡ s % (A.period n h : ℤ) [ZMOD A.period n h]
        from (Int.emod_emod _ _).symm))
    · exact (Int.ModEq.add_left 1 (show t ≡ t % (B.period n g : ℤ) [ZMOD B.period n g]
        from (Int.emod_emod _ _).symm))

private theorem coord (p : ℕ) (k : ℤ) (s : Bool) :
    (1 + (k - (↑(offset s % p) : ℤ))) % p =
      (k - (if s then (1 : ℤ) else 0)) % p := by
  rw [Int.natCast_mod]
  have e : (offset s : ℤ) % p ≡ (offset s : ℤ) [ZMOD p] := Int.emod_emod _ _
  have f : 1 + (k - (offset s : ℤ)) = k - (if s then (1 : ℤ) else 0) := by
    cases s <;> simp [offset]
    omega
  rw [← f]
  exact Int.ModEq.add_left _ ((Int.ModEq.refl k).sub e)

theorem weight (h : H) (g : G) (s t : Bool) (k l : ℤ) :
    P.data.weight h g s t k l =
      indicator (P.bit h g (k - (if s then 1 else 0)) (l - (if t then 1 else 0))) := by
  let c : Fin (A.period n h) := ⟨_, Nat.mod_lt (offset s) (A.period_pos h)⟩
  let d : Fin (B.period n g) := ⟨_, Nat.mod_lt (offset t) (B.period_pos g)⟩
  change (∑ a : Fin (A.period n h), ∑ b : Fin (B.period n g),
    indicator (a.val = c.val ∧ b.val = d.val ∧ P.bit h g (1 + (k-a.val)) (1 + (l-b.val)))) = _
  rw [sum_eq_single_of_mem c (mem_univ c)]
  · rw [sum_eq_single_of_mem d (mem_univ d)]
    · have e := P.congr h g _ _ _ _ (coord (A.period n h) k s) (coord (B.period n g) l t)
      simp only [c,d,eq_self,true_and,e]
    · intro b _ hn
      have ne : b.val ≠ d.val := fun e => hn (Fin.ext e)
      change indicator (_ ∧ b.val = d.val ∧ _) = 0
      simp [indicator,ne]
  · intro a _ hn
    have ne : a.val ≠ c.val := fun e => hn (Fin.ext e)
    apply sum_eq_zero
    intro b _
    change indicator (a.val = c.val ∧ _) = 0
    simp [indicator,ne]

def Exact (pins : H → G → Prop) : Prop :=
  (∀ h g, pins h g → P.bit h g 1 1) ∧
  ∀ i j (k l : ℤ), (∑ h : ↥(A.row i), ∑ g : ↥(B.row j),
    indicator (P.bit h g (k - if A.variant i h then 1 else 0)
      (l - if B.variant j g then 1 else 0))) = 1

theorem solves {pins : H → G → Prop} (e : P.Exact pins) : P.data.Solves pins := by
  refine ⟨?_, fun i j k l => ?_⟩
  · intro h g p
    simpa [data] using e.1 h g p
  · unfold Values.Index
    simp only [Fintype.sum_prod_type, Fintype.sum_sigma]
    rw [← e.2 i j k l]
    apply sum_congr rfl
    intro h _
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    exact P.weight h.val g.val (A.variant i h.val) (B.variant j g.val) k l

end Physical
end Grid
end CodeCompletion
