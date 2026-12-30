module

public import CodeCompletion.ClockLinksPanel
public import CodeCompletion.Special

/-! # Private positions for the principal intersections

An unfilled intersection has mass zero. Its missing bit is supplied at
the pair of first private positions of its row and column. The position
is never used in another principal intersection. The diagonal already
has mass one, so this operation leaves every forbidden pair empty.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective.Links
open Finset Grid Grid.Panels Reading
open scoped Classical

variable {e : Instructions} {n : ℕ} [NeZero n]

/-- Separate the named signals and the four private positions. -/
theorem sum_positions {I T H : Type} {ts : I → Finset T}
    (A : Exposure ts H) (i : I) (hi : Set.InjOn A.name ↑(ts i))
    (F : Principal I H → ℕ) :
    (∑ a ∈ A.principal.row i, F a) = (∑ t ∈ ts i, F (.inl (A.name t))) +
      ∑ c : Bool × Bool, F (.inr (i,c)) := by
  simp only [Exposure.principal]
  rw [sum_union]
  · have h₁ : Set.InjOn (fun t => (Sum.inl (A.name t) : Principal I H)) ↑(ts i) := by
      intro a ha b hb eq
      exact hi ha hb (Sum.inl.inj eq)
    have h₂ : Function.Injective (fun c : Bool × Bool => (Sum.inr (i,c) : Principal I H)) :=
      fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2
    rw [sum_image h₁,sum_image h₂.injOn]
  · rw [disjoint_left]
    intro x hx hy
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    simp at hy

namespace Filling

abbrev Position (e : Instructions) := Principal (Equation e) Name

variable (Z : Filling e n)

def mass (i j : Equation e) (x y : ℤ) :=
  ∑ u ∈ terms e i, ∑ v ∈ terms e j, Z.cross x y u v

theorem mass_diag (hn : 2 ≤ n) (i : Equation e) (x y : ℤ) : Z.mass i i x y = 1 := by
  unfold mass
  rw [← Z.diagonal hn i x y]
  apply sum_congr rfl
  intro u hu
  rw [sum_eq_single_of_mem u hu (fun v hv hne => Z.no_other i u v hu hv hne x y)]
  rfl

theorem mass_periodic (i j : Equation e) (x y x' y' : ℤ)
    (hx : x % n = x' % n) (hy : y % n = y' % n) :
    Z.mass i j x y = Z.mass i j x' y' := by
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  unfold cross weight
  apply congrArg indicator
  apply propext
  apply Z.periodic
  · by_cases hr : rigid false (name false u)
    · simp [hr]
    · rw [ite_eq_right hr]
      exact (show x ≡ x' [ZMOD n] from hx).sub (Int.ModEq.refl _)
  · by_cases hr : rigid true (name true v)
    · simp [hr]
    · rw [ite_eq_right hr]
      exact (show y ≡ y' [ZMOD n] from hy).sub (Int.ModEq.refl _)

def prime : Bool × Bool := (false,false)

def extended : Position e → Position e → ℤ → ℤ → Prop
  | .inl a, .inl b, x, y => Z.bit a b x y
  | .inr (i,c), .inr (j,d), x, y => c = prime ∧ d = prime ∧ Z.mass i j x y = 0
  | _, _, _, _ => False

theorem extended_periodic (a b : Position e) (x y x' y' : ℤ)
    (hx : x % ((scheme e).left.principal.period n a : ℤ) =
      x' % ((scheme e).left.principal.period n a : ℤ))
    (hy : y % ((scheme e).right.principal.period n b : ℤ) =
      y' % ((scheme e).right.principal.period n b : ℤ)) :
    Z.extended a b x y ↔ Z.extended a b x' y' := by
  rcases a with a|⟨i,c⟩ <;> rcases b with b|⟨j,d⟩
  · apply Z.periodic
    · simpa [Axis.period, Exposure.principal, scheme, exposure, apply_ite Nat.cast] using hx
    · simpa [Axis.period, Exposure.principal, scheme, exposure, apply_ite Nat.cast] using hy
  · rfl
  · rfl
  · have hx' : x % n = x' % n := by simpa [Axis.period, Exposure.principal] using hx
    have hy' : y % n = y' % n := by simpa [Axis.period, Exposure.principal] using hy
    simp only [extended, Z.mass_periodic i j x y x' y' hx' hy']

def physical : Grid.Physical (scheme e).left.principal (scheme e).right.principal n :=
  ⟨Z.extended, Z.extended_periodic⟩

theorem empty_forbidden (hn : 2 ≤ n) (z : (scheme e).Test) (x y : ℤ) :
    ¬ Z.physical.bit ((scheme e).fst z) ((scheme e).snd z) x y := by
  rcases z with ⟨r,⟨a,b⟩,h⟩
  change ¬ Z.extended a b x y
  rcases a with a|⟨i,c⟩ <;> rcases b with b|⟨j,d⟩
  · exact Z.forbidden r a b h x y
  · simp [extended]
  · simp [extended]
  · obtain ⟨ha,hb,_⟩ := forbidden_spec (scheme e) r h
    have hi : r = i := by simpa [Exposure.principal] using ha
    have hj : r = j := by simpa [Exposure.principal] using hb
    subst i j
    simp [extended, Z.mass_diag hn]


def overCol (a : Position e) (j : Equation e) (x y : ℤ) :=
  ∑ b ∈ (scheme e).right.principal.row j,
    indicator (Z.extended a b x
      (y - if (scheme e).right.principal.variant j b then 1 else 0))

def overRow (i : Equation e) (b : Position e) (x y : ℤ) :=
  ∑ a ∈ (scheme e).left.principal.row i,
    indicator (Z.extended a b
      (x - if (scheme e).left.principal.variant i a then 1 else 0) y)

theorem overCol_named (a : Name) (j : Equation e) (x y : ℤ) :
    Z.overCol (.inl a) j x y =
      ∑ v ∈ terms e j, Z.weight a (name true v) false (mode true v) x y := by
  rw [overCol, sum_positions (scheme e).right j (distinct e j true)]
  have he (c : Bool × Bool) (z : ℤ) :
      indicator (Z.extended (.inl a) (.inr (j,c)) x z) = 0 := by simp [extended,indicator]
  simp only [he,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro v hv
  rw [(scheme e).right.variant hv]
  simp only [weight, Bool.false_eq_true, ite_false, sub_zero, extended]
  rfl

theorem overRow_named (i : Equation e) (b : Name) (x y : ℤ) :
    Z.overRow i (.inl b) x y =
      ∑ u ∈ terms e i, Z.weight (name false u) b (mode false u) false x y := by
  rw [overRow, sum_positions (scheme e).left i (distinct e i false)]
  have he (c : Bool × Bool) (z : ℤ) :
      indicator (Z.extended (.inr (i,c)) (.inl b) z y) = 0 := by simp [extended,indicator]
  simp only [he,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro u hu
  rw [(scheme e).left.variant hu]
  simp only [weight, Bool.false_eq_true, ite_false, sub_zero, extended]
  rfl

theorem overCol_private (i j : Equation e) (c : Bool × Bool) (x y : ℤ) :
    Z.overCol (.inr (i,c)) j x y =
      if c = prime then 1 - Z.mass i j x y else 0 := by
  rw [overCol, sum_positions (scheme e).right j (distinct e j true)]
  have hv (d : Bool × Bool) :
      (scheme e).right.principal.variant j (.inr (j,d)) = false := rfl
  have he (a : Name) (z : ℤ) :
      indicator (Z.extended (.inr (i,c)) (.inl a) x z) = 0 := by simp [extended,indicator]
  simp only [he,sum_const_zero,zero_add,hv,Bool.false_eq_true,ite_false,sub_zero]
  rw [sum_eq_single_of_mem prime (mem_univ _)]
  · unfold extended indicator
    split_ifs <;> simp_all
    omega
  · intro d _ hd
    simp [extended, indicator, hd]

theorem overRow_private (i j : Equation e) (d : Bool × Bool) (x y : ℤ) :
    Z.overRow i (.inr (j,d)) x y =
      if d = prime then 1 - Z.mass i j x y else 0 := by
  rw [overRow, sum_positions (scheme e).left i (distinct e i false)]
  have hv (c : Bool × Bool) :
      (scheme e).left.principal.variant i (.inr (i,c)) = false := rfl
  have he (a : Name) (z : ℤ) :
      indicator (Z.extended (.inl a) (.inr (j,d)) z y) = 0 := by simp [extended,indicator]
  simp only [he,sum_const_zero,zero_add,hv,Bool.false_eq_true,ite_false,sub_zero]
  rw [sum_eq_single_of_mem prime (mem_univ _)]
  · unfold extended indicator
    split_ifs <;> simp_all
    omega
  · intro c _ hc
    simp [extended, indicator, hc]

theorem overCol_le (a : Position e) (j : Equation e) (x y : ℤ) :
    Z.overCol a j x y ≤ 1 := by
  rcases a with a|⟨i,c⟩
  · rw [Z.overCol_named]
    exact Z.row_bound _ _ _ _ _
  · rw [Z.overCol_private]
    split <;> omega

theorem overRow_le (i : Equation e) (b : Position e) (x y : ℤ) :
    Z.overRow i b x y ≤ 1 := by
  rcases b with b|⟨j,d⟩
  · rw [Z.overRow_named]
    exact Z.col_bound _ _ _ _ _
  · rw [Z.overRow_private]
    split <;> omega


theorem principal_mass (hn : 2 ≤ n) (i j : Equation e) (x y : ℤ) :
    (∑ a ∈ (scheme e).left.principal.row i,
      Z.overCol a j (x - if (scheme e).left.principal.variant i a then 1 else 0) y) = 1 := by
  rw [sum_positions (scheme e).left i (distinct e i false)]
  have he :
      (∑ u ∈ terms e i,
        Z.overCol (.inl ((scheme e).left.name u)) j
          (x - if (scheme e).left.principal.variant i (.inl ((scheme e).left.name u))
               then 1 else 0) y) = Z.mass i j x y := by
    apply sum_congr rfl
    intro u hu
    rw [(scheme e).left.variant hu, Z.overCol_named]
    apply sum_congr rfl
    intro v _
    simp only [cross, weight, Bool.false_eq_true, ite_false, sub_zero]
    rfl
  have hv (c : Bool × Bool) :
      (scheme e).left.principal.variant i (.inr (i,c)) = false := rfl
  rw [he]
  simp only [hv,Bool.false_eq_true,ite_false,sub_zero,Z.overCol_private,sum_ite_eq',
    mem_univ,ite_true]
  exact Nat.add_sub_of_le (Z.intersection hn i j x y)

theorem physical_exact (hn : 2 ≤ n) :
    Z.physical.Exact (Scheme.origins required) := by
  constructor
  · rintro (a|a) (b|b) h
    · exact Z.origin hn h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
  · intro i j x y
    apply Eq.trans _ (Z.principal_mass hn i j x y)
    symm
    rw [← sum_attach]
    apply sum_congr rfl
    intro a _
    unfold overCol
    rw [← sum_attach]
    rfl

end Filling

/-- All principal intersections are exact. Every forbidden pair is zero,
and the slices used against auxiliary lines have mass at most one. -/
theorem private_filling (Z : Filling e n) (hn : 2 ≤ n) :
    ∃ P : Grid.Physical (scheme e).left.principal (scheme e).right.principal n,
      P.Exact (Grid.Panels.Scheme.origins required) ∧
      (∀ z : (scheme e).Test, ∀ k l, ¬ P.bit ((scheme e).fst z) ((scheme e).snd z) k l) ∧
      (∀ z j (k l : ℤ), (∑ b ∈ (scheme e).right.principal.row j,
        indicator (P.bit ((scheme e).fst z) b k
          (l - if (scheme e).right.principal.variant j b then 1 else 0))) ≤ 1) ∧
      (∀ i w (k l : ℤ), (∑ a ∈ (scheme e).left.principal.row i,
        indicator (P.bit a ((scheme e).snd w)
          (k - if (scheme e).left.principal.variant i a then 1 else 0) l)) ≤ 1) :=
  ⟨Z.physical, Z.physical_exact hn, Z.empty_forbidden hn,
    fun z j => Z.overCol_le ((scheme e).fst z) j,
    fun i w => Z.overRow_le i ((scheme e).snd w)⟩

end CodeCompletion.Clock.Post.Effective.Links
