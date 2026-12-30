module

public import CodeCompletion.Clock

/-! # The common isometry for a family of masked arrows

For a triple A f, B f = A g, B g the second difference of squared
norms is exactly the squared norm of A* f - B* g. This real-variable
identity avoids Fourier theory. Its vanishing gives all the Gram equalities
at once. A finite induction with reflections extends the correspondence to
the entire space, while fixing the constant vector.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion.Clock

open Finset

variable {I : Type*} [Fintype I]

theorem dot_comm (u v : I → ℝ) : dot u v = dot v u := by
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem dot_self (f : I → ℝ) (hf : Binary f) : dot f f = ∑ i, f i := by
  apply sum_congr rfl
  intro i _
  rcases hf i with e|e <;> simp [e]

theorem dot_sub (a b c : I → ℝ) :
    dot a (fun i => b i - c i) = dot a b - dot a c := by
  simp only [dot, mul_sub, sum_sub_distrib]

theorem dot_sub_self (a b : I → ℝ) :
    dot (fun i => a i - b i) (fun i => a i - b i) =
      dot a a + dot b b - 2 * dot a b := by
  rw [dot_sub, dot_comm _ a, dot_comm _ b, dot_sub, dot_sub, dot_comm b a]
  ring

theorem eq_of_dot_sub_zero {a b : I → ℝ}
    (h : dot (fun i => a i - b i) (fun i => a i - b i) = 0) : a = b := by
  funext i
  have hh := (sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (a j - b j))).mp h i (mem_univ i)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hh)

section Reflection

private def reflection (v f : I → ℝ) (i : I) := f i - (2 * dot f v / dot v v) * v i

private theorem dot_scaled_sub (x y v : I → ℝ) (r : ℝ) :
    dot x (fun i => y i - r * v i) = dot x y - r * dot x v := by
  rw [dot_sub]
  congr 1
  unfold dot
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem reflection_ortho {v : I → ℝ} (hv : dot v v ≠ 0) (x y : I → ℝ) :
    dot (reflection v x) (reflection v y) = dot x y := by
  let a := 2 * dot x v / dot v v
  let b := 2 * dot y v / dot v v
  change dot (fun i => x i - a * v i) (fun i => y i - b * v i) = _
  rw [dot_scaled_sub, dot_comm _ y, dot_comm _ v, dot_scaled_sub, dot_scaled_sub,
    dot_comm y x, dot_comm v x]
  have eh : a * dot v v = 2 * dot x v := div_mul_cancel₀ _ hv
  have eh' : b * dot v v = 2 * dot y v := div_mul_cancel₀ _ hv
  have ab : a * dot y v = b * dot x v := by
    calc
      _ = a * (b * dot v v) / 2 := by rw [eh']; ring
      _ = b * (a * dot v v) / 2 := by ring
      _ = _ := by rw [eh]; ring
  rw [eh, ab]
  ring

private theorem reflection_step {x y : I → ℝ} (hn : dot x x = dot y y)
    (hv : dot (fun i => x i - y i) (fun i => x i - y i) ≠ 0) :
    reflection (fun i => x i - y i) x = y := by
  let v := fun i => x i - y i
  have ht : 2 * dot x v = dot v v := by
    unfold v
    rw [dot_sub_self, dot_sub, hn]
    ring
  have ho : 2 * dot x v / dot v v = 1 := (div_eq_one_iff_eq hv).mpr ht
  change reflection v x = y
  funext i
  rw [reflection, ho, one_mul]
  exact sub_sub_cancel _ _

private theorem reflection_fix {x y z : I → ℝ} (h : dot z x = dot z y) :
    reflection (fun i => x i - y i) z = z := by
  funext i
  simp [reflection, dot_sub, h]

/-- A mass- and Gram-preserving finite correspondence extends by successive
reflections. Each reflection fixes both the constant and all earlier targets. -/
theorem extend_gram {A : Type*} (F G : A → I → ℝ)
    (mass : ∀ a, ∑ i, F a i = ∑ i, G a i)
    (gram : ∀ a b, dot (F a) (F b) = dot (G a) (G b))
    (s : Finset A) : ∃ T : Shift I, ∀ a ∈ s, T.act (F a) = G a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨id, fun _ _ => rfl, rfl⟩, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨T, ht⟩ := ih
    let x := T.act (F a)
    let y := G a
    let v := fun i => x i - y i
    by_cases h : x = y
    · exact ⟨T, fun b hb => (mem_insert.mp hb).elim (fun e => e.symm ▸ h) (ht b)⟩
    have hv : dot v v ≠ 0 := fun h' => h (eq_of_dot_sub_zero h')
    have hn : dot x x = dot y y := (T.ortho _ _).trans (gram a a)
    have hm : dot (fun _ => 1) x = dot (fun _ => 1) y := by
      simpa only [dot, one_mul] using (T.mass (F a)).trans (mass a)
    refine ⟨⟨fun f => reflection v (T.act f), ?_, ?_⟩, ?_⟩
    · intro f g
      exact (reflection_ortho hv _ _).trans (T.ortho f g)
    · rw [T.unit]
      exact reflection_fix hm
    · intro b hb
      rcases mem_insert.mp hb with rfl|hs
      · exact reflection_step hn hv
      · change reflection v (T.act (F b)) = G b
        rw [ht b hs]
        apply reflection_fix
        have hgb := (T.ortho (F b) (F a)).trans (gram b a)
        rwa [ht b hs] at hgb

end Reflection


section Convolution

variable [AddCommGroup I]

/-- Unnormalised finite convolution by a mask A. -/
def conv (A u : I → ℝ) (i : I) := ∑ c, A c * u (i - c)

/-- Its transpose on real vectors. -/
def adj (A u : I → ℝ) (i : I) := ∑ c, A c * u (i + c)

private def translate (c : I) : I ≃ I where
  toFun i := i + c
  invFun i := i - c
  left_inv i := add_sub_cancel_right i c
  right_inv i := sub_add_cancel i c

theorem conv_mass (A f : I → ℝ) :
    ∑ i, conv A f i = (∑ i, A i) * (∑ i, f i) := by
  unfold conv
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro c _
  rw [← mul_sum]
  exact congrArg (A c * ·) ((translate c).symm.sum_comp f)

theorem adj_dot (A u v : I → ℝ) : dot (adj A u) v = dot u (conv A v) := by
  simp only [dot, conv, adj, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (f := fun i c => u i * (A c * v (i - c)))]
  apply sum_congr rfl
  intro c _
  refine Fintype.sum_equiv (translate c) _ _ ?_
  intro i
  simp only [translate, Equiv.coe_fn_mk, add_sub_cancel_right]
  ring

theorem adj_conv (A B f : I → ℝ) : adj A (conv B f) = conv B (adj A f) := by
  funext i
  simp only [conv, adj, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  rw [show i + a - b = i - b + a by rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm]]
  ring

theorem conv_dot (A B u v : I → ℝ) :
    dot (conv A u) (conv B v) = dot (adj B u) (adj A v) := by
  rw [← adj_dot B, adj_conv B A, dot_comm, ← adj_dot A, dot_comm]

/-- Equal mask totals forced by the constant arrow. -/
theorem mass_of_constant {A B f : I → ℝ} [Nonempty I]
    (ha : conv A f = fun _ => 1) (hb : conv B f = fun _ => 1) :
    ∑ i, A i = ∑ i, B i := by
  have e : (∑ i, A i) * (∑ i, f i) = (∑ i, B i) * (∑ i, f i) := by
    rw [← conv_mass, ← conv_mass, ha, hb]
  have pos : 0 < (∑ i, A i) * (∑ i, f i) := by
    rw [← conv_mass, ha]
    exact (show Binary (fun _ : I => 1) from fun _ => Or.inr rfl).mass_pos
      ⟨Classical.arbitrary I, rfl⟩
  apply mul_right_cancel₀ _ e
  intro h
  rw [h, mul_zero] at pos
  exact lt_irrefl _ pos

/-- Two consecutive arrows, with the middle vector shared. -/
structure Triple (A B : I → ℝ) where
  f : I → ℝ
  g : I → ℝ
  first : Binary (conv A f)
  middle : Binary (conv B f)
  last : Binary (conv B g)
  link : conv B f = conv A g

namespace Triple

variable {A B : I → ℝ} (t : Triple A B)

theorem mass (hab : ∑ i, A i = ∑ i, B i) :
    ∑ i, conv A t.f i = ∑ i, conv B t.f i := by
  rw [conv_mass, conv_mass, hab]

/-- The nonnegative second difference is a squared norm. Binary entries and
equal mask totals force it to be zero. -/
theorem reverse_link (hab : ∑ i, A i = ∑ i, B i) :
    adj A t.f = adj B t.g := by
  have equal₂ : ∑ i, conv B t.g i = ∑ i, conv B t.f i := by
    rw [t.link, conv_mass, conv_mass, hab]
  have cross : dot (adj A t.f) (adj B t.g) = dot (conv B t.f) (conv B t.f) := by
    rw [← conv_dot B A, ← t.link]
  apply eq_of_dot_sub_zero
  rw [dot_sub_self, ← conv_dot A A, ← conv_dot B B, cross, dot_self _ t.first,
      dot_self _ t.last, dot_self _ t.middle, t.mass hab, equal₂]
  ring

theorem gram (s : Triple A B) (hab : ∑ i, A i = ∑ i, B i) :
    dot (conv A t.f) (conv A s.f) = dot (conv B t.f) (conv B s.f) := by
  rw [conv_dot A A, s.reverse_link hab, ← conv_dot B A, ← s.link]

end Triple

/-- Simultaneous isometry for all horizontal lines of all arrows, or all
vertical lines of all arrows. No invertibility hypothesis on either mask. -/
theorem common_isometry {D : Type*} [Fintype D] [Nonempty I] {A B : I → ℝ}
    (arrows : D → Triple A B)
    (constant : ∃ f, conv A f = (fun _ => 1) ∧ conv B f = (fun _ => 1)) :
    ∃ T : Shift I, ∀ d, T.act (conv A (arrows d).f) = conv B (arrows d).f := by
  obtain ⟨f, ha, hb⟩ := constant
  have hab := mass_of_constant ha hb
  obtain ⟨T, ht⟩ := extend_gram (fun d => conv A (arrows d).f)
    (fun d => conv B (arrows d).f) (fun d => (arrows d).mass hab)
    (fun d e => (arrows d).gram (arrows e) hab) univ
  exact ⟨T, fun d => ht d (mem_univ _)⟩

end Convolution
end CodeCompletion.Clock
