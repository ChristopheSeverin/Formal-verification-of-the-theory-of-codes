module

public import CodeCompletion.Special

/-! # Forcing a finite family of exact-one equations

An auxiliary intersection contains the pair to exclude, two private
signals for the subsequent filling, and a pair of pinned rigid signals.
The argument below allows repeated equations, unused terms and empty sums.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Grid.Panels

open Finset Reading
open scoped Classical

variable {I J H G Z T : Type}

abbrev Signal (H Z : Type) := H ⊕ (Z × Bool)

def axis (A : Axis I H) (h : Z → H) : Axis (I ⊕ Z) (Signal H Z) where
  row
    | .inl i => (A.row i).map Function.Embedding.inl
    | .inr z => {.inl (h z), .inr (z,false), .inr (z,true)}
  variant i x :=
    match i, x with
    | .inl j, .inl a => A.variant j a
    | _, _ => false
  rigid
    | .inl x => A.rigid x
    | .inr (_,b) => b = true

def pins (p : H → G → Prop) : Signal H Z → Signal G Z → Prop
  | .inl a, .inl b => p a b
  | .inr (z,true), .inr (w,true) => z = w
  | _, _ => False

variable {A : Axis I H} {B : Axis J G} {h : Z → H} {g : Z → G} {p : H → G → Prop}
variable {D : Data (axis A h) (axis B g)}

theorem excluded (sol : D.Solves (pins p)) (z : Z) (s t : ℤ) :
    ¬ D.F (.inl (h z)) (.inl (g z)) s t :=
  Data.forced_zero sol (i := .inr z) (j := .inr z) (a := .inr (z,true))
    (b := .inr (z,true)) (by simp [axis]) (by simp [axis]) rfl rfl rfl
    (by simp [axis]) (by simp [axis]) (by simp) s t

theorem principal (sol : D.Solves (pins p)) (i : I) (j : J) (k l : ℤ) :
    (∑ e ∈ A.row i ×ˢ B.row j, D.weight (.inl e.1) (.inl e.2)
      (A.variant i e.1) (B.variant j e.2) k l) = 1 := by
  let f := fun a b => D.weight a b ((axis A h).variant (.inl i) a)
    ((axis B g).variant (.inl j) b) k l
  have he : (∑ a ∈ (axis A h).row (.inl i), ∑ b ∈ (axis B g).row (.inl j), f a b) = 1 := by
    rw [← sum_attach]
    apply Eq.trans _ (Data.weight_sum sol (.inl i) (.inl j) k l)
    apply sum_congr rfl
    intro a _
    rw [← sum_attach]
    rfl
  rw [sum_product]
  simpa only [axis, sum_map, Function.Embedding.inl_apply, f] using he

/-- Each cell of a diagonal intersection belongs to its prescribed
term list or has an auxiliary intersection excluding it globally. -/
structure Layout (A : Axis I H) (B : Axis I G) (h : Z → H) (g : Z → G)
    (terms : I → Finset T) where
  x : T → H
  y : T → G
  s : T → Bool
  t : T → Bool
  occurs : ∀ i a, a ∈ terms i → x a ∈ A.row i ∧ y a ∈ B.row i ∧
    A.variant i (x a) = s a ∧ B.variant i (y a) = t a
  separate : ∀ i, Set.InjOn (fun a => (x a,y a)) ↑(terms i)
  cover : ∀ i a b, a ∈ A.row i → b ∈ B.row i →
    (∃ u ∈ terms i, x u = a ∧ y u = b) ∨ ∃ z, h z = a ∧ g z = b

variable {B' : Axis I G} {terms : I → Finset T}
variable (L : Layout A B' h g terms) {E : Data (axis A h) (axis B' g)}

def Layout.read (L : Layout A B' h g terms) (E : Data (axis A h) (axis B' g))
    (k l : ℤ) (u : T) : ℕ :=
  E.weight (.inl (L.x u)) (.inl (L.y u)) (L.s u) (L.t u) k l

theorem Layout.exact_one (sol : E.Solves (pins p)) (i : I) (k l : ℤ) :
    (∑ u ∈ terms i, L.read E k l u) = 1 := by
  let pair := fun a => (L.x a,L.y a)
  let f : H × G → ℕ := fun e => E.weight (.inl e.1) (.inl e.2)
    (A.variant i e.1) (B'.variant i e.2) k l
  have sub : (terms i).image pair ⊆ A.row i ×ˢ B'.row i := by
    intro e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    exact mem_product.mpr ⟨(L.occurs i u hu).1,(L.occurs i u hu).2.1⟩
  calc
    _ = ∑ u ∈ terms i, f (pair u) := by
      apply sum_congr rfl
      intro u hu
      obtain ⟨_,_,a,b⟩ := L.occurs i u hu
      simp only [Layout.read, f, pair, a, b]
    _ = ∑ e ∈ (terms i).image pair, f e := (sum_image (L.separate i)).symm
    _ = ∑ e ∈ A.row i ×ˢ B'.row i, f e := by
      apply sum_subset sub
      rintro ⟨a,b⟩ he hn
      obtain ⟨ha,hb⟩ := mem_product.mp he
      rcases L.cover i a b ha hb with ⟨u,hu,rfl,rfl⟩ | ⟨z,rfl,rfl⟩
      · exact (hn (mem_image.mpr ⟨u,hu,rfl⟩)).elim
      · simp [f, Data.weight, indicator, excluded sol z]
    _ = 1 := principal sol i i k l

end CodeCompletion.Grid.Panels
