module

public import CodeCompletion.Lift

/-! # Extracting a connector coefficient from the two cycle expansions

All equalities below are in natural numbers. The proof needs the cycle
factorizations only on subpaths at the left of the connector and subpaths
at its right. The bridge calculation itself uses the two opposite cuts.
In particular no unproved identity in a path algebra is needed.
-/

@[expose] public section

namespace CodeCompletion.Lift.Connector

open ThreeWordCodes ThreeWordCodes.WordSeries
open scoped ThreeWordCodes.WordSeries

variable {E F : Type*}

theorem split (p q : Series E) (x : Word E) (z : E) (y : Word E) :
    (p ⋆ q) (x ++ z :: y) =
      (p ⋆ (fun u => q (u ++ z :: y))) x + ((fun v => p (x ++ z :: v)) ⋆ q) y := by
  induction x generalizing p with
  | nil => simp [conv_cons]; rfl
  | cons a x ih =>
    rw [List.cons_append,conv_cons,ih,conv_cons,Nat.add_assoc]
    rfl

theorem marked (p q : Series E) (x : Word E) (z : E) (y : Word E) :
    ((p ⋆ letters) ⋆ q) (x ++ z :: y) =
      ((p ⋆ letters) ⋆ (fun u => q (u ++ z :: y))) x +
      (p x * q y + (((fun v => p (x ++ z :: v)) ⋆ letters) ⋆ q) y) := by
  rw [split]
  have h : (fun v => (p ⋆ letters) (x ++ z :: v)) =
      (fun v => p x * epsilon v) + ((fun v => p (x ++ z :: v)) ⋆ letters) := by
    funext v
    rw [split,Pi.add_apply]
    have e : (fun u => letters (u ++ z :: v)) =
        (fun u => epsilon u * epsilon v) := by
      funext u
      cases u with
      | nil => simp [letters,epsilon]
      | cons a u => cases u <;> simp [letters,epsilon]
    rw [e]
    cases v with
    | nil => simp only [show epsilon ([] : Word E) = 1 from rfl,Nat.mul_one,conv_epsilon]
    | cons a v =>
      have zero (p : Series E) (u : Word E) : (p ⋆ 0) u = 0 := by
        induction u generalizing p <;> simp [conv_cons, *]
      simp only [epsilon,Nat.mul_zero,show (fun _ : Word E => 0) = (0 : Series E) from rfl,zero]
  rw [h,add_conv,Pi.add_apply]
  have unit : ((fun v => p x * epsilon v) ⋆ q) y = p x * q y := by
    cases y with
    | nil => simp [epsilon]
    | cons a y =>
      rw [conv_cons,show shift a (fun v => p x * epsilon v) = 0 by funext; simp [shift,epsilon]]
      simp [epsilon]
  rw [unit]

/-- Every split sees a prefix in the first factor and a suffix in the second. -/
theorem restrict {p q p' q' : Series E} {w : Word E}
    (l : ∀ u, u <+: w → p u = p' u) (r : ∀ v, v <:+ w → q v = q' v) :
    (p ⋆ q) w = (p' ⋆ q') w := by
  induction w generalizing p p' with
  | nil => rw [conv_nil,conv_nil,l _ (List.prefix_refl _),r _ (List.suffix_refl _)]
  | cons a w ih =>
    rw [conv_cons,conv_cons,l [] (List.nil_prefix),r _ (List.suffix_refl _)]
    congr 1
    apply ih
    · rintro u ⟨v,rfl⟩
      exact l (a :: u) ⟨v,rfl⟩
    · exact fun v ev => r v (ev.trans (List.suffix_cons _ _))

theorem cancel {W p q : Series E} {w : Word E} (unit : W [] = 1)
    (e : ∀ v, v <:+ w → (W ⋆ p) v = (W ⋆ q) v) : p w = q w := by
  induction len : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    have eq := e w (List.suffix_refl _)
    cases w with
    | nil => simpa [unit] using eq
    | cons a w =>
      have sub (v) (hv : v <:+ w) : p v = q v := by
        have h := hv.length_le
        exact ih v.length (by simp at len; omega) (w := v)
          (fun _ hu => e _ (hu.trans (hv.trans (List.suffix_cons _ _)))) rfl
      have ee : (shift a W ⋆ p) w = (shift a W ⋆ q) w :=
        restrict (fun _ _ => rfl) sub
      simpa only [conv_cons,unit,Nat.one_mul,ee,Nat.add_right_cancel_iff] using eq

private theorem fixed (W p : Series E) (w : Word E)
    (factor : ∀ u, u <+: w → (W ⋆ p) u = 1) :
    (W ⋆ p) w = (epsilon + ((W ⋆ p) ⋆ letters) : Series E) w := by
  rw [factor _ (List.prefix_refl _),Pi.add_apply]
  cases w using List.reverseRecOn with
  | nil => simp [letters,epsilon]
  | append_singleton w a =>
    rw [snoc_conv,show (fun u => letters (u ++ [a])) = epsilon by
      funext u; cases u with
      | nil => rfl
      | cons b u => cases u <;> rfl]
    rw [conv_epsilon,factor w ⟨[a],rfl⟩]
    cases w <;> simp [epsilon,letters]

/-- Remove the expansion at the left of a connector. A constant right
side c is allowed so the same argument applies from the other end. -/
theorem eliminate {W p h f g : Series E} {x : Word E} {c : ℕ}
    (unit : W [] = 1) (factor : ∀ u, u <:+: x → (W ⋆ p) u = 1)
    (eq : ∀ v, v <:+ x → (W ⋆ h) v + f v = c + (W ⋆ g) v) :
    h x + (p ⋆ f) x = p x * c + g x + ((p ⋆ letters) ⋆ f) x := by
  change (h + (p ⋆ f)) x = ((fun z => p z * c) + g + ((p ⋆ letters) ⋆ f)) x
  apply cancel unit
  intro v hv
  obtain ⟨l,rfl⟩ := hv
  have fac : ∀ u, u <+: v → (W ⋆ p) u = 1 := by
    intro u hu
    obtain ⟨r,rfl⟩ := hu
    exact factor u ⟨l,r,by simp⟩
  have fix : ((W ⋆ p) ⋆ f) v = ((epsilon + ((W ⋆ p) ⋆ letters)) ⋆ f) v :=
    restrict (fun u hu => fixed W p u (fun _ h => fac _ (h.trans hu))) (fun _ _ => rfl)
  have scale (W : Series E) (w : Word E) :
      (W ⋆ (fun z => p z * c)) w = (W ⋆ p) w * c := by
    induction w generalizing W <;> simp [conv_cons, *,Nat.add_mul,Nat.mul_assoc]
  have h₁ := eq v ⟨l,rfl⟩
  have h₂ := scale W v
  rw [fac _ (List.prefix_refl _),Nat.one_mul] at h₂
  simp only [conv_add,add_conv,epsilon_conv,conv_assoc,Pi.add_apply] at fix ⊢
  omega

theorem eliminate_right {W q h f g : Series E} {y : Word E} {c : ℕ}
    (unit : W [] = 1) (factor : ∀ u, u <:+: y → (q ⋆ W) u = 1)
    (eq : ∀ v, v <+: y → (h ⋆ W) v + f v = c + (g ⋆ W) v) :
    h y + (f ⋆ q) y = c * q y + g y + ((f ⋆ letters) ⋆ q) y := by
  have fac : ∀ u, u <:+: y.reverse → (backwards W ⋆ backwards q) u = 1 := by
    intro u hu
    rw [← backwards_conv]
    exact factor _ (by simpa using hu.reverse)
  have ex : ∀ v, v <:+ y.reverse →
      (backwards W ⋆ backwards h) v + backwards f v =
        c + (backwards W ⋆ backwards g) v := by
    intro v hv
    rw [← backwards_conv,← backwards_conv]
    exact eq _ (by simpa using hv.reverse)
  have e := eliminate (show backwards W [] = 1 from unit) fac ex
  rw [← backwards_conv,conv_assoc,← backwards_letters,
    ← backwards_conv,← backwards_conv] at e
  simpa only [backwards,List.reverse_reverse,Nat.mul_comm] using e

/-- Left and right convolution on a two-variable coefficient commute. -/
theorem interchange (p : Series E) (t : Word E → Series F) (q : Series F)
    (x : Word E) (y : Word F) :
    (p ⋆ (fun u => (t u ⋆ q) y)) x = ((fun v => (p ⋆ (fun u => t u v)) x) ⋆ q) y := by
  have scale (c : ℕ) (g : Series F) (w : Word F) :
      ((fun v => c * g v) ⋆ q) w = c * (g ⋆ q) w := by
    induction w generalizing g with
    | nil => simp [Nat.mul_assoc]
    | cons a w ih =>
      rw [conv_cons,conv_cons]
      change c * g [] * q (a :: w) + ((fun v => c * shift a g v) ⋆ q) w = _
      rw [ih,Nat.mul_add,Nat.mul_assoc]
  induction x generalizing p with
  | nil => simp [scale]
  | cons a x ih =>
    rw [conv_cons,ih]
    have e : (fun v => (p ⋆ (fun u => t u v)) (a :: x)) =
        (fun v => p [] * t (a :: x) v) + (fun v => (shift a p ⋆ (fun u => t u v)) x) := rfl
    rw [e,add_conv,Pi.add_apply,scale]

/-- Pointwise bridge inversion for the word between two cycles. The
variables u and v may live on different alphabets, in particular on
two independent sets of numbered cycle edges. -/
theorem extract {W p : Series E} {V q : Series F}
    (T P Q : Word E → Series F) (x : Word E) (y : Word F)
    (wl : W [] = 1) (wr : V [] = 1)
    (fl : ∀ u, u <:+: x → (W ⋆ p) u = 1)
    (fr : ∀ v, v <:+: y → (q ⋆ V) v = 1)
    (bridge : ∀ u, u <:+ x → ∀ v, v <+: y →
      (W ⋆ (fun i => (T i ⋆ V) v)) u + (Q u ⋆ V) v +
        (W ⋆ fun i => P i v) u = 1) :
    T x y + ((p ⋆ (fun i => Q i y)) x + (P x ⋆ q) y) =
      ((p ⋆ letters) ⋆ (fun i => Q i y)) x +
        (p x * q y + ((P x ⋆ letters) ⋆ q) y) := by
  let H : Series F := T x + fun v => (p ⋆ (fun i => Q i v)) x
  let G : Series F := fun v => ((p ⋆ letters) ⋆ (fun i => Q i v)) x
  have e : ∀ v, v <+: y → (H ⋆ V) v + P x v = p x + (G ⋆ V) v := by
    intro v hv
    let h : Series E := (fun i => (T i ⋆ V) v) + fun i => P i v
    let f : Series E := fun i => (Q i ⋆ V) v
    have z (u : Word E) : (W ⋆ 0) u = 0 := by
      exact Nat.eq_zero_of_not_pos fun pos => by
        obtain ⟨_,_,_,_,bad⟩ := conv_pos.mp pos
        exact (lt_irrefl 0) bad
    have a : ∀ u, u <:+ x → (W ⋆ h) u + f u = 1 + (W ⋆ 0) u := by
      intro u hu
      rw [z,Nat.add_zero]
      unfold h f
      rw [conv_add,Pi.add_apply,Nat.add_right_comm]
      exact bridge u hu v hv
    have k := eliminate wl fl a
    unfold h f at k
    unfold H G
    rw [add_conv,Pi.add_apply,← interchange,← interchange]
    simp only [Pi.add_apply,Pi.zero_apply,Nat.mul_one,Nat.add_zero] at k
    omega
  have r := eliminate_right wr fr e
  simp only [H,G,Pi.add_apply] at r
  omega

/-- The generator coefficient on a word carrying a distinguished edge.
P and Q are the complete series on the edge alphabet, with their values
on both sides of the distinguished occurrence left unrestricted. -/
theorem coefficient {W V p q : Series E} (T : Word E → Series E)
    (x : Word E) (z : E) (y : Word E)
    (wl : W [] = 1) (wr : V [] = 1)
    (fl : ∀ u, u <:+: x → (W ⋆ p) u = 1)
    (fr : ∀ v, v <:+: y → (q ⋆ V) v = 1)
    (bridge : ∀ u, u <:+ x → ∀ v, v <+: y →
      (W ⋆ (fun i => (T i ⋆ V) v)) u + ((fun j => q (u ++ z :: j)) ⋆ V) v +
        (W ⋆ fun i => p (i ++ z :: v)) u = 1) :
    T x y + (p ⋆ q) (x ++ z :: y) = ((p ⋆ letters) ⋆ q) (x ++ z :: y) := by
  rw [split,marked]
  exact extract T (fun i j => p (i ++ z :: j)) (fun i j => q (i ++ z :: j))
    x y wl wr fl fr bridge

end CodeCompletion.Lift.Connector
