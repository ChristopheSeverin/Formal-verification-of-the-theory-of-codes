module

public import CodeCompletion.ClockLinksFill
public import CodeCompletion.ClockLinksPrim
public import CodeCompletion.PanelsLinks

/-! # Initial filling of the named signal pairs

The first coordinate is rigid for the vertical marker. The second is
rigid for the horizontal marker. The other nonzero entries are precisely
the matching ordinary names and the two disjoint blocks of link pairs.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective.Links
open Finset Grid Reading
open scoped Classical

variable {e : Instructions} {n : ℕ} [NeZero n]

namespace Filling

def coord (n : ℕ) [NeZero n] (x : ℤ) : Fin n :=
  ⟨(x % n).toNat, by
    have h := NeZero.pos n
    have he := Int.emod_lt_of_pos x (show (0 : ℤ) < n by omega)
    omega⟩

theorem coord_val (x : ℤ) : ((coord n x).val : ℤ) = x % n := by
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by have := NeZero.pos n; omega)

theorem coord_congr {x y : ℤ} (h : x % n = y % n) : coord n x = coord n y := by
  apply Fin.ext
  exact congrArg Int.toNat h

theorem coord_one (h : 2 ≤ n) : coord n 1 = 1 := by
  apply Fin.ext
  change ((1 : ℤ) % n).toNat = 1 % n
  rw [Int.emod_eq_of_lt (by decide) (by omega), Nat.mod_eq_of_lt h]
  rfl

theorem coord_sub (h : 2 ≤ n) (x : ℤ) : coord n (x-1) = coord n x - 1 := by
  have hh := Grid.sub_residue (n := n) (m := n) (dvd_refl n) (coord n x) ⟨1,h⟩
  change ((↑(coord n x - 1).val : ℤ) % n) = ((coord n x).val - (1 : ℤ)) % n at hh
  have lt := (coord n x-1).isLt
  rw [Int.emod_eq_of_lt (by omega) (by omega), coord_val] at hh
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [coord_val,hh]
  exact (Int.ModEq.sub (Int.emod_emod _ _) (Int.ModEq.refl 1)).symm

variable (Z : Filling e n)

/-- Physical-coordinate table before introducing private signals. -/
def bit : Name → Name → ℤ → ℤ → Prop
  | .inl (.inl false), .inl (.inl false), x, _ => Z.u (coord n x) = true
  | .inl (.inl true), .inl (.inl true), _, y => Z.v (coord n y) = true
  | .inl (.inr none), .inl (.inr (some p)), x, y =>
    Z.a false p (coord n x) (coord n y) = true
  | .inl (.inr (some p)), .inl (.inr none), x, y =>
    Z.a true p (coord n x) (coord n y) = true
  | .inr a, .inr b, x, y => a = b ∧ Z.r (coord n x) (coord n y) a = true
  | _, _, _, _ => False

theorem periodic (a b : Name) (x y x' y' : ℤ)
    (hx : x % (if rigid false a then (1 : ℤ) else n) =
      x' % (if rigid false a then (1 : ℤ) else n))
    (hy : y % (if rigid true b then (1 : ℤ) else n) =
      y' % (if rigid true b then (1 : ℤ) else n)) :
    Z.bit a b x y ↔ Z.bit a b x' y' := by
  have fx (h : ¬ rigid false a) : coord n x = coord n x' :=
    coord_congr (by simpa [h] using hx)
  have fy (h : ¬ rigid true b) : coord n y = coord n y' :=
    coord_congr (by simpa [h] using hy)
  rcases a with (((_|_)|(_|p))|c) <;> rcases b with (((_|_)|(_|q))|d) <;>
    simp [rigid] at fx fy <;> simp [bit,fx,fy]

theorem origin (hn : 2 ≤ n) {a b : Name} (pin : required a b) : Z.bit a b 1 1 := by
  obtain ⟨d,rfl,rfl⟩ := pin
  cases d <;> simp [bit,coord_one hn,Z.hu,Z.hv]

def weight (a b : Name) (s t : Bool) (x y : ℤ) : ℕ :=
  indicator (Z.bit a b (x - if s then 1 else 0) (y - if t then 1 else 0))

theorem indicator_bool (b : Bool) : indicator (b = true) = b.toNat := by
  cases b <;> simp [indicator]

theorem read (hn : 2 ≤ n) (t : Term) (x y : ℤ) :
    Z.weight (name false t) (name true t) (mode false t) (mode true t) x y =
      values (shiftSample Z.u Z.v Z.a (coord n x) (coord n y)) (Z.r (coord n x) (coord n y)) t := by
  rcases t with ((d|⟨d,p,s⟩)|b)
  · cases d <;> simp [weight,name,mode,bit,values,shiftSample,indicator_bool]
  · cases d <;> cases s <;>
      simp [weight,name,mode,bit,values,shiftSample,indicator_bool,coord_sub hn]
  · simp [weight,name,mode,bit,values,indicator_bool]

theorem diagonal (hn : 2 ≤ n) (i : Equation e) (x y : ℤ) :
    (∑ t ∈ terms e i,
      Z.weight (name false t) (name true t) (mode false t) (mode true t) x y) = 1 := by
  simp only [Z.read hn]
  exact Z.tests (coord n x) (coord n y) i.val i.property


theorem weight_le (a b : Name) (s t : Bool) (x y : ℤ) :
    Z.weight a b s t x y ≤ 1 := by
  unfold weight indicator
  split_ifs <;> decide

def cross (x y : ℤ) (u v : Term) :=
  Z.weight (name false u) (name true v) (mode false u) (mode true v) x y

theorem row_zero (x y : ℤ) (a : Ordinary) (v : Term) (h : v ≠ .inr a) :
    Z.cross x y (.inr a) v = 0 := by
  rcases v with ((b|⟨d,p,s⟩)|c)
  · cases b <;> simp [cross,name,weight,indicator,bit]
  · cases d <;> simp [cross,name,weight,indicator,bit]
  · have ne : a ≠ c := fun eq => h (congrArg Sum.inr eq.symm)
    simp [cross,name,weight,indicator,bit,ne]

theorem col_zero (x y : ℤ) (b : Ordinary) (u : Term) (h : u ≠ .inr b) :
    Z.cross x y u (.inr b) = 0 := by
  rcases u with ((a|⟨d,p,s⟩)|c)
  · cases a <;> simp [cross,name,weight,indicator,bit]
  · cases d <;> simp [cross,name,weight,indicator,bit]
  · have ne : c ≠ b := fun eq => h (congrArg Sum.inr eq)
    simp [cross,name,weight,indicator,bit,ne]

theorem no_other (i : Equation e) (u v : Term) (hu : u ∈ terms e i)
    (hv : v ∈ terms e i) (hne : v ≠ u) (x y : ℤ) : Z.cross x y u v = 0 := by
  rcases u with a|a
  · rcases v with b|b
    · exfalso
      have ha := List.mem_toFinset.mp hu
      have hb := List.mem_toFinset.mp hv
      rcases shape e i.val i.property with h|⟨o,ho⟩
      · obtain ⟨_,eq⟩ := h _ ha
        contradiction
      · simp [ho,cover] at ha hb
        exact hne (congrArg Sum.inl (hb.trans ha.symm))
    · exact Z.col_zero x y b _ (Ne.symm hne)
  · exact Z.row_zero x y a _ hne

theorem row_shared (x y : ℤ) (j : Equation e) (a : Ordinary) :
    (∑ v ∈ terms e j, Z.cross x y (.inr a) v) ≤ Z.cross x y (.inr a) (.inr a) := by
  by_cases h : Sum.inr a ∈ terms e j
  · rw [sum_eq_single_of_mem _ h (fun v _ hv => Z.row_zero x y a v hv)]
  · rw [sum_eq_zero (fun v hv => Z.row_zero x y a v (ne_of_mem_of_not_mem hv h))]
    exact Nat.zero_le _

theorem col_shared (x y : ℤ) (i : Equation e) (b : Ordinary) :
    (∑ u ∈ terms e i, Z.cross x y u (.inr b)) ≤ Z.cross x y (.inr b) (.inr b) := by
  by_cases h : Sum.inr b ∈ terms e i
  · rw [sum_eq_single_of_mem _ h (fun u _ hu => Z.col_zero x y b u hu)]
  · rw [sum_eq_zero (fun u hu => Z.col_zero x y b u (ne_of_mem_of_not_mem hu h))]
    exact Nat.zero_le _

/-- The nonzero entries of a principal intersection from two equations
without an observation pair are bounded by their shared ordinary terms.
Two different cover equations have distinct complements. -/
theorem intersection (hn : 2 ≤ n) (i j : Equation e) (x y : ℤ) :
    (∑ u ∈ terms e i, ∑ v ∈ terms e j, Z.cross x y u v) ≤ 1 := by
  have diag (r : Equation e) : ∑ u ∈ terms e r, Z.cross x y u u = 1 :=
    Z.diagonal hn r x y
  rcases shape e i.val i.property with hi|⟨a,ha⟩
  · rw [← diag i]
    apply sum_le_sum
    intro u hu
    obtain ⟨b,rfl⟩ := hi _ (List.mem_toFinset.mp hu)
    exact Z.row_shared x y j b
  rcases shape e j.val j.property with hj|⟨b,hb⟩
  · rw [sum_comm,← diag j]
    apply sum_le_sum
    intro v hv
    obtain ⟨a,rfl⟩ := hj _ (List.mem_toFinset.mp hv)
    exact Z.col_shared x y i a
  by_cases h : a = b
  · have eq : i = j := Subtype.ext (by rw [ha,hb,h])
    subst j
    rw [← diag i]
    apply sum_le_sum
    intro u hu
    rw [sum_eq_single_of_mem _ hu (fun v hv hne => Z.no_other i u v hu hv hne x y)]
  · have zero := Z.row_zero x y (complement a) (.inr (complement b))
      (by simp [complement, Ne.symm h])
    have zero₁ := Z.row_zero x y (complement a) (.inl b) (by simp)
    have zero₂ := Z.col_zero x y (complement b) (.inl a) (by simp)
    simpa [terms,ha,hb,cover,zero,zero₁,zero₂] using
      (show Z.cross x y (.inl a) (.inl b) ≤ 1 from Z.weight_le _ _ _ _ _ _)


theorem row_bound (a : Name) (s : Bool) (j : Equation e) (x y : ℤ) :
    (∑ v ∈ terms e j, Z.weight a (name true v) s (mode true v) x y) ≤ 1 := by
  rcases a with z|b
  · have zero (b : Ordinary) :
        Z.weight (.inl z) (name true (.inr b)) s (mode true (.inr b)) x y = 0 := by
      rcases z with ((_ | _) | (_ | p)) <;> simp [weight,indicator,name,bit]
    rcases shape e j.val j.property with hj|⟨o,ho⟩
    · rw [sum_eq_zero]
      · exact Nat.zero_le _
      · intro v hv
        obtain ⟨b,rfl⟩ := hj _ (List.mem_toFinset.mp hv)
        exact zero b
    · simp [terms,ho,cover,zero]
      exact Z.weight_le _ _ _ _ _ _
  · suffices h : ∀ t : Term, t ≠ .inr b →
        Z.weight (.inr b) (name true t) s (mode true t) x y = 0 by
      by_cases hm : Sum.inr b ∈ terms e j
      · rw [sum_eq_single_of_mem _ hm (fun v _ hv => h v hv)]
        exact Z.weight_le _ _ _ _ _ _
      · rw [sum_eq_zero (fun t ht => h t (ne_of_mem_of_not_mem ht hm))]
        exact Nat.zero_le _
    rintro ((d|⟨d,p,v⟩)|c) hn
    · cases d <;> simp [weight,indicator,name,bit]
    · cases d <;> simp [weight,indicator,name,bit]
    · have hbc : b ≠ c := fun eq => hn (congrArg Sum.inr eq.symm)
      simp [weight,indicator,name,bit,hbc]


theorem col_bound (b : Name) (t : Bool) (i : Equation e) (x y : ℤ) :
    (∑ u ∈ terms e i, Z.weight (name false u) b (mode false u) t x y) ≤ 1 := by
  rcases b with z|a
  · have zero (a : Ordinary) :
        Z.weight (name false (.inr a)) (.inl z) (mode false (.inr a)) t x y = 0 := by
      rcases z with ((_ | _) | (_ | p)) <;> simp [weight,indicator,name,bit]
    rcases shape e i.val i.property with hi|⟨o,ho⟩
    · rw [sum_eq_zero]
      · exact Nat.zero_le _
      · intro u hu
        obtain ⟨a,rfl⟩ := hi _ (List.mem_toFinset.mp hu)
        exact zero a
    · simp [terms,ho,cover,zero]
      exact Z.weight_le _ _ _ _ _ _
  · suffices h : ∀ z : Term, z ≠ .inr a →
        Z.weight (name false z) (.inr a) (mode false z) t x y = 0 by
      by_cases hm : Sum.inr a ∈ terms e i
      · rw [sum_eq_single_of_mem _ hm (fun u _ hu => h u hu)]
        exact Z.weight_le _ _ _ _ _ _
      · rw [sum_eq_zero (fun z hz => h z (ne_of_mem_of_not_mem hz hm))]
        exact Nat.zero_le _
    rintro ((d|⟨d,p,v⟩)|c) hn
    · cases d <;> simp [weight,indicator,name,bit]
    · cases d <;> simp [weight,indicator,name,bit]
    · have hca : c ≠ a := fun eq => hn (congrArg Sum.inr eq)
      simp [weight,indicator,name,bit,hca]

theorem forbidden_spec {I T H G : Type} {ts : I → Finset T}
    (S : Panels.Scheme ts H G) (i : I) {a b}
    (h : (a,b) ∈ S.forbidden i) :
    a ∈ S.left.principal.row i ∧ b ∈ S.right.principal.row i ∧
      ∀ t ∈ ts i, S.cell t ≠ (a,b) := by
  obtain ⟨mem,miss⟩ := mem_sdiff.mp h
  obtain ⟨ma,mb⟩ := mem_product.mp mem
  exact ⟨ma,mb,fun t ht eq => miss (mem_image.mpr ⟨t,ht,eq⟩)⟩

theorem forbidden (i : Equation e) (a b : Name)
    (h : (Sum.inl a, Sum.inl b) ∈ (scheme e).forbidden i) (x y : ℤ) :
    ¬ Z.bit a b x y := by
  obtain ⟨ma,mb,miss⟩ := forbidden_spec (scheme e) i h
  obtain ⟨u,hu,ea⟩ := ((scheme e).left.mem i a).mp ma
  obtain ⟨v,hv,eb⟩ := ((scheme e).right.mem i b).mp mb
  change name false u = a at ea
  change name true v = b at eb
  subst a b
  have ne : v ≠ u := by
    rintro rfl
    exact miss v hv rfl
  have hz := Z.no_other i u v hu hv ne
    (x + if mode false u then 1 else 0) (y + if mode true v then 1 else 0)
  simpa [cross,weight,indicator] using hz

end Filling
end CodeCompletion.Clock.Post.Effective.Links
