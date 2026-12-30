module

public import CodeCompletion.Lift
public import CodeCompletion.LiftRoutes

/-! # Factorization on paths

The paths of a graph are represented by composable edge words. The empty
word has the common coefficient of the vertex identities. All comparisons
are restricted to paths, and no convolution identity is assumed on words
that fail to compose. The proof uses natural coefficients throughout.
-/

@[expose] public section
namespace CodeCompletion.Lift

open ThreeWordCodes ThreeWordCodes.WordSeries
open scoped ThreeWordCodes.WordSeries

variable {E : Type*} {R : E → E → Prop}

/-- Equality on the paths determined by the composability relation. -/
def Agree (R : E → E → Prop) (f g : Series E) : Prop :=
  ∀ w : Word E, w.IsChain R → f w = g w

private theorem agree_bounded {f g : Series E} {n : ℕ}
    (h : ∀ u : Word E, u.IsChain R → u.length ≤ n → f u = g u)
    (p : Series E) (w : Word E) (hw : w.IsChain R) (hn : w.length ≤ n) :
    (p ⋆ f) w = (p ⋆ g) w := by
  induction w generalizing p with
  | nil => simp [h [] .nil hn]
  | cons a w ih =>
    rw [conv_cons,conv_cons,h _ hw hn,ih _ hw.tail (by simp at hn; omega)]

/-- Cancellation is valid even when we only know the product on paths. -/
theorem cancel_paths {p f g : Series E} (hp : p [] = 1)
    (eq : Agree R (p ⋆ f) (p ⋆ g)) : Agree R f g := by
  intro w hw
  induction len : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases w with
    | nil => simpa [hp] using eq [] .nil
    | cons a w =>
      have small : ∀ u : Word E, u.IsChain R → u.length ≤ w.length → f u = g u := by
        intro u hu hn
        exact ih u.length (by simp at len; omega) u hu rfl
      have e := eq (a :: w) hw
      rw [conv_cons,conv_cons,hp,Nat.one_mul,Nat.one_mul,
        agree_bounded small _ w hw.tail le_rfl] at e
      exact Nat.add_right_cancel e

/-- The right unfolding for the geometric series follows from the left
one by associativity and uniqueness of the proper recursion. -/
theorem kleene_right {k : Series E} (hk : k [] = 0) :
    kleene k = epsilon + (kleene k ⋆ k) := by
  let f := k ⋆ kleene k
  let g := kleene k ⋆ k
  have hf : f = k + (k ⋆ f) := by
    unfold f
    conv => lhs; rw [kleene_unfold hk,conv_add,conv_epsilon]
  have hg : g = k + (k ⋆ g) := by
    unfold g
    conv => lhs; rw [kleene_unfold hk,add_conv,epsilon_conv,conv_assoc]
  have eq : f = g := by
    funext w
    induction len : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      cases w with
      | nil => simp [f,g,hk]
      | cons a w =>
        have small : ∀ u : Word E, u.length ≤ w.length → f u = g u := by
          intro u hn
          exact ih u.length (by simp at len; omega) u rfl
        calc
          f (a :: w) = (k + (k ⋆ f)) (a :: w) := congrFun hf _
          _ = (k + (k ⋆ g)) (a :: w) := by
            simp only [Pi.add_apply,conv_cons,hk,Nat.zero_mul,agree_conv _ small _ w le_rfl]
          _ = g (a :: w) := congrFun hg.symm _
  exact (kleene_unfold hk).trans (congrArg (epsilon + ·) eq)

private theorem all_paths_right (w : Word E) :
    1 = epsilon w + (((fun _ => 1) : Series E) ⋆ letters) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      change 1 = 0 + (1 * 0 + (((fun _ => 1) : Series E) ⋆ letters) (b :: w))
      simpa only [epsilon,Nat.mul_zero,Nat.zero_add] using ih


/-- The cycle identity. A unique decomposition into a Q-arc, any number
of turns from K, and a P-arc determines all coefficients of K on paths. -/
theorem cycle_identity {p q k : Series E} (hq : q [] = 1) (hk : k [] = 0)
    (factor : ∀ w : Word E, w.IsChain R → ((q ⋆ kleene k) ⋆ p) w = 1) :
    Agree R (k + (p ⋆ q)) (epsilon + ((p ⋆ letters) ⋆ q)) := by
  let W := q ⋆ kleene k
  have hw : W [] = 1 := by simp [W,hq]
  have unfoldW : W = q + (W ⋆ k) := by
    unfold W
    conv => lhs; rw [kleene_right hk,conv_add,conv_epsilon,← conv_assoc]
  have fixed : Agree R (W ⋆ p) (epsilon + ((W ⋆ p) ⋆ letters)) := by
    intro w hc
    have e : ((W ⋆ p) ⋆ letters) w = (((fun _ => 1) : Series E) ⋆ letters) w :=
      conv_chain hc factor (fun _ _ => rfl)
    rw [Pi.add_apply,e,show (W ⋆ p) w = 1 from factor w hc]
    exact all_paths_right w
  apply cancel_paths hw
  intro w hc
  have eq : ((W ⋆ p) ⋆ q) w = ((epsilon + ((W ⋆ p) ⋆ letters)) ⋆ q) w :=
    conv_chain hc fixed (fun _ _ => rfl)
  simp only [add_conv,epsilon_conv,conv_assoc,Pi.add_apply] at eq
  simp only [conv_add,conv_epsilon,conv_assoc,Pi.add_apply]
  have e := congrFun unfoldW w
  simp only [Pi.add_apply] at e
  omega

/-- On nonempty paths the coefficient of K is precisely the excess
of marked-edge cuts over unmarked cuts. -/
theorem cycle_support {P Q : Set (Word E)} {k : Series E}
    (hq : [] ∈ Q) (hk : k [] = 0)
    (factor : ∀ w : Word E, w.IsChain R → ((poly Q ⋆ kleene k) ⋆ poly P) w = 1) :
    (∀ w : Word E, w ≠ [] → w.IsChain R → Good (poly P) (poly Q) w) ∧
    positivePaths R P Q = {w | w.IsChain R ∧ 0 < k w} := by
  have eq := cycle_identity (show poly Q [] = 1 by simp [poly,hq]) hk factor
  have sum (a : E) (x : Word E) (hc : (a :: x).IsChain R) :
      k (a :: x) + (poly P ⋆ poly Q) (a :: x) =
        ((poly P ⋆ letters) ⋆ poly Q) (a :: x) := by
    simpa [epsilon] using eq _ hc
  constructor
  · rintro (_|⟨a,x⟩) hn hc
    · contradiction
    · exact (Nat.le_add_left _ _).trans (sum a x hc).le
  · ext w
    change (_ ∧ _) ↔ (_ ∧ _)
    apply and_congr_right
    intro hc
    cases w with
    | nil => simp [hk,letters]
    | cons a x => rw [← sum a x hc]; omega



/-- If precisely one cut contributes and its two factors have weight one,
the whole coefficient is one. -/
private theorem unique_cut {f g : Series E} {u v : Word E}
    (hu : f u = 1) (hv : g v = 1)
    (uniq : ∀ x y, x ++ y = u ++ v → 0 < f x → 0 < g y → x = u) :
    (f ⋆ g) (u ++ v) = 1 := by
  induction u generalizing f with
  | nil =>
    cases v with
    | nil => simp [hu,hv]
    | cons a v =>
      have zero : (shift a f ⋆ g) v = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro h
        obtain ⟨x,y,hxy,hx,hy⟩ := conv_pos.mp h
        have eq := uniq (a :: x) y (congrArg (List.cons a) hxy) hx hy
        cases eq
      rw [List.nil_append,conv_cons,hu,hv,zero]
  | cons a u ih =>
    have zero : f [] * g (a :: u ++ v) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      have eq := uniq [] _ rfl (Nat.pos_of_mul_pos_right h) (Nat.pos_of_mul_pos_left h)
      cases eq
    rw [List.cons_append] at zero ⊢
    rw [conv_cons,zero,Nat.zero_add]
    apply ih (f := shift a f) hu
    intro x y he hx hy
    exact (List.cons.inj (uniq (a :: x) y (congrArg (List.cons a) he) hx hy)).2

private theorem poly_one {K : Set (Word E)} {w : Word E} (h : 0 < poly K w) :
    poly K w = 1 := by
  classical
  by_cases hw : w ∈ K <;> simp_all [poly]

/-- Full turns based at distinct vertices have disjoint initial edges,
so prefix freeness alone suffices to control the turn series. -/
theorem turns_one {K : Set (Word E)} (hpre : InformationTheory.IsPrefixFree K)
    (hne : [] ∉ K) {w : Word E} (h : 0 < kleene (poly K) w) :
    kleene (poly K) w = 1 := by
  have zero : poly K [] = 0 := by simp [poly,hne]
  have mem (x : Word E) (hx : 0 < poly K x) : x ∈ K := by
    by_contra hn
    simp [poly,hn] at hx
  induction len : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases w with
    | nil => simp
    | cons a w =>
      rw [kleene_unfold zero,Pi.add_apply,epsilon,Nat.zero_add] at h ⊢
      obtain ⟨u,v,e,hu,hv⟩ := conv_pos.mp h
      have lt : v.length < n := by
        have ne : u ≠ [] := fun he => hne (he ▸ mem _ hu)
        rw [← e,List.length_append] at len
        have := List.length_pos_iff.mpr ne
        omega
      rw [← e]
      exact unique_cut (poly_one hu) (ih _ lt hv rfl) (fun x y he hx _ =>
        hpre x (mem x hx) u (mem u hu)
          (by
            rcases List.append_eq_append_iff.mp he with ⟨t,ht,_⟩ | ⟨t,ht,_⟩
            · exact ⟨t,ht.symm⟩
            · have same := hpre u (mem u hu) x (mem x hx) ⟨t,ht.symm⟩
              rw [same]))


/-- The three factors of a path. -/
abbrev Pieces (E : Type*) := Word E × Word E × Word E

def Parses (P Q K : Set (Word E)) (w : Word E) (t : Pieces E) : Prop :=
  t.1 ++ t.2.1 ++ t.2.2 = w ∧ 0 < poly Q t.1 ∧
    0 < kleene (poly K) t.2.1 ∧ 0 < poly P t.2.2

/-- A unique triple suffices for the convolution hypothesis of
`cycle_identity`. -/
theorem parsed_once {P Q K : Set (Word E)} (hpre : InformationTheory.IsPrefixFree K)
    (hne : [] ∉ K) {w : Word E} (h : ∃! t, Parses P Q K w t) :
    ((poly Q ⋆ kleene (poly K)) ⋆ poly P) w = 1 := by
  obtain ⟨⟨u,v,z⟩,⟨e,hu,hv,hz⟩,uniq⟩ := h
  change u ++ v ++ z = w at e
  subst w
  have pair : (poly Q ⋆ kleene (poly K)) (u ++ v) = 1 := by
    refine unique_cut (poly_one hu) (turns_one hpre hne hv) ?_
    intro x y he hx hy
    exact congrArg Prod.fst (uniq (x,y,z) ⟨congrArg (· ++ z) he,hx,hy,hz⟩)
  refine unique_cut pair (poly_one hz) ?_
  intro x y he hx hy
  obtain ⟨s,t,rfl,hs,ht⟩ := conv_pos.mp hx
  exact congrArg (fun a : Pieces E => a.1 ++ a.2.1) (uniq (s,t,y) ⟨he,hs,ht,hy⟩)


namespace Cycle

variable {I S : Type*}

/-- Read off the three words corresponding to a choice of pivot, number of
blocks, and final delay. The delay of the initial contact is recovered by
subtracting the other contributions from the total number of turns. -/
def pieces (o : Orders I S) (l : Layout I S)
    (arc : Vertex I S → Vertex I S → ℕ → Word E)
    (u v : Vertex I S) (d : ℕ) (x : Split (Vertex I S)) : Pieces E :=
  let w := x.1
  let k := x.2.2
  let t := o.order w * x.2.1
  (arc u w (d - (l.extra u w v + k + t)), arc w w t, arc w v k)

/-- Interface for the spelling of a cycle as edge words. It states the
correspondence between the cuts and the route table, without assuming
that a cut exists or that the correspondence is one-to-one. -/
def Represents (R : E → E → Prop) (P Q K : Set (Word E))
    (o : Orders I S) (l : Layout I S)
    (arc : Vertex I S → Vertex I S → ℕ → Word E) : Prop :=
  ∀ w : Word E, w ≠ [] → w.IsChain R →
    ∃ (u v : Vertex I S) (d : ℕ), w = arc u v d ∧
      ∀ t : Pieces E, Parses P Q K w t ↔
        ∃ x, o.pathSplit l u v d x ∧ pieces o l arc u v d x = t

/-- All cycle words representing the table have nonnegative coefficients,
with support precisely the prescribed powers of turns. -/
theorem local_factorization {P Q K : Set (Word E)} (hp : [] ∈ P) (hq : [] ∈ Q)
    (hpre : InformationTheory.IsPrefixFree K) (hne : [] ∉ K)
    {o : Orders I S} {l : Layout I S} {arc : Vertex I S → Vertex I S → ℕ → Word E}
    (model : Represents R P Q K o l arc) :
    (∀ w : Word E, w ≠ [] → w.IsChain R → Good (poly P) (poly Q) w) ∧
    positivePaths R P Q = {w | w.IsChain R ∧ w ∈ K} := by
  have factor (w : Word E) (hw : w.IsChain R) :
      ((poly Q ⋆ kleene (poly K)) ⋆ poly P) w = 1 := by
    by_cases nil : w = []
    · simp [nil,poly,hq,hp]
    obtain ⟨u,v,d,_,eq⟩ := model w nil hw
    obtain ⟨x,hx,uniq⟩ := o.path_unique l u v d
    apply parsed_once hpre hne
    refine ⟨_,(eq _).mpr ⟨x,hx,rfl⟩,?_⟩
    intro t ht
    obtain ⟨y,hy,rfl⟩ := (eq _).mp ht
    rw [uniq y hy]
  obtain ⟨good,supp⟩ := cycle_support hq (by simp [poly,hne]) factor
  exact ⟨good,supp.trans (by ext w; by_cases h : w ∈ K <;> simp [poly,h])⟩

end Cycle
end CodeCompletion.Lift
