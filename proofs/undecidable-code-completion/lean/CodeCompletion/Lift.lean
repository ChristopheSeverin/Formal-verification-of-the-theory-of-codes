module

public import ThreeWordCodes.Certificate
public import ThreeWordCodes.Prefix
public import ThreeWordCodes.Substitution
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Finite.List

/-! # Lifting from paths to words

The relation `R` on edges means that two consecutive edges are composable.
`L` is the set of breaks marked left. The right flank is constructed by
reversing words and using the other breaks in reverse order. A first-break
induction compares the two convolution coefficients, including the cut on
the break itself. Coefficients throughout this file are natural numbers.
-/

@[expose] public section

namespace CodeCompletion.Lift

open ThreeWordCodes ThreeWordCodes.WordSeries
open scoped ThreeWordCodes.WordSeries

variable {E : Type*}

def revRel (R : E → E → Prop) (a b : E) := R b a

def backwards (f : Series E) : Series E := fun w => f w.reverse

def mirror (X : Set (Word E)) : Set (Word E) := {w | w.reverse ∈ X}

/-- A flank consists of zero or more defects followed by a nonempty
path of the given set. The empty word may also occur by the base rule. -/
inductive Span (P : Set (Word E)) (L : E → E → Prop) : Word E → Prop
  | base {w} : w ∈ P → Span P L w
  | step {u v a b} : u ++ [a] ∈ P → u ∉ P → L a b →
      Span P L (b :: v) → Span P L (u ++ a :: b :: v)

/-- An edge rank that increases across a permitted break following a defect. -/
def Ranked (P : Set (Word E)) (L : E → E → Prop) : Prop :=
  ∃ (r : E → ℕ) (n : ℕ), (∀ a, r a ≤ n) ∧
    ∀ (u : Word E) (a b i : E), u ++ [a] ∈ P → u ∉ P → L a b →
      (u ++ [a]).head? = some i → r i < r b

variable {P : Set (Word E)} {R L : E → E → Prop}

theorem finite_span [Finite E] (fin : P.Finite) (rank : Ranked P L) :
    Set.Finite {w | Span P L w} := by
  obtain ⟨r,n,bound,inc⟩ := rank
  obtain ⟨m,hm⟩ := (fin.image List.length).bddAbove
  have size (w : Word E) (h : w ∈ P) : w.length ≤ m := hm ⟨w,h,rfl⟩
  have aux (w : Word E) (h : Span P L w) : ∀ i, w.head? = some i →
      w.length ≤ (n + 1 - r i) * m := by
    induction h with
    | @base w hw =>
      intro i _
      have := bound i
      exact (size w hw).trans (Nat.le_mul_of_pos_left _ (by omega))
    | @step u v a b hp hn hl _ ih =>
      intro i hi
      have hh : (u ++ [a]).head? = some i := by
        cases u <;> simpa using hi
      have lt := inc u a b i hp hn hl hh
      have card := size _ hp
      have recu := ih b rfl
      have bd := bound b
      have num := Nat.mul_le_mul_right m (show n+1-r b+1 ≤ n+1-r i by omega)
      rw [Nat.add_mul, Nat.one_mul] at num
      simp only [List.length_append, List.length_cons, List.length_nil] at card recu ⊢
      omega
  apply (List.finite_length_le E ((n+1)*m)).subset
  rintro (_|⟨a,w⟩) hw
  · exact Nat.zero_le _
  · exact (aux _ hw a rfl).trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))

/-- The gap after a maximal initial path is unique. -/
private theorem first_unique {u v s t : Word E} {a b c d : E}
    (hu : (u ++ [a]).IsChain R) (hab : ¬R a b)
    (hs : (s ++ [c]).IsChain R) (hcd : ¬R c d)
    (e : u ++ a :: b :: v = s ++ c :: d :: t) :
    u = s ∧ a = c ∧ b = d ∧ v = t := by
  have eq : (u ++ [a]) ++ b :: v = (s ++ [c]) ++ d :: t := by simpa using e
  have aux {x w : Word E} {i j : E} (h : (x ++ [i] ++ j :: w).IsChain R)
      (no : ¬R i j) : False := by
    have hc : (x ++ i :: j :: w).IsChain R := by simpa using h
    exact no (List.isChain_append_cons_cons.mp hc).2.1
  have pref : u ++ [a] = s ++ [c] := by
    rcases List.append_eq_append_iff.mp eq with ⟨m,hm,he⟩ | ⟨m,hm,he⟩
    · cases m with
      | nil => simpa using hm.symm
      | cons j w =>
        change b :: v = j :: (w ++ d :: t) at he
        have hbj := (List.cons.inj he).1
        subst j
        rw [hm] at hs
        exact False.elim (aux hs hab)
    · cases m with
      | nil => simpa using hm
      | cons j w =>
        change d :: t = j :: (w ++ b :: v) at he
        have hdj := (List.cons.inj he).1
        subst j
        rw [hm] at hu
        exact False.elim (aux hu hcd)
  obtain ⟨rfl, hlast⟩ := List.append_inj' pref (by simp)
  have := List.append_cancel_left e
  simp_all only [List.cons.injEq, and_self, true_and]

/-- At the first break, the flank has the first path as a defect
and then starts over. -/
private theorem span_break (paths : ∀ w ∈ P, w.IsChain R) (gaps : ∀ i j, L i j → ¬R i j)
    {u : Word E} {a b : E} (hu : (u ++ [a]).IsChain R) (hab : ¬R a b)
    (v : Word E) :
    Span P L (u ++ a :: b :: v) ↔
      u ++ [a] ∈ P ∧ u ∉ P ∧ L a b ∧ Span P L (b :: v) := by
  refine ⟨?_, fun ⟨p,h,l,f⟩ => .step p h l f⟩
  intro h
  generalize eq : u ++ a :: b :: v = w at h
  cases h with
  | base p =>
    have := paths _ p
    rw [← eq] at this
    exact False.elim (hab (List.isChain_append_cons_cons.mp this).2.1)
  | step p h l f =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := first_unique hu hab (paths _ p) (gaps _ _ l) eq
    exact ⟨p,h,l,f⟩

private theorem span_path (gaps : ∀ i j, L i j → ¬R i j)
    {w : Word E} (hw : w.IsChain R) : Span P L w ↔ w ∈ P := by
  refine ⟨?_, Span.base⟩
  intro h
  cases h with
  | base p => exact p
  | step p _ l _ => exact False.elim (gaps _ _ l (List.isChain_append_cons_cons.mp hw).2.1)

private theorem span_avoids (paths : ∀ w ∈ P, w.IsChain R)
    {w : Word E} (h : Span P L w) :
    w.IsChain (fun i j => R i j ∨ L i j) := by
  induction h with
  | base p => exact (paths _ p).imp (fun _ _ h => Or.inl h)
  | step p _ l _ ih =>
    exact List.isChain_append_cons_cons.mpr
      ⟨(paths _ p).imp (fun _ _ h => Or.inl h), Or.inr l, ih⟩


section Convolution

private theorem snoc_conv (p q : Series E) (x : Word E) (a : E) :
    (p ⋆ q) (x ++ [a]) = p (x ++ [a]) * q [] +
      (p ⋆ (fun u => q (u ++ [a]))) x := by
  induction x generalizing p with
  | nil => simp [conv_cons, shift, Nat.add_comm]
  | cons b x ih =>
    rw [List.cons_append, conv_cons, ih, conv_cons]
    simp only [shift, List.cons_append]
    omega

private theorem backwards_conv (p q : Series E) :
    backwards (p ⋆ q) = backwards q ⋆ backwards p := by
  funext w
  induction w generalizing p q with
  | nil => simp [backwards, Nat.mul_comm]
  | cons a w ih =>
    change (p ⋆ q) (a :: w).reverse = _
    rw [List.reverse_cons, snoc_conv, conv_cons]
    have aux := ih p (fun u => q (u ++ [a]))
    simp only [backwards, List.reverse_cons, List.reverse_nil] at aux ⊢
    rw [aux, Nat.mul_comm, show shift a (backwards q) = backwards (fun u => q (u ++ [a])) by
      funext x; simp [shift, backwards]]

private theorem backwards_letters : backwards (letters : Series E) = letters := by
  funext w
  cases w with
  | nil => rfl
  | cons a u =>
    cases u with
    | nil => rfl
    | cons b v =>
      have non : (v.reverse ++ [b,a]).length ≥ 2 := by simp
      simp only [backwards, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append]
      generalize v.reverse ++ [b,a] = z at non ⊢
      match z with
      | [] => rfl
      | [_] => simp at non
      | _ :: _ :: _ => rfl

private theorem rev_rev (p : Series E) : backwards (backwards p) = p := by
  funext x; simp [backwards]

/-- Comparison of the two kinds of cuts at a single nonempty word. -/
def Good (p q : Series E) (w : Word E) : Prop :=
  (p ⋆ q) w ≤ ((p ⋆ letters) ⋆ q) w

private theorem good_reverse (p q : Series E) (w : Word E) :
    Good (backwards q) (backwards p) w.reverse ↔ Good p q w := by
  unfold Good
  rw [← backwards_conv, ← backwards_letters (E := E), ← backwards_conv,
    ← backwards_conv, ← conv_assoc]
  simp [backwards, backwards_letters]

private theorem conv_slice (p q : Series E) (x y : Word E) :
    ((fun u => p (x ++ u)) ⋆ q) y ≤ (p ⋆ q) (x ++ y) := by
  induction x generalizing p with
  | nil => exact le_rfl
  | cons a x ih =>
    rw [List.cons_append, conv_cons]
    exact (ih (shift a p)).trans (Nat.le_add_left _ _)

private theorem conv_slice_eq (p q : Series E) (x y : Word E)
    (h : ∀ u v : Word E, x = u ++ v → v ≠ [] → q (v ++ y) = 0) :
    (p ⋆ q) (x ++ y) = ((fun u => p (x ++ u)) ⋆ q) y := by
  induction x generalizing p with
  | nil => rfl
  | cons a x ih =>
    have zero := h [] (a :: x) rfl (by simp)
    rw [List.cons_append] at zero
    rw [List.cons_append, conv_cons, zero, Nat.mul_zero, Nat.zero_add]
    exact ih (shift a p) fun u v eq hn => h (a :: u) v (congrArg (List.cons a) eq) hn

private theorem conv_head (p p' q : Series E) (b : E) (v : Word E)
    (h0 : p [] = p' []) (h : ∀ z, p (b :: z) = p' (b :: z)) :
    (p ⋆ q) (b :: v) = (p' ⋆ q) (b :: v) := by
  rw [conv_cons, conv_cons, h0, show shift b p = shift b p' from funext h]

theorem conv_chain {p q p' q' : Series E} {w : Word E} (hw : w.IsChain R)
    (hp : ∀ x, x.IsChain R → p x = p' x)
    (hq : ∀ y, y.IsChain R → q y = q' y) :
    (p ⋆ q) w = (p' ⋆ q') w := by
  suffices ∀ (u : Word E) (v : Word E), (u ++ v).IsChain R →
      ((fun z => p (u ++ z)) ⋆ q) v = ((fun z => p' (u ++ z)) ⋆ q') v from
    this [] w hw
  intro u v
  induction v generalizing u with
  | nil =>
    intro h
    simp [hp _ (by simpa using h : u.IsChain R), hq [] .nil]
  | cons a v ih =>
    intro h
    have hu := (List.isChain_append.mp h).1
    have hv := (List.isChain_append.mp h).2.1
    rw [conv_cons, conv_cons, List.append_nil, hp _ hu, hq _ hv]
    change p' u * q' (a :: v) + ((fun z => p (u ++ a :: z)) ⋆ q) v =
      p' u * q' (a :: v) + ((fun z => p' (u ++ a :: z)) ⋆ q') v
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      congrArg (p' u * q' (a :: v) + ·) (ih (u ++ [a]) (by simpa using h))

end Convolution


/-- The indicator polynomial of a set. -/
noncomputable def poly (P : Set (Word E)) : Series E := by
  classical
  exact fun w => if w ∈ P then 1 else 0

/-- The indicator of the extended flank. -/
noncomputable def wide (P : Set (Word E)) (L : E → E → Prop) : Series E :=
  poly {w | Span P L w}

variable {Q : Set (Word E)} {D : E → E → Prop}

private theorem wide_pos {w : Word E} : 0 < wide P L w ↔ Span P L w := by
  classical
  by_cases h : Span P L w <;> simp [wide, poly, h]

private theorem wide_path (gaps : ∀ i j, L i j → ¬R i j)
    {w : Word E} (hw : w.IsChain R) : wide P L w = poly P w := by
  classical
  simp [wide, poly, span_path gaps hw]

private theorem path_agreement (lgaps : ∀ i j, L i j → ¬R i j)
    (dgaps : ∀ i j, D i j → ¬revRel R i j)
    {w : Word E} (hw : w.IsChain R) :
    (wide P L ⋆ backwards (wide Q D)) w = (poly P ⋆ backwards (poly Q)) w ∧
    ((wide P L ⋆ letters) ⋆ backwards (wide Q D)) w =
      ((poly P ⋆ letters) ⋆ backwards (poly Q)) w := by
  have hp (x : Word E) (h : x.IsChain R) : wide P L x = poly P x := wide_path lgaps h
  have hq (x : Word E) (h : x.IsChain R) :
      backwards (wide Q D) x = backwards (poly Q) x :=
    wide_path dgaps (List.isChain_reverse.mpr h)
  exact ⟨conv_chain hw hp hq, conv_chain hw (fun _ hx =>
    conv_chain hx hp (fun _ _ => rfl)) hq⟩

/-- No negative cut can lie strictly before a left break, since then
the right factor would contain that break. -/
private theorem right_zero (paths : ∀ w ∈ Q, w.IsChain (revRel R))
    {x : Word E} {a b : E} (bad : ¬R a b) (forbid : ¬D b a) (y : Word E)
    (u v : Word E) (eq : x ++ [a] = u ++ v) (hv : v ≠ []) :
    backwards (wide Q D) (v ++ b :: y) = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  have chain := List.isChain_reverse.mp (span_avoids paths (wide_pos.mp h))
  have last : v.getLast? = some a := by
    rw [← List.getLast?_append_of_ne_nil u hv, ← eq]
    exact List.getLast?_eq_some_iff.mpr ⟨_,rfl⟩
  exact ((List.isChain_append.mp chain).2.2 a last b rfl).elim bad forbid

/-- A left break after the first path. If it is a defect, transfer the
inequality from the shorter word. Otherwise the only possible negative
cut is paid for by the final edge of the first path. -/
private theorem left_gap (paths : ∀ w ∈ P, w.IsChain R)
    (qpaths : ∀ w ∈ Q, w.IsChain (revRel R)) (p0 : [] ∈ P)
    (gaps : ∀ i j, L i j → ¬R i j) (disj : ∀ i j, L i j → ¬D j i)
    {x y : Word E} {a b : E} (hx : (x ++ [a]).IsChain R) (hl : L a b)
    (ih : Good (wide P L) (backwards (wide Q D)) (b :: y)) :
    Good (wide P L) (backwards (wide Q D)) ((x ++ [a]) ++ b :: y) := by
  classical
  let p := wide P L
  let q := backwards (wide Q D)
  let t (z : Word E) := p (x ++ [a] ++ z)
  have cut : (p ⋆ q) (x ++ [a] ++ b :: y) = (t ⋆ q) (b :: y) :=
    conv_slice_eq p q _ _ (right_zero qpaths (gaps _ _ hl) (disj _ _ hl) y)
  change (p ⋆ q) _ ≤ ((p ⋆ letters) ⋆ q) _
  rw [cut]
  have span (z : Word E) := span_break paths gaps hx (gaps _ _ hl) z
  by_cases defct : x ++ [a] ∈ P ∧ x ∉ P
  · have zero : t [] = p [] := by
      simp [t, p, wide_path gaps hx, wide_path gaps (List.IsChain.nil (R := R)),
        poly, defct.1, p0]
    have resets (z : Word E) : t (b :: z) = p (b :: z) := by
      simp [t, p, wide, poly, span z, defct.1, defct.2, hl]
    rw [conv_head t p q b y zero resets, conv_assoc]
    refine ih.trans ?_
    change ((p ⋆ letters) ⋆ q) _ ≤ _
    rw [conv_assoc, ← conv_head t p (letters ⋆ q) b y zero resets]
    exact conv_slice p (letters ⋆ q) (x ++ [a]) (b :: y)
  · have dead : shift b t = 0 := by
      funext z
      simp [shift, t, p, wide, poly, span z, hl]
      tauto
    have smaller : p (x ++ [a]) ≤ p x := by
      have ux := (List.isChain_append.mp hx).1
      unfold p
      rw [wide_path gaps hx, wide_path gaps ux]
      by_cases endp : x ++ [a] ∈ P
      · have init : x ∈ P := by_contra fun hn => defct ⟨endp,hn⟩
        simp [poly, endp, init]
      · simp [poly, endp]
    have lead : t [] ≤ (p ⋆ letters) (x ++ [a]) := by
      rw [show t [] = p (x ++ [a]) by simp [t]]
      exact smaller.trans (by simpa [letters, epsilon] using cut_le p letters x [a])
    rw [conv_cons, dead, zero_conv, Pi.zero_apply, Nat.add_zero]
    exact (Nat.mul_le_mul_right _ lead).trans (cut_le (p ⋆ letters) q _ _)


private def Front (R L : E → E → Prop) (w : Word E) : Prop :=
  ∃ (x y : Word E) (a b : E), w = (x ++ [a]) ++ b :: y ∧
    (x ++ [a]).IsChain R ∧ L a b

private theorem side (paths : ∀ w ∈ P, w.IsChain R) {u : Word E}
    (hu : Span P L u) (v : Word E) : u.IsChain R ∨ Front R L (u ++ v) := by
  cases hu with
  | base h => exact Or.inl (paths _ h)
  | @step x y a b h _ hl _ => exact Or.inr ⟨x,y ++ v,a,b,by simp,paths _ h,hl⟩

private theorem boundary {u v : Word E}
    (hu : u.IsChain R) (hv : v.IsChain R) (bad : ¬(u ++ v).IsChain R)
    (cover : ∀ i j, ¬R i j → L i j ∨ D j i) :
    Front R L (u ++ v) ∨ Front (revRel R) D (u ++ v).reverse := by
  induction u using List.reverseRecOn with
  | nil => exact False.elim (bad hv)
  | append_singleton x a _ =>
    cases v with
    | nil => exact False.elim (bad (by simpa using hu))
    | cons b y =>
      have ab : ¬R a b := fun h =>
        bad (by simpa using List.isChain_append_cons_cons.mpr ⟨hu,h,hv⟩)
      rcases cover _ _ ab with hl | hd
      · exact Or.inl ⟨x,y,a,b,rfl,hu,hl⟩
      · have rev : (b :: y).reverse.IsChain (revRel R) :=
          List.isChain_reverse.mpr hv
        exact Or.inr ⟨y.reverse,x.reverse,b,a,by simp,by simpa using rev,hd⟩


private theorem front_or_back (paths : ∀ w ∈ P, w.IsChain R)
    (qpaths : ∀ w ∈ Q, w.IsChain (revRel R))
    (cover : ∀ i j, ¬R i j → L i j ∨ D j i)
    {w : Word E} (bad : ¬w.IsChain R) (pos : 0 < (wide P L ⋆ backwards (wide Q D)) w) :
    Front R L w ∨ Front (revRel R) D w.reverse := by
  obtain ⟨u,v,rfl,hp,hq⟩ := conv_pos.mp pos
  rcases side paths (wide_pos.mp hp) v with hu | hl
  · rcases side qpaths (wide_pos.mp hq) u.reverse with hv | hd
    · exact boundary hu (List.isChain_reverse.mp hv) bad cover
    · right
      rwa [List.reverse_append]
  · exact Or.inl hl


/-- Extend nonnegativity on nonempty paths to all nonempty words. Q is read
in reverse throughout, so its first edge here is its global last edge. -/
theorem good_all (paths : ∀ w ∈ P, w.IsChain R) (qpaths : ∀ w ∈ Q, w.IsChain (revRel R))
    (p0 : [] ∈ P) (q0 : [] ∈ Q)
    (lgaps : ∀ i j, L i j → ¬R i j) (dgaps : ∀ i j, D i j → ¬revRel R i j)
    (cover : ∀ i j, ¬R i j → L i j ∨ D j i) (disj : ∀ i j, L i j → ¬D j i)
    (positive : ∀ w : Word E, w ≠ [] → w.IsChain R → Good (poly P) (backwards (poly Q)) w)
    (w : Word E) (hw : w ≠ []) : Good (wide P L) (backwards (wide Q D)) w := by
  induction w using WellFounded.induction (measure (List.length (α := E))).wf with
  | h w ih =>
    by_cases comp : w.IsChain R
    · obtain ⟨neg,pos⟩ := path_agreement (P := P) (Q := Q) lgaps dgaps comp
      unfold Good
      rw [neg,pos]
      exact positive w hw comp
    by_cases pos : 0 < (wide P L ⋆ backwards (wide Q D)) w
    · rcases front_or_back paths qpaths cover comp pos with
        ⟨x,y,a,b,rfl,hx,hl⟩ | ⟨x,y,a,b,eq,hx,hd⟩
      · exact left_gap paths qpaths p0 lgaps disj hx hl
          (ih (b :: y) (by
            change (b :: y).length < (x ++ [a] ++ b :: y).length
            simp
            omega) (by simp))
      · rw [← good_reverse, rev_rev, eq]
        apply left_gap qpaths paths q0 dgaps (fun i j d l => disj _ _ l d) hx hd
        have len := congrArg List.length eq
        have small := ih (b :: y).reverse
          (by
            change (b :: y).reverse.length < w.length
            simp at len ⊢
            omega) (by simp)
        simpa only [List.reverse_reverse, rev_rev] using (good_reverse _ _ _).mpr small
    · exact (Nat.eq_zero_of_not_pos pos).le.trans (Nat.zero_le _)


/-- The nonempty paths in the support of the path polynomial
`1 + P(A-1)Q`. At the empty word the strict inequality never holds. -/
def support (R : E → E → Prop) (P Q : Set (Word E)) : Set (Word E) :=
  {w | w.IsChain R ∧ (poly P ⋆ backwards (poly Q)) w <
    ((poly P ⋆ letters) ⋆ backwards (poly Q)) w}

/-- The lifting construction gives a finite polynomial certificate. -/
theorem certificate [Finite E] (paths : ∀ w ∈ P, w.IsChain R)
    (qpaths : ∀ w ∈ Q, w.IsChain (revRel R))
    (p0 : [] ∈ P) (q0 : [] ∈ Q) (fp : P.Finite) (fq : Q.Finite)
    (lgaps : ∀ i j, L i j → ¬R i j) (dgaps : ∀ i j, D i j → ¬revRel R i j)
    (cover : ∀ i j, ¬R i j → L i j ∨ D j i) (disj : ∀ i j, L i j → ¬D j i)
    (rP : Ranked P L) (rQ : Ranked Q D)
    (positive : ∀ w : Word E, w ≠ [] → w.IsChain R → Good (poly P) (backwards (poly Q)) w) :
    HasFiniteCertificate (support R P Q) := by
  let p := wide P L
  let q := backwards (wide Q D)
  let f (w : Word E) := epsilon w + ((p ⋆ letters) ⋆ q) w - (p ⋆ q) w
  have hp : p [] = 1 := by simp [p,wide,poly,Span.base (L := L) p0]
  have hq : q [] = 1 := by simp [q,backwards,wide,poly,Span.base (L := D) q0]
  refine ⟨p,q,f,hp,hq,?_,?_,?_,?_⟩
  · exact (finite_span fp rP).subset fun _ h => wide_pos.mp h
  · apply ((finite_span fq rQ).image List.reverse).subset
    exact fun w h => ⟨w.reverse,wide_pos.mp h,List.reverse_reverse w⟩
  · funext w
    change f w + (p ⋆ q) w = _
    apply Nat.sub_add_cancel
    by_cases hw : w = []
    · simp [hw,hp,hq,epsilon,letters]
    · have h := good_all paths qpaths p0 q0 lgaps dgaps cover disj positive w hw
      exact h.trans (Nat.le_add_left _ _)
  · rintro w ⟨hw,h⟩
    obtain ⟨neg,pos⟩ := path_agreement (P := P) (Q := Q) lgaps dgaps hw
    rw [← neg, ← pos] at h
    exact Nat.sub_pos_of_lt (h.trans_le (Nat.le_add_left _ _))


/-- On a finite alphabet, any strictly increasing integer measure gives
a bounded natural rank. -/
theorem rank_int [Finite E] (r : E → ℤ)
    (inc : ∀ (u : Word E) (a b i : E), u ++ [a] ∈ P → u ∉ P → L a b →
      (u ++ [a]).head? = some i → r i < r b) : Ranked P L := by
  obtain ⟨m,hm⟩ := (Set.finite_range r).bddBelow
  let k (i : E) := (r i - m).toNat
  obtain ⟨n,hn⟩ := (Set.finite_range k).bddAbove
  refine ⟨k,n,fun i => hn ⟨i,rfl⟩,?_⟩
  intro u a b i hp hx hl hi
  have lower : m ≤ r i := hm ⟨i,rfl⟩
  have lt := inc u a b i hp hx hl hi
  unfold k
  omega

/-- Left and right defect inequalities in the global orientation.
For an edge `e`, `r e` is the label of its source and `t e` the label
of its target. -/
structure Labels (P Q : Set (Word E)) (r t : E → ℤ) : Prop where
  left : ∀ (u : Word E) (a i : E), u ++ [a] ∈ P → u ∉ P →
    (u ++ [a]).head? = some i → r i ≤ t a
  right : ∀ (u : Word E) (a i : E), a :: u ∈ Q → u ∉ Q →
    (a :: u).getLast? = some i → t i < r a

/-- Nonempty paths having positive coefficient in `1 + P(A-1)Q`. -/
def positivePaths (R : E → E → Prop) (P Q : Set (Word E)) : Set (Word E) :=
  {w | w.IsChain R ∧ (poly P ⋆ poly Q) w < ((poly P ⋆ letters) ⋆ poly Q) w}

/-- Lift nonnegative path coefficients to a finite certificate over the
edge alphabet, using integer labels to colour the breaks. -/
theorem edge_certificate [Finite E]
    (paths : ∀ w ∈ P, w.IsChain R) (qpaths : ∀ w ∈ Q, w.IsChain R)
    (p0 : [] ∈ P) (q0 : [] ∈ Q) (fp : P.Finite) (fq : Q.Finite)
    {r t : E → ℤ} (labels : Labels P Q r t)
    (positive : ∀ w : Word E, w ≠ [] → w.IsChain R → Good (poly P) (poly Q) w) :
    HasFiniteCertificate (positivePaths R P Q) := by
  let left (a b : E) := ¬R a b ∧ t a < r b
  let right (a b : E) := ¬R b a ∧ r a ≤ t b
  have rP : Ranked P left := by
    apply rank_int r
    intro u a b i hp hn hl hi
    exact (labels.left u a i hp hn hi).trans_lt hl.2
  have rQ : Ranked (mirror Q) right := by
    apply rank_int t
    intro u a b i hp hn hd hi
    have mem : a :: u.reverse ∈ Q := by simpa [mirror] using hp
    have last : (a :: u.reverse).getLast? = some i := by
      rw [← show (u ++ [a]).reverse = a :: u.reverse by simp, List.getLast?_reverse]
      exact hi
    exact (labels.right _ _ _ mem hn last).trans_le hd.2
  have fQ : (mirror Q).Finite := by
    apply (fq.image List.reverse).subset
    exact fun w h => ⟨w.reverse,h,List.reverse_reverse w⟩
  have pathQ (w : Word E) (h : w ∈ mirror Q) : w.IsChain (revRel R) :=
    List.isChain_reverse.mp (qpaths w.reverse h)
  have mQ : backwards (poly (mirror Q)) = poly Q := by
    funext w
    have eq : w.reverse ∈ mirror Q ↔ w ∈ Q := by simp [mirror]
    by_cases h : w ∈ Q
    · simp [backwards,poly,eq.mpr h,h]
    · simp [backwards,poly,mt eq.mp h,h]
  have lift := certificate paths pathQ p0 q0 fp fQ
    (L := left) (D := right) (fun _ _ h => h.1) (fun _ _ h => h.1)
    (fun i j h => (lt_or_ge (t i) (r j)).imp (And.intro h) (And.intro h))
    (fun _ _ h d => h.2.not_ge d.2) rP rQ (by rwa [mQ])
  unfold support at lift
  rw [mQ] at lift
  exact lift

/-- Finite positive completion over the edge alphabet. -/
theorem edge_lifting [Fintype E] [Nonempty E]
    (paths : ∀ w ∈ P, w.IsChain R) (qpaths : ∀ w ∈ Q, w.IsChain R)
    (p0 : [] ∈ P) (q0 : [] ∈ Q) (fp : P.Finite) (fq : Q.Finite)
    {r t : E → ℤ} (labels : Labels P Q r t)
    (positive : ∀ w : Word E, w ≠ [] → w.IsChain R → Good (poly P) (poly Q) w) :
    HasPositiveCompletion (positivePaths R P Q) :=
  (edge_certificate paths qpaths p0 q0 fp fq labels positive).toPositive

/-- The lifting lemma. The spelling of the edges can be any injective
nonerasing prefix code on a finite alphabet. -/
theorem lifting [Fintype E] [Nonempty E] {A : Type*} [Fintype A]
    {v : E → Word A} (inj : Function.Injective v)
    (pre : InformationTheory.IsPrefixFree (Set.range v)) (hne : [] ∉ Set.range v)
    (paths : ∀ w ∈ P, w.IsChain R) (qpaths : ∀ w ∈ Q, w.IsChain R)
    (p0 : [] ∈ P) (q0 : [] ∈ Q) (fp : P.Finite) (fq : Q.Finite)
    {r t : E → ℤ} (labels : Labels P Q r t)
    (positive : ∀ w : Word E, w ≠ [] → w.IsChain R → Good (poly P) (poly Q) w) :
    HasPositiveCompletion (spell v '' positivePaths R P Q) := by
  classical
  have fin := Set.finite_range v
  have inner := prefix_completion_explicit fin.toFinset (by simpa using pre) (by simpa using hne)
  exact completion_substitution inj (by simpa using inner.toPositive)
    (edge_lifting paths qpaths p0 q0 fp fq labels positive)

end CodeCompletion.Lift
