module

public import CodeCompletion.LiftConnector
public import CodeCompletion.LiftTransferPaths

/-!
# Signed coefficients through two distinguished edges

The decomposition uses the given positions in the word. Other occurrences
of either letter are harmless. It keeps the two outside contributions
separate, so simultaneous corrections at the two ends are additive.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Lift.Multiple

open ThreeWordCodes ThreeWordCodes.WordSeries
open scoped ThreeWordCodes.WordSeries

variable {E : Type*}

/-- The coefficient of P(A−1)Q. -/
def signed (p q : Series E) (x : Word E) : ℤ :=
  (((p ⋆ letters) ⋆ q) x : ℤ) - (p ⋆ q) x

theorem signed_left_add (p p' q : Series E) (x : Word E) :
    signed (p + p') q x = signed p q x + signed p' q x := by
  simp only [signed,add_conv,Pi.add_apply,Int.natCast_add]
  omega

theorem signed_right_add (p q q' : Series E) (x : Word E) :
    signed p (q + q') x = signed p q x + signed p q' x := by
  simp only [signed,conv_add,Pi.add_apply,Int.natCast_add]
  omega

theorem signed_restrict {p q p' q' : Series E} {x : Word E}
    (left : ∀ a, a <+: x → p a = p' a) (right : ∀ b, b <:+ x → q b = q' b) :
    signed p q x = signed p' q' x := by
  have h (u : Word E) (hu : u <+: x) : (p ⋆ letters) u = (p' ⋆ letters) u :=
    Connector.restrict (fun a ha => left a (ha.trans hu)) (fun _ _ => rfl)
  rw [signed,signed,Connector.restrict h right,Connector.restrict left right]

theorem signed_left_zero (p q : Series E) (x : Word E) (h : ∀ a, a <+: x → p a = 0) :
    signed p q x = 0 := by
  have e := signed_restrict (p' := 0) (q := q) (q' := q) h (fun _ _ => rfl)
  rw [e]
  simp [signed]

theorem signed_right_zero (p q : Series E) (x : Word E) (h : ∀ b, b <:+ x → q b = 0) :
    signed p q x = 0 := by
  have e := signed_restrict (q' := 0) (p := p) (p' := p) (fun _ _ => rfl) h
  have z (f : Series E) : (f ⋆ 0) x = 0 := by
    clear h e
    induction x generalizing f with
    | nil => simp
    | cons a t ih => rw [conv_cons,ih]; simp
  rw [e,signed,z,z]
  simp

/-- Split once at the distinguished letter. The central summand marks
that letter, the two signed coefficients collect all other cuts. -/
theorem split (p q : Series E) (w : Word E) (y : E) (t : Word E) :
    signed p q (w ++ y :: t) =
      signed p (fun i => q (i ++ y :: t)) w + (p w : ℤ) * q t +
        signed (fun j => p (w ++ y :: j)) q t := by
  rw [signed,Connector.marked,Connector.split p q]
  simp only [signed,Int.natCast_add,Int.natCast_mul]
  omega

/-- The three groups between the distinguished edges, including each
edge itself. The middle term contains both positive and negative cuts. -/
def core (m : ℕ) (f g : Series E) (gamma : ℕ) (t : Word E) : ℤ :=
  (m : ℤ) * g t + signed f g t + (f t : ℤ) * gamma

/-- Exact decomposition, prior to imposing support restrictions. -/
theorem decompose (p q : Series E) (w : Word E) (y : E) (t : Word E) (z : E) (v : Word E) :
    signed p q (w ++ y :: (t ++ z :: v)) =
      signed p (fun i => q (i ++ y :: (t ++ z :: v))) w +
      core (p w) (fun i => p (w ++ y :: i)) (fun j => q (j ++ z :: v)) (q v) t +
      signed (fun j => p (w ++ y :: (t ++ z :: j))) q v := by
  rw [split,split (fun j => p (w ++ y :: j)) q t z v]
  dsimp only [core]
  omega

/-- Raw coefficient in the absence of spanning terms. Only occurrences
at a suffix of w or prefix of v are relevant. -/
theorem raw (p q : Series E) (w : Word E) (y : E) (t : Word E) (z : E) (v : Word E)
    (noQ : ∀ i, i <:+ w → q (i ++ y :: (t ++ z :: v)) = 0)
    (noP : ∀ j, j <+: v → p (w ++ y :: (t ++ z :: j)) = 0) :
    signed p q (w ++ y :: (t ++ z :: v)) =
      core (p w) (fun i => p (w ++ y :: i)) (fun j => q (j ++ z :: v)) (q v) t := by
  rw [decompose,signed_right_zero p _ w noQ,signed_left_zero _ q v noP,zero_add,add_zero]

/-- Difference formula for simultaneous corrections. A newly spanning
term in P cannot multiply a newly spanning term in Q. The correction at
either end is exactly its one-sided signed convolution. -/
theorem adjust (p q p' q' deltaP deltaQ : Series E)
    (w : Word E) (y : E) (t : Word E) (z : E) (v : Word E)
    (left : ∀ i, i <+: w → p' i = p i)
    (right : ∀ i, i <:+ v → q' i = q i)
    (transfer : ∀ i, i <+: t → p' (w ++ y :: i) = p (w ++ y :: i))
    (exit : ∀ j, j <:+ t → q' (j ++ z :: v) = q (j ++ z :: v))
    (spanQ : ∀ i, i <:+ w → q' (i ++ y :: (t ++ z :: v)) =
      q (i ++ y :: (t ++ z :: v)) + deltaQ i)
    (spanP : ∀ j, j <+: v → p' (w ++ y :: (t ++ z :: j)) =
      p (w ++ y :: (t ++ z :: j)) + deltaP j) :
    signed p' q' (w ++ y :: (t ++ z :: v)) =
      signed p q (w ++ y :: (t ++ z :: v)) + signed p deltaQ w + signed deltaP q v := by
  have e₁ := signed_restrict (q' := (fun i => q (i ++ y :: (t ++ z :: v))) + deltaQ)
    (q := fun i => q' (i ++ y :: (t ++ z :: v))) left spanQ
  have e₂ := signed_restrict (p' := (fun j => p (w ++ y :: (t ++ z :: j))) + deltaP)
    (p := fun j => p' (w ++ y :: (t ++ z :: j))) spanP right
  have e₃ := signed_restrict (p := fun i => p' (w ++ y :: i))
    (p' := fun i => p (w ++ y :: i))
    (q := fun j => q' (j ++ z :: v)) (q' := fun j => q (j ++ z :: v)) transfer exit
  rw [decompose,decompose,e₁,e₂,signed_right_add,signed_left_add]
  dsimp only [core]
  rw [e₃,left w (List.prefix_refl _),right v (List.suffix_refl _),
    transfer t (List.prefix_refl _),exit t (List.suffix_refl _)]
  ring


/-- Moving one letter through the middle convolution exposes a difference
of two consecutive suffix coefficients. -/
theorem signed_cons (p q : Series E) (x : Word E) (a : E) :
    signed p q (a :: x) =
      (p [] : ℤ) * ((q x : ℤ) - q (a :: x)) + signed (shift a p) q x := by
  have e : (letters ⋆ q) (a :: x) = q x := by
    rw [conv_cons,show shift a letters = epsilon from rfl,epsilon_conv]
    simp [letters]
  unfold signed
  rw [conv_assoc,conv_assoc,conv_cons,e,conv_cons p q]
  simp only [Int.natCast_add,Int.natCast_mul]
  ring

/-- Evaluation of a finite signed combination of prefix lengths.
Its argument is a function of the length of the prescribed route q. -/
abbrev Response := (ℕ → ℤ) →+ ℤ

def gate (k n : ℕ) : ℤ := if k < n then 1 else 0

def advance (F : Response) : Response where
  toFun f := F fun n => if n = 0 then 0 else f (n-1)
  map_zero' := by simp; exact map_zero F
  map_add' f g := by
    rw [← map_add]
    apply congrArg F
    funext n
    by_cases h : n = 0 <;> simp [h]

theorem advance_one (F : Response) :
    advance F (fun _ => 1) = F (gate 0) := by
  apply congrArg F
  funext n
  cases n <;> simp [gate]

theorem advance_gate (F : Response) (k : ℕ) : advance F (gate k) = F (gate (k+1)) := by
  apply congrArg F
  funext n
  cases n <;> simp [gate]

open Transfer

theorem cuts_nil (F : Response) (G : ℕ → ℕ) (gamma : ℕ) :
    F (cuts G gamma 0) = F (fun _ => 1) * G 0 - F (gate 0) * G 0 +
      F (gate 0) * gamma := by
  have e : cuts G gamma 0 =
      (G 0 : ℤ) • ((fun _ : ℕ => (1 : ℤ)) - gate 0) + (gamma : ℤ) • gate 0 := by
    funext n
    cases n <;> simp [cuts_eq,gate]
  rw [e,map_add,map_zsmul,map_zsmul,map_sub]
  simp only [zsmul_eq_mul,Int.cast_id]
  ring

theorem cuts_cons (F : Response) (G : ℕ → ℕ) (gamma k : ℕ) :
    F (cuts G gamma (k+1)) =
      (F (fun _ => 1) - F (gate 0)) * G (k+1) + advance F (cuts G gamma k) := by
  have e : cuts G gamma (k+1) =
      (G (k+1) : ℤ) • ((fun _ : ℕ => (1 : ℤ)) - gate 0) +
      (fun n => if n = 0 then (0 : ℤ) else cuts G gamma k (n-1)) := by
    funext n
    cases n <;> simp [cuts_eq,gate]
  rw [e,map_add,map_zsmul,map_sub]
  rw [zsmul_eq_mul,Int.cast_id,mul_comm]
  rfl

/-- The signed coefficient evaluates a single response at the telescoped
cut function. Only prefix values on the actual middle word are needed. -/
theorem accumulate (F : Response) (p q : Series E) (G : ℕ → ℕ) (gamma : ℕ) (t : Word E)
    (hp : ∀ i, i <+: t → (p i : ℤ) = F (gate i.length))
    (hq : ∀ j, j <:+ t → q j = G j.length) :
    F (fun _ => 1) * (q t : ℤ) + signed p q t + (p t : ℤ) * gamma =
      F (cuts G gamma t.length) := by
  induction t generalizing F p with
  | nil =>
    simp only [signed,conv_nil,letters,Nat.mul_zero,Nat.zero_mul,Int.natCast_zero,
      Int.natCast_mul,hp [] List.nil_prefix,hq [] (List.suffix_refl _),List.length_nil,cuts_nil]
    ring
  | cons a t ih =>
    have h : ∀ i, i <+: t → (shift a p i : ℤ) = advance F (gate i.length) := by
      intro i hi
      obtain ⟨z,e⟩ := hi
      rw [shift,hp _ ⟨z,by rw [List.cons_append,e]⟩,List.length_cons,advance_gate]
    have recu := ih (advance F) (shift a p) h
      (fun j hj => hq j (hj.trans (List.suffix_cons _ _)))
    rw [advance_one] at recu
    rw [signed_cons,List.length_cons,cuts_cons,← recu]
    rw [hp [] List.nil_prefix,hq (a::t) (List.suffix_refl _)]
    simp only [List.length_cons,List.length_nil,shift]
    ring

/-- The attachment formula including any corrections spanning the two
edges. If these terms are absent, the outside summands vanish. -/
theorem attach (p q : Series E) (w : Word E) (y : E) (t : Word E) (z : E) (v : Word E)
    (F : Response) (G : ℕ → ℕ)
    (master : (p w : ℤ) = F (fun _ => 1))
    (prefixes : ∀ i, i <+: t → (p (w ++ y :: i) : ℤ) = F (gate i.length))
    (suffixes : ∀ j, j <:+ t → q (j ++ z :: v) = G j.length) :
    signed p q (w ++ y :: (t ++ z :: v)) =
      signed p (fun i => q (i ++ y :: (t ++ z :: v))) w +
        F (cuts G (q v) t.length) +
        signed (fun j => p (w ++ y :: (t ++ z :: j))) q v := by
  rw [decompose,core,master,accumulate F _ _ G _ t prefixes suffixes]

end CodeCompletion.Lift.Multiple
