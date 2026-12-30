module

public import CodeCompletion.ClockProgram

/-! # A finite local alphabet and a truth table for the clock system

Here the local tests use Booleans, natural numbers and the transition
table alone. One-hot tokens supply the bits read by the transfer equations.
There is no need to evaluate the real-vector decoder on malformed inputs.
-/

@[expose] public section
namespace CodeCompletion.Clock.Post
open Turing

inductive Flag
  | u | ux | v | vy | e | ex | ey | l | lx | ly
  deriving DecidableEq

inductive Port
  | prev | here | succ | future
  deriving DecidableEq

instance : Fintype Flag where
  elems := {.u,.ux,.v,.vy,.e,.ex,.ey,.l,.lx,.ly}
  complete x := by cases x <;> simp

instance : Fintype Port where
  elems := {.prev,.here,.succ,.future}
  complete x := by cases x <;> simp

abbrev Point (K : Type*) := (Flag → Bool) × (Port → K)
abbrev Wire (K : Type*) := Flag ⊕ (Port × K)

def observe {K : Type*} [DecidableEq K] (p : Point K) : Wire K → Bool
  | .inl a => p.1 a
  | .inr (s,k) => decide (p.2 s = k)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Boolean implementation of the transition. Boundary inputs are replaced
with the center just as in the definition of the deterministic rule. -/
def discrete (M : TM0.Machine Γ Λ) (w : List Γ)
    (a b : Bool) (x y z : Token Γ Λ w) : Token Γ Λ w :=
  let l := if a then y else x
  let r := if b then y else z
  match y with
  | .inl (t,i) =>
    if t.val < w.length then
      .inl (clip w.length (t.val+1),
        if a then 0 else clip w.length (number w l + 1))
    else .inr ((w.getI i.val, if a then some default else none), idle)
  | .inr c =>
    let p := contents w l
    let q := contents w r
    .inr (combine M (if a then c.2 else p.1) c.1 (if b then idle else q.1),
      combine M (if b then idle else q.2) c.2 (if a then c.1 else p.2))

def endLetter (M : TM0.Machine Γ Λ) (x : Letter Γ Λ) : Bool :=
  match x.2 with
  | none => true
  | some q => (M q x.1).isNone

def endToken (M : TM0.Machine Γ Λ) (w : List Γ) : Token Γ Λ w → Bool
  | .inl _ => false
  | .inr c => endLetter M c.1 && endLetter M c.2

variable (M : TM0.Machine Γ Λ) (w : List Γ)

def valid (p : Point (Token Γ Λ w)) : Prop :=
  (p.1 .u = true → p.1 .e = p.1 .v) ∧ (p.1 .v = true → p.1 .e = p.1 .u) ∧
  (p.1 .ly).toNat + (p.1 .vy).toNat = (p.1 .e).toNat + (p.1 .l).toNat ∧
  (p.1 .lx).toNat + (p.1 .ex).toNat = (p.1 .ux).toNat + (p.1 .l).toNat ∧
  (p.1 .v = true → p.2 .here = preparing w 0 0) ∧
  (p.1 .vy = false → p.2 .future = discrete M w (p.1 .u) (p.1 .ux)
    (p.2 .prev) (p.2 .here) (p.2 .succ)) ∧
  (p.1 .vy = true → endToken M w (p.2 .here) = true)

instance [DecidableEq Γ] [DecidableEq Λ] (p : Point (Token Γ Λ w)) :
    Decidable (valid M w p) := by
  let _ : DecidableEq (Token Γ Λ w) := inferInstance
  unfold valid
  infer_instance

/-- The actual finite truth table on wires. -/
def table [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ] :
    Finset (Wire (Token Γ Λ w) → Bool) :=
  (Finset.univ.filter (valid M w)).image observe

theorem mem_table [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ]
    (b : Wire (Token Γ Λ w) → Bool) :
    b ∈ table M w ↔ ∃ p, valid M w p ∧ observe p = b := by
  simp [table]

noncomputable section

def value (b : Bool) : ℝ := b.toNat

@[simp] theorem value_true : value true = 1 := by simp [value]
@[simp] theorem value_false : value false = 0 := by simp [value]

@[simp] theorem value_eq_one {b : Bool} : value b = 1 ↔ b = true := by cases b <;> simp
@[simp] theorem value_eq_zero {b : Bool} : value b = 0 ↔ b = false := by cases b <;> simp

@[simp] theorem value_eq {a b : Bool} : value a = value b ↔ a = b := by
  cases a <;> cases b <;> simp

theorem value_observe {K : Type*} [DecidableEq K] (p : Point K) (s : Port) (k : K) :
    value (observe p (.inr (s,k))) = code (p.2 s) k := by
  by_cases e : p.2 s = k
  · simp [observe, code, e]
  · simp [observe, code, e, Ne.symm e]

theorem balance (a b c d : Bool) :
    value a - value b = value c - value d ↔ a.toNat + d.toNat = c.toNat + b.toNat := by
  rw [sub_eq_sub_iff_add_eq_add]
  simp [value, ← Nat.cast_add]

theorem discrete_correct (a b : Bool) (x y z : Token Γ Λ w) :
    (rule M w).update (value a) (value b) (boundary (value a) (code y) (code x))
      (code y) (boundary (value b) (code y) (code z)) =
        code (discrete M w a b x y z) := by
  rw [rule_update]
  cases y with
  | inl p =>
    obtain ⟨t,i⟩ := p
    cases a <;> cases b <;> simp [boundary, discrete, update]
  | inr p =>
    cases a <;> cases b <;> simp [boundary, discrete, update, foldStep]

theorem end_correct (c : Token Γ Λ w) :
    (rule M w).final (code c) ↔ endToken M w c := by
  have E (l : Letter Γ Λ) : stopped M l ↔ endLetter M l := by
    cases e : l.2 <;> simp [stopped, endLetter, e]
  cases c <;> simp [rule, finalToken, endToken, E]


variable {I J : Type*} [Fintype I] [AddCommGroup I] [Fintype J] [AddCommGroup J]

/-- Variables of the finite point relation together with the common mask
arrows. The two marker coordinates are independent of the other axis. -/
structure Display (I J : Type*) [Fintype I] [AddCommGroup I] [Fintype J] [AddCommGroup J]
    (M : TM0.Machine Γ Λ) (w : List Γ) where
  X : Masks I
  Y : Masks J
  p : I → J → Point (Token Γ Λ w)
  good : ∀ i j, valid M w (p i j)
  u : I → Bool
  v : J → Bool
  firstU : ∀ i j, (p i j).1 .u = u i
  firstV : ∀ i j, (p i j).1 .v = v j
  hu : ∃ i, u i
  hv : ∃ j, v j
  au : ∀ j, X.Arrow (fun i => value (u i)) (fun i => value ((p i j).1 .ux))
  av : ∀ i, Y.Arrow (fun j => value (v j)) (fun j => value ((p i j).1 .vy))
  ex : ∀ j, X.Arrow (fun i => value ((p i j).1 .e)) (fun i => value ((p i j).1 .ex))
  ey : ∀ i, Y.Arrow (fun j => value ((p i j).1 .e)) (fun j => value ((p i j).1 .ey))
  fixed : ∀ j, X.Arrow (fun i => value ((p i j).1 .ey)) (fun i => value ((p i j).1 .e))
  lx : ∀ j, X.Arrow (fun i => value ((p i j).1 .l)) (fun i => value ((p i j).1 .lx))
  ly : ∀ i, Y.Arrow (fun j => value ((p i j).1 .l)) (fun j => value ((p i j).1 .ly))
  prev : ∀ j k, X.Arrow (fun i => code ((p i j).2 .prev) k) (fun i => code ((p i j).2 .here) k)
  succ : ∀ j k, X.Arrow (fun i => code ((p i j).2 .here) k) (fun i => code ((p i j).2 .succ) k)
  future : ∀ i k, Y.Arrow (fun j => code ((p i j).2 .here) k)
    (fun j => code ((p i j).2 .future) k)

variable {M w}

theorem Display.halts (W : Display I J M w) : SubalgebraFreeness.Machine.Halts M w := by
  obtain ⟨T, ht⟩ := W.X.realize
  obtain ⟨S, hs⟩ := W.Y.realize
  have ux (i : I) (j : J) : value ((W.p i 0).1 .ux) = value ((W.p i j).1 .ux) :=
    congrFun ((ht (W.au 0)).symm.trans (ht (W.au j))) i
  have vy (i : I) (j : J) : value ((W.p 0 j).1 .vy) = value ((W.p i j).1 .vy) :=
    congrFun ((hs (W.av 0)).symm.trans (hs (W.av i))) j
  apply halts_of_system M w (I := I) (J := J)
  refine {
    X := W.X, Y := W.Y
    u := fun i => value (W.u i)
    v := fun j => value (W.v j)
    ux := fun i => value ((W.p i 0).1 .ux)
    vy := fun j => value ((W.p 0 j).1 .vy)
    E := fun i j => value ((W.p i j).1 .e)
    EX := fun i j => value ((W.p i j).1 .ex)
    EY := fun i j => value ((W.p i j).1 .ey)
    L := fun i j => value ((W.p i j).1 .l)
    LX := fun i j => value ((W.p i j).1 .lx)
    LY := fun i j => value ((W.p i j).1 .ly)
    H := fun i j => code ((W.p i j).2 .here)
    P := fun i j => code ((W.p i j).2 .prev)
    N := fun i j => code ((W.p i j).2 .succ)
    F := fun i j => code ((W.p i j).2 .future)
    hu := by simpa using W.hu
    hv := by simpa using W.hv
    au := W.au 0, av := W.av 0
    ex := W.ex, ey := W.ey, fixed := W.fixed, lx := W.lx, ly := W.ly
    prev := W.prev, succ := W.succ, future := W.future
    left := ?_, right := ?_, vertical := ?_, horizontal := ?_
    initial := ?_, step := ?_, terminal := ?_ }
  · intro i h
    funext j
    rw [← W.firstV i, value_eq]
    exact (W.good i j).1 ((W.firstU i j).trans (value_eq_one.mp h))
  · intro j h
    funext i
    rw [← W.firstU i j, value_eq]
    exact (W.good i j).2.1 ((W.firstV i j).trans (value_eq_one.mp h))
  · intro i j
    rw [vy i j, balance]
    exact (W.good i j).2.2.1
  · intro i j
    rw [ux i j, balance]
    exact (W.good i j).2.2.2.1
  · intro i j h
    exact congrArg code ((W.good i j).2.2.2.2.1 ((W.firstV i j).trans (value_eq_one.mp h)))
  · intro i j h
    dsimp only
    rw [vy i j] at h
    rw [ux i j, ← W.firstU i j, discrete_correct]
    exact ⟨trivial, congrArg code ((W.good i j).2.2.2.2.2.1 (value_eq_zero.mp h))⟩
  · intro i j h
    rw [vy i j] at h
    exact (end_correct M w _).mpr ((W.good i j).2.2.2.2.2.2 (value_eq_one.mp h))


namespace Display

open Realization

variable {n : ℕ} [NeZero n] (M : TM0.Machine Γ Λ) (w : List Γ)

def bit (r : ℝ) : Bool := decide (r = 1)

theorem value_bit {r : ℝ} (h : Bit r) : value (bit r) = r := by
  rcases h with e|e <;> simp [e, bit]

@[simp] theorem value_mark (i : Fin n) : value (bit (mark i)) = mark i := value_bit (bmark i)
@[simp] theorem value_diag (i j : Fin n) : value (bit (diag i j)) = diag i j :=
  value_bit (bdiag i j)
@[simp] theorem value_lt (i j : Fin n) : value (bit (lt i j)) = lt i j := value_bit (blt i j)

theorem code_cell (x y : Fin n) :
    code (decode (cell (rule M w) x y)) = cell (rule M w) x y := by
  unfold cell
  cases idx y <;> simp [Rule.run, Rule.next, rule]

def flags (x y : Fin n) : Flag → Bool
  | .u => bit (mark x)
  | .ux => bit (mark (x-1))
  | .v => bit (mark y)
  | .vy => bit (mark (y-1))
  | .e => bit (diag x y)
  | .ex => bit (diag (x-1) y)
  | .ey => bit (diag x (y-1))
  | .l => bit (lt x y)
  | .lx => bit (lt (x-1) y)
  | .ly => bit (lt x (y-1))

def tokens (x y : Fin n) : Port → Token Γ Λ w
  | .prev => decode (cell (rule M w) (x+1) y)
  | .here => decode (cell (rule M w) x y)
  | .succ => decode (cell (rule M w) (x-1) y)
  | .future => decode (cell (rule M w) x (y-1))

def point (x y : Fin n) : Point (Token Γ Λ w) := (flags x y, tokens M w x y)

variable {M w} (a : (rule M w).Accepts n)

include a in
theorem point_valid (x y : Fin n) : valid M w (point M w x y) := by
  let E := system a
  unfold valid
  dsimp only [point, flags, tokens]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [← value_eq, value_diag, value_mark]
    exact congrFun (E.left x (by simpa [E, system, bit] using h)) y
  · intro h
    rw [← value_eq, value_diag, value_mark]
    exact congrFun (E.right y (by simpa [E, system, bit] using h)) x
  · rw [← balance, value_lt, value_lt, value_diag, value_mark]
    exact vertical x y
  · rw [← balance, value_lt, value_lt, value_mark, value_diag]
    exact horizontal x y
  · intro h
    apply code_injective
    rw [code_cell]
    exact E.initial x y (by simpa [E, system, bit] using h)
  · intro h
    have hh : mark (y-1) = 0 := by
      rw [← value_mark, value_eq_zero]
      exact h
    apply code_injective
    rw [← discrete_correct, value_mark, value_mark]
    simp only [code_cell]
    exact (Realization.step a x y hh).2
  · intro h
    rw [← end_correct, code_cell]
    exact E.terminal x y (by simpa [E, system, bit] using h)

/-- The singleton-mask realization is already a solution of the finite
truth table. -/
def ofRun (a : (rule M w).Accepts n) : Display (Fin n) (Fin n) M w where
  X := Masks.singletons 1
  Y := Masks.singletons 1
  p := point M w
  good := point_valid a
  u i := bit (mark i)
  v j := bit (mark j)
  firstU _ _ := rfl
  firstV _ _ := rfl
  hu := ⟨1, by simp [bit, mark]⟩
  hv := ⟨1, by simp [bit, mark]⟩
  au := by
    intro j
    simp only [point, flags, value_mark]
    exact (system a).au
  av := by
    intro i
    simp only [point, flags, value_mark]
    exact (system a).av
  ex := by
    intro j
    simp only [point, flags, value_diag]
    exact (system a).ex j
  ey := by
    intro i
    simp only [point, flags, value_diag]
    exact (system a).ey i
  fixed := by
    intro j
    simp only [point, flags, value_diag]
    exact (system a).fixed j
  lx := by
    intro j
    simp only [point, flags, value_lt]
    exact (system a).lx j
  ly := by
    intro i
    simp only [point, flags, value_lt]
    exact (system a).ly i
  prev := by
    intro j k
    simp only [point, tokens, code_cell]
    exact (system a).prev j k
  succ := by
    intro j k
    simp only [point, tokens, code_cell]
    exact (system a).succ j k
  future := by
    intro i k
    simp only [point, tokens, code_cell]
    exact (system a).future i k

theorem iff_halts (M : TM0.Machine Γ Λ) (w : List Γ) :
    (∃ (n : ℕ) (_ : NeZero n), 2 ≤ n ∧ Nonempty (Display (Fin n) (Fin n) M w)) ↔
      SubalgebraFreeness.Machine.Halts M w := by
  constructor
  · rintro ⟨_, _, _, ⟨D⟩⟩
    exact D.halts
  · intro halt
    obtain ⟨n, ha⟩ := (exists_accepts_iff_halts M w).mpr halt
    obtain ⟨t, he, _⟩ := (accepts_iff M w n).mp ha
    let inst : NeZero n := ⟨ha.1.ne'⟩
    exact ⟨n, inst, by omega, ⟨ofRun ha⟩⟩

end Display
end
end CodeCompletion.Clock.Post
