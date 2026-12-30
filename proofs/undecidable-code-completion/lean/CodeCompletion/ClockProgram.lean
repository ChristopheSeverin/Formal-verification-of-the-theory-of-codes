module

public import CodeCompletion.ClockMachine

/-! # From a Post-Turing machine with input to masked equations

During the first |w| transitions the left end propagates site indices.
One further transition loads the input, using a local lookup. Thereafter
the machine is simulated on two tracks. There is one bit per possible
token. The rule only encounters vectors with a single set bit.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion.Clock.Post
open Turing

section Encoding
variable {A : Type*}

def code (a : A) : A → ℝ := by
  classical
  exact fun b => if b = a then 1 else 0

theorem binary_code (a : A) : Binary (code a) := by
  intro b
  unfold code
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem code_injective : Function.Injective (code (A := A)) := by
  intro a b h
  simpa [code, eq_comm] using congrFun h a

def decode [Nonempty A] : (A → ℝ) → A := Function.invFun code

@[simp] theorem decode_code [Nonempty A] (a : A) : decode (code a) = a :=
  Function.leftInverse_invFun code_injective _

end Encoding

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- First summand: clock and site counter for loading the input.
Second summand: tape contents and head information for both tracks. -/
abbrev Token (Γ Λ : Type*) (w : List Γ) :=
  (Fin (w.length+1) × Fin (w.length+1)) ⊕ Pair Γ Λ

variable (M : TM0.Machine Γ Λ) (w : List Γ)

def clip (m i : ℕ) : Fin (m+1) := ⟨min i m, by omega⟩

def preparing (t i : ℕ) : Token Γ Λ w :=
  .inl (clip w.length t, clip w.length (min i t))

def number : Token Γ Λ w → ℕ
  | .inl (_, i) => i.val
  | .inr _ => 0

def contents : Token Γ Λ w → Pair Γ Λ
  | .inl _ => (idle, idle)
  | .inr p => p

def update (a b : ℝ) (l c r : Token Γ Λ w) : Token Γ Λ w :=
  match c with
  | .inl (t, i) =>
    if t.val < w.length then
      .inl (clip w.length (t.val + 1),
        if a = 1 then 0 else clip w.length (number w l + 1))
    else
      .inr ((w.getI i.val, if a = 1 then some default else none), idle)
  | .inr p => .inr (foldStep M a b (contents w l) p (contents w r))

def finalToken : Token Γ Λ w → Prop
  | .inl _ => False
  | .inr p => stopped M p.1 ∧ stopped M p.2

/-- The extra constraint on allowed updates can be trivial: a head moving
at unit speed cannot leave a segment before its final time. -/
def rule : Rule (Token Γ Λ w) where
  start := fun _ => code (preparing w 0 0)
  update := fun a b l c r => code (update M w a b (decode l) (decode c) (decode r))
  allowed := fun _ _ _ _ _ => True
  final := fun c => finalToken M w (decode c)

theorem rule_update (a b : ℝ) (l c r : Token Γ Λ w → ℝ) :
    (rule M w).update a b l c r = code (update M w a b (decode l) (decode c) (decode r)) :=
  rfl

theorem run_binary (h t i : ℕ) : Binary ((rule M w).run h t i) := by
  cases t <;> exact binary_code _

theorem prep_step {t : ℕ} (ht : t < w.length) (i : ℕ)
    (b : ℝ) (l r : Token Γ Λ w)
    (hl : i ≠ 0 → l = preparing w t (i-1)) :
    update M w (if i = 0 then 1 else 0) b l (preparing w t i) r =
      preparing w (t+1) i := by
  simp only [preparing, update, clip, min_eq_left (le_of_lt ht), ht, ite_true]
  by_cases e : i = 0
  · subst i
    simp
  · rw [hl e]
    simp only [e, ite_false, zero_ne_one, preparing, number, clip, Sum.inl.injEq,
      Prod.mk.injEq, Fin.ext_iff]
    refine ⟨trivial, ?_⟩
    omega

theorem run_preparing (h t : ℕ) (ht : t ≤ w.length) (i : ℕ) :
    (rule M w).run h t i = code (preparing w t i) := by
  induction t generalizing i with
  | zero => simp [Rule.run, rule, preparing]
  | succ t ih =>
    rw [Rule.run, Rule.next]
    rw [rule_update]
    rw [ih (by omega) i, decode_code]
    apply congrArg code
    apply prep_step M w (by omega)
    intro e
    simp only [boundary, e, ite_false, zero_ne_one, ih (by omega), decode_code]

theorem initial_pair (i : ℕ) :
    (trace M w 0).pair i =
      ((w.getI (min i w.length), if i = 0 then some default else none), idle) := by
  have eq : w.getI (min i w.length) = w.getI i := by
    rcases le_total i w.length with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.getI_eq_default _ h, List.getI_eq_default _ le_rfl]
  have neg : (Tape.mk₁ w).nth (-↑i-1) = default := by
    rw [show -(↑i : ℤ)-1 = Int.negSucc i by omega]
    change (ListBlank.mk ([] : List Γ)).nth i = default
    simp
  have ne : -(↑i : ℤ)-1 ≠ 0 := by omega
  simp [eq, Frame.pair, Frame.read, trace, TM0.init, idle, ne, neg]
  simp [Tape.mk₁, Tape.mk₂]

theorem run_loaded (h i : ℕ) :
    (rule M w).run h (w.length + 1) i = code (.inr ((trace M w 0).pair i)) := by
  rw [Rule.run, Rule.next]
  rw [rule_update]
  rw [run_preparing M w h _ le_rfl i, decode_code, initial_pair]
  simp [preparing, update, clip]


theorem active_step {h i : ℕ} (hi : i < h) (s : Frame Γ Λ)
    (lo : -(h : ℤ) ≤ s.pos) (up : s.pos < h)
    (f : ℕ → Token Γ Λ w → ℝ)
    (e : ∀ j, j < h → f j = code (.inr (s.pair j))) :
    (rule M w).next h f i = code (.inr ((s.tick M).pair i)) := by
  rw [Rule.next]
  rw [rule_update, e i hi, decode_code, ← s.fold_step M hi lo up]
  have hl := e (i-1) (by omega)
  by_cases r : i+1 = h
  · rw [ite_eq_left r]
    by_cases l : i = 0 <;>
      simp only [l, boundary, ite_true, ite_false, zero_ne_one, hl, decode_code,
        update, foldStep, contents]
  · have hr := e (i+1) (by omega)
    rw [ite_eq_right r, hr]
    by_cases l : i = 0 <;>
      simp only [l, boundary, ite_true, ite_false, zero_ne_one, hl, decode_code,
        update, foldStep, contents]

theorem run_active (h t : ℕ) (ht : t < h) (i : ℕ) (hi : i < h) :
    (rule M w).run h (w.length+1+t) i = code (.inr ((trace M w t).pair i)) := by
  induction t generalizing i with
  | zero => exact run_loaded M w h i
  | succ t ih =>
    rw [Nat.add_succ, Rule.run, trace]
    have b := trace_bound M w t
    exact active_step M w hi _ (by omega) (by omega) _ (ih (by omega))

theorem final_iff (h t : ℕ) (ht : t < h) :
    (∀ i, i < h → (rule M w).final ((rule M w).run h (w.length+1+t) i)) ↔
      TM0.step M (trace M w t).cfg = none := by
  let s := trace M w t
  have b : -(t : ℤ) ≤ s.pos ∧ s.pos ≤ t := trace_bound M w t
  have eq (i : ℕ) (hi : i < h) :
      (rule M w).final ((rule M w).run h (w.length+1+t) i) ↔
        stopped M (s.read i) ∧ stopped M (s.read (-↑i-1)) := by
    rw [run_active M w h t ht i hi]
    simp [rule, finalToken, s, Frame.pair]
  constructor
  · intro p
    apply s.stopped_here M
    by_cases he : 0 ≤ s.pos
    · have hq := ((eq s.pos.toNat (by omega)).mp (p _ (by omega))).1
      rwa [Int.toNat_of_nonneg he] at hq
    · have hq := ((eq (-s.pos-1).toNat (by omega)).mp (p _ (by omega))).2
      rwa [show -(↑(-s.pos-1).toNat : ℤ)-1 = s.pos by omega] at hq
  · intro halt i hi
    exact (eq i hi).mpr ⟨s.all_stopped M _ halt, s.all_stopped M _ halt⟩

theorem accepts_iff (h : ℕ) :
    (rule M w).Accepts h ↔
      ∃ t, h = w.length + 2 + t ∧ TM0.step M (trace M w t).cfg = none := by
  constructor
  · rintro ⟨pos, _, _, done⟩
    have long : w.length < h-1 := by
      by_contra! short
      have impossible := done 0 pos
      rw [run_preparing M w h (h-1) short] at impossible
      simp [rule, preparing, finalToken] at impossible
    let t := h - (w.length + 2)
    have ht : h-1 = w.length+1+t := by omega
    rw [ht] at done
    exact ⟨t, by omega, (final_iff M w h t (by omega)).mp done⟩
  · rintro ⟨t, he, stop⟩
    refine ⟨by omega, fun j _ i _ => run_binary M w h j i, fun _ _ _ _ => trivial, ?_⟩
    rw [show h-1 = w.length+1+t by omega]
    exact (final_iff M w h t (by omega)).mpr stop

theorem exists_accepts_iff_halts :
    (∃ h, (rule M w).Accepts h) ↔ SubalgebraFreeness.Machine.Halts M w := by
  rw [halt_iff]
  constructor
  · rintro ⟨h, p⟩
    obtain ⟨t, _, halt⟩ := (accepts_iff M w h).mp p
    exact ⟨t, halt⟩
  · rintro ⟨t, stop⟩
    exact ⟨_, (accepts_iff M w _).mpr ⟨t, rfl, stop⟩⟩

/-- Soundness even on two different finite abelian groups. -/
theorem halts_of_system {I J : Type*} [Fintype I] [AddCommGroup I]
    [Fintype J] [AddCommGroup J] (W : System I J (rule M w)) :
    SubalgebraFreeness.Machine.Halts M w :=
  (exists_accepts_iff_halts M w).mp W.forces_acceptance

/-- A mask solution on equal cycles exists exactly when the machine halts.
In the constructive direction the displayed realization uses the masks
supported at 1 and 1+1. -/
theorem cyclic_iff_halts :
    (∃ (n : ℕ) (_ : NeZero n), Nonempty (System (Fin n) (Fin n) (rule M w))) ↔
      SubalgebraFreeness.Machine.Halts M w :=
  (cyclic_solution_iff _).trans (exists_accepts_iff_halts M w)

end CodeCompletion.Clock.Post
