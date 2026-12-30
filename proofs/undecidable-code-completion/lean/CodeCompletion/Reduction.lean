module

public import CodeCompletion.Promise
public import SubalgebraFreeness.Reduction

/-! # The reduction and the code promise

The decision procedure may diverge off the promise. In fact, a semidecision
procedure for negative answers on the promise would suffice for the
contradiction. The two directions needed of a word construction are explicit
hypotheses of the reduction theorem.
-/

@[expose] public section

namespace CodeCompletion

open SubalgebraFreeness

/-- A partial algorithm. No termination or correctness outside the promise. -/
def DecidesOnCodes (A : Type) [Primcodable A] : Prop :=
  ∃ d : Instance A →. Bool, Partrec d ∧ ∀ X, IsCode X →
    (true ∈ d X ↔ Completable X) ∧ (false ∈ d X ↔ ¬ Completable X)

/-- The decision problem in the theorem, with an arbitrary effective coding
of the letters. -/
def Statement : Prop :=
  ∀ (A : Type) [Fintype A] [Nontrivial A] [Primcodable A], ¬ DecidesOnCodes A

def RejectsOnCodes (A : Type) [Primcodable A] : Prop :=
  ∃ p : Instance A → Prop, REPred p ∧ ∀ X, IsCode X → (p X ↔ ¬ Completable X)

variable {A : Type} [Primcodable A]

theorem DecidesOnCodes.rejects (h : DecidesOnCodes A) : RejectsOnCodes A := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨fun X => false ∈ d X, ?_, fun X hx => (h X hx).2⟩
  have hb : Partrec (fun z : Instance A × Bool =>
      cond z.2 (Part.none : Part Unit) (Part.some ())) :=
    Partrec.cond Computable.snd Partrec.none (Computable.const ()).partrec
  refine (hd.bind hb.to₂).dom_re.of_eq fun X => ?_
  rw [Part.dom_iff_mem]
  simp only [Part.mem_bind_iff]
  constructor
  · rintro ⟨u, b, hb', e⟩
    cases b
    · exact hb'
    · simp at e
  · exact fun hx => ⟨(), false, hx, Part.mem_some ()⟩

/-- Run the search for an ambiguity in parallel with the purported rejector.
On noncodes the second process is allowed to give a spurious answer. -/
theorem RejectsOnCodes.complement_re (h : RejectsOnCodes A) :
    REPred fun X : Instance A => ¬ Completable X := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨_,hk,e⟩ := Partrec.merge' (noncode_re (A := A)) hp
  refine hk.dom_re.of_eq fun X => (e X).2.trans ?_
  simp [Part.dom_iff_mem, Part.mem_assert_iff]
  by_cases hx : IsCode X
  · simp [hx, h X hx]
  · have hn : ¬ Completable X := fun he => hx he.isCode
    simp [hx, hn]

/-- The same fixed finite-state machine works for every input number. -/
def Halts (m : ℕ) : Prop := Machine.Halts Universal.machine (Universal.input m)

theorem no_negative_search : ¬ REPred fun m => ¬ Halts m := by
  intro h
  apply ComputablePred.halting_problem_not_re 0
  have he : REPred fun c : Nat.Partrec.Code => ¬ Halts (Encodable.encode c) :=
    Partrec.comp h Computable.encode
  exact he.of_eq fun c => by rw [Halts, Universal.halts_iff, Denumerable.ofNat_encode]

/-- This needs no proof that the compiled list is a code on negative inputs. -/
theorem reduction {f : ℕ → Instance A} (hf : Computable f)
    (necessary : ∀ n, Completable (f n) → Halts n)
    (sufficient : ∀ n, Halts n → Completable (f n)) : ¬ RejectsOnCodes A := by
  intro h
  have he : REPred fun m => ¬ Completable (f m) :=
    Partrec.comp h.complement_re hf
  exact no_negative_search (he.of_eq fun m => not_congr ⟨necessary m, sufficient m⟩)

theorem undecidable_of_reduction {f : ℕ → Instance A} (hf : Computable f)
    (necessary : ∀ n, Completable (f n) → Halts n)
    (sufficient : ∀ n, Halts n → Completable (f n)) : ¬ DecidesOnCodes A :=
  fun hd => reduction hf necessary sufficient hd.rejects

end CodeCompletion
