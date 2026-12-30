module

public import CodeCompletion.ClockTable
public import Mathlib.Computability.Primrec.List

/-! # Finite, input-independent names for table entries

Counters are represented by natural numbers. The bounds of the two counters
are part of the enumeration, so that the type used for effective computation
does not depend on the input word. The machine is fixed throughout.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective
open Turing

variable {Γ Λ : Type}

/-- Fixed ambient space, independent of the input length. -/
abbrev Raw (Γ Λ : Type) := (ℕ × ℕ) ⊕ Pair Γ Λ
abbrev Flags := Flag → Bool
abbrev Draft (Γ Λ : Type) := Flags × Raw Γ Λ × Raw Γ Λ × Raw Γ Λ × Raw Γ Λ

variable {w : List Γ}

def name : Token Γ Λ w → Raw Γ Λ
  | .inl (t,i) => .inl (t.val, i.val)
  | .inr p => .inr p

theorem name_injective : Function.Injective (name (w := w) (Λ := Λ)) := by
  rintro (⟨t,i⟩|p) (⟨u,j⟩|q) <;> simp [name, Fin.ext_iff]

def draft (p : Point (Token Γ Λ w)) : Draft Γ Λ :=
  (p.1, name (p.2 .prev), name (p.2 .here), name (p.2 .succ), name (p.2 .future))

def numberOf (x : Raw Γ Λ) : ℕ := Sum.casesOn x Prod.snd (fun _ => 0)

def finish [Inhabited Λ] (M : TM0.Machine Γ Λ) (x : Raw Γ Λ) : Bool :=
  Sum.casesOn x (fun _ => false) (fun c => endLetter M c.1 && endLetter M c.2)

variable [Inhabited Γ] [Inhabited Λ]

def pairOf (x : Raw Γ Λ) : Pair Γ Λ := Sum.casesOn x (fun _ => (idle,idle)) id

omit [Inhabited Λ] in
theorem pairOf_name (x : Token Γ Λ w) : pairOf (name x) = contents w x := by
  rcases x with ⟨t,i⟩|p <;> rfl

omit [Inhabited Γ] [Inhabited Λ] in
theorem numberOf_name (x : Token Γ Λ w) : numberOf (name x) = number w x := by
  rcases x with ⟨t,i⟩|p <;> rfl

abbrev Request (Γ Λ : Type) :=
  List Γ × (Bool × Bool) × Raw Γ Λ × Raw Γ Λ

def request (w : List Γ) (p : Draft Γ Λ) : Request Γ Λ :=
  (w, (p.1 .u, p.1 .ux),
    if p.1 .u then p.2.2.1 else p.2.1,
    if p.1 .ux then p.2.2.1 else p.2.2.2.1)

def load (s : Request Γ Λ) (ti : ℕ × ℕ) : Raw Γ Λ :=
  if ti.1 < s.1.length then
    .inl (min (ti.1 + 1) s.1.length,
      if s.2.1.1 then 0 else min (numberOf s.2.2.1 + 1) s.1.length)
  else
    .inr ((s.1.getI ti.2, if s.2.1.1 then some default else none), idle)

variable (M : TM0.Machine Γ Λ)

/-- The only transition lookup involving M has fixed finite domain. -/
def active (v : (Bool × Bool) × Pair Γ Λ × Pair Γ Λ × Pair Γ Λ) : Raw Γ Λ :=
  let (ab,p,c,q) := v
  .inr (combine M (if ab.1 then c.2 else p.1) c.1 (if ab.2 then idle else q.1),
    combine M (if ab.2 then idle else q.2) c.2 (if ab.1 then c.1 else p.2))

def transition (s : Request Γ Λ) (x : Raw Γ Λ) : Raw Γ Λ :=
  Sum.casesOn x (load s) fun c => active M (s.2.1, pairOf s.2.2.1, c, pairOf s.2.2.2)

theorem transition_draft (p : Point (Token Γ Λ w)) :
    transition M (request w (draft p)) (draft p).2.2.1 =
      name (discrete M w (p.1 .u) (p.1 .ux) (p.2 .prev) (p.2 .here) (p.2 .succ)) := by
  unfold request draft
  dsimp only
  cases h : p.2 .here with
  | inl v =>
    obtain ⟨t,i⟩ := v
    cases p.1 .u <;> by_cases ht : t.val < w.length <;>
      simp [discrete, name.eq_1, name.eq_2, transition, load, clip, ht, numberOf_name]
  | inr c =>
    cases p.1 .u <;> cases p.1 .ux <;>
      simp [discrete, name.eq_1, name.eq_2, transition, active, pairOf_name]

omit [Inhabited Γ] in
theorem finish_name (x : Token Γ Λ w) : finish M (name x) = endToken M w x := by
  rcases x with ⟨t,i⟩|p <;> rfl

def balanced (f : Flags) : Prop :=
  (f .u = true → f .e = f .v) ∧ (f .v = true → f .e = f .u) ∧
  (f .ly).toNat + (f .vy).toNat = (f .e).toNat + (f .l).toNat ∧
  (f .lx).toNat + (f .ex).toNat = (f .ux).toNat + (f .l).toNat

instance (f : Flags) : Decidable (balanced f) := by unfold balanced; infer_instance

def permitted (w : List Γ) (p : Draft Γ Λ) : Prop :=
  balanced p.1 ∧ (p.1 .v = true → p.2.2.1 = .inl (0,0)) ∧
  (p.1 .vy = false → p.2.2.2.2 = transition M (request w p) p.2.2.1) ∧
  (p.1 .vy = true → finish M p.2.2.1 = true)

instance [DecidableEq Γ] [DecidableEq Λ] (w : List Γ) (p : Draft Γ Λ) :
    Decidable (permitted M w p) := by
  let _ : DecidableEq (Raw Γ Λ) := inferInstance
  unfold permitted
  infer_instance

theorem permitted_draft (p : Point (Token Γ Λ w)) :
    permitted M w (draft p) ↔ valid M w p := by
  have ez : (Sum.inl (0,0) : Raw Γ Λ) = name (preparing w 0 0) := by
    simp [name, preparing, clip]
  rw [permitted, transition_draft, ez]
  simp only [draft, name_injective.eq_iff, finish_name, valid, balanced, and_assoc]


/-- A fixed enumeration of a finite type yields a primitive coding. -/
@[instance_reducible] def finiteCoding (A : Type) [Fintype A] : Primcodable A :=
  Primcodable.ofEquiv _ (Fintype.equivFin A)

scoped instance : Primcodable Flags := finiteCoding _
scoped instance : Primcodable Port := finiteCoding _
scoped instance : Primcodable Flag := finiteCoding _

variable [Primcodable Γ] [Primcodable Λ]

omit [Inhabited Γ] [Inhabited Λ] in
theorem number_prim : Primrec (numberOf (Γ := Γ) (Λ := Λ)) := by
  unfold numberOf
  exact Primrec.sumCasesOn .id (Primrec.snd.comp .snd).to₂ (Primrec.const 0).to₂

omit [Inhabited Λ] in
theorem pair_prim : Primrec (pairOf (Γ := Γ) (Λ := Λ)) := by
  unfold pairOf
  exact Primrec.sumCasesOn .id (Primrec.const _).to₂ Primrec.snd.to₂

omit [Inhabited Γ] [Inhabited Λ] in
theorem request_prim : Primrec₂ (request (Γ := Γ) (Λ := Λ)) := by
  have flag (f : Flag) : Primrec (fun p : List Γ × Draft Γ Λ => p.2.1 f) :=
    (Primrec.dom_finite (fun a : Flags => a f)).comp (Primrec.fst.comp .snd)
  have here : Primrec (fun p : List Γ × Draft Γ Λ => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  have hleft : Primrec (fun p : List Γ × Draft Γ Λ => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  have hright : Primrec (fun p : List Γ × Draft Γ Λ => p.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
  exact Primrec.fst.pair (((flag .u).pair (flag .ux)).pair
    ((Primrec.ite (Primrec.eq.comp (flag .u) (.const true)) here hleft).pair
     (Primrec.ite (Primrec.eq.comp (flag .ux) (.const true)) here hright)))

theorem load_prim : Primrec₂ (load (Γ := Γ) (Λ := Λ)) := by
  have word : Primrec (fun p : Request Γ Λ × (ℕ × ℕ) => p.1.1) :=
    Primrec.fst.comp .fst
  have len := Primrec.list_length.comp word
  have hleft : Primrec (fun p : Request Γ Λ × (ℕ × ℕ) => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
  have flag : Primrec (fun p : Request Γ Λ × (ℕ × ℕ) => p.1.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp .fst))
  have start := Primrec.eq.comp flag (Primrec.const true)
  have t : Primrec (fun p : Request Γ Λ × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp .snd
  exact Primrec.ite (Primrec.nat_lt.comp t len)
    (Primrec.sumInl.comp ((Primrec.nat_min.comp (Primrec.succ.comp t) len).pair
      (Primrec.ite start (.const 0)
        (Primrec.nat_min.comp (Primrec.succ.comp (number_prim.comp hleft)) len))))
    (Primrec.sumInr.comp (((Primrec.list_getI.comp word (Primrec.snd.comp .snd)).pair
      (Primrec.ite start (.const _) (.const _))).pair (.const _)))

variable [Fintype Γ] [Fintype Λ]

omit [Inhabited Γ] in
theorem finish_prim : Primrec (finish M) := by
  unfold finish
  exact Primrec.sumCasesOn .id (Primrec.const false).to₂
    ((Primrec.dom_finite (fun c : Pair Γ Λ => endLetter M c.1 && endLetter M c.2)).comp .snd).to₂

theorem transition_prim : Primrec₂ (transition M) := by
  have base : Primrec (fun p : (Request Γ Λ × Raw Γ Λ) × Pair Γ Λ => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp .fst)
  have hleft := pair_prim.comp (Primrec.fst.comp (Primrec.snd.comp base))
  have hright := pair_prim.comp (Primrec.snd.comp (Primrec.snd.comp base))
  have hb := (Primrec.dom_finite (active M)).comp ((Primrec.fst.comp base).pair
    (hleft.pair (Primrec.snd.pair hright)))
  unfold Primrec₂ transition
  exact Primrec.sumCasesOn .snd (load_prim.comp (Primrec.fst.comp .fst) .snd).to₂ hb.to₂

private theorem implication {A : Type} [Primcodable A] {p q : A → Prop}
    (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred (fun a => p a → q a) :=
  (hp.not.or hq).of_eq fun _ => or_iff_not_imp_left.trans (by simp)

theorem permitted_prim : PrimrecRel (permitted M) := by
  have flags : Primrec (fun p : List Γ × Draft Γ Λ => p.2.1) := Primrec.fst.comp .snd
  have flag (f : Flag) := (Primrec.dom_finite (fun a : Flags => a f)).comp flags
  have here : Primrec (fun p : List Γ × Draft Γ Λ => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  have future : Primrec (fun p : List Γ × Draft Γ Λ => p.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
  have bal : PrimrecPred balanced :=
    Primrec.primrecPred (Primrec.dom_finite (fun f => decide (balanced f)))
  exact (bal.comp flags).and
    ((implication (Primrec.eq.comp (flag .v) (.const true))
      (Primrec.eq.comp here (.const _))).and
      ((implication (Primrec.eq.comp (flag .vy) (.const false))
        (Primrec.eq.comp future ((transition_prim M).comp request_prim here))).and
        (implication (Primrec.eq.comp (flag .vy) (.const true))
          (Primrec.eq.comp ((finish_prim M).comp here) (.const true)))))

end CodeCompletion.Clock.Post.Effective
