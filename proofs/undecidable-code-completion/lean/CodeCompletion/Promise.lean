module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import ThreeWordCodes.Definitions

/-! # The input promise

Lists present finite sets. Repetitions and order have no semantic effect.
The residual invariant generalizes the soundness argument of
`ThreeBinary.Decoding` to arbitrary alphabets. Here we also prove completeness
and computability, since certificates are not supplied with the input.
-/

@[expose] public section

namespace CodeCompletion

abbrev Instance (A : Type) := List (List A)

variable {A : Type}

/-- Unique decipherability of the set presented by the list. -/
def IsCode (X : Instance A) : Prop :=
  InformationTheory.IsUniquelyDecodable {w | w ∈ X}

/-- Maximality is tested against *all* codes on A, including infinite ones. -/
def Completable (X : Instance A) : Prop :=
  ∃ M : Finset (List A), (∀ w ∈ X, w ∈ M) ∧ ThreeWordCodes.IsMaximalCode (M : Set (List A))

theorem Completable.isCode {X : Instance A} (h : Completable X) : IsCode X := by
  obtain ⟨_, hsub, hud, _⟩ := h
  exact fun L K hl hk => hud L K (fun x hx => hsub x (hl x hx)) (fun x hx => hsub x (hk x hx))

namespace Residual

/-- The three residual rules and the two forbidden terminal conditions. -/
structure Closed (X R : List (List A)) : Prop where
  codeNonempty : [] ∉ X
  residualNonempty : [] ∉ R
  disjoint : ∀ w ∈ X, w ∉ R
  base : ∀ u v : (List A), u ∈ X → u ++ v ∈ X → v ≠ [] → v ∈ R
  left : ∀ u v : (List A), u ∈ R → u ++ v ∈ X → v ≠ [] → v ∈ R
  right : ∀ u v : (List A), u ∈ X → u ++ v ∈ R → v ≠ [] → v ∈ R

variable {X R : List (List A)}

/-- No residual can be cancelled by completing the two partial decodings.
One codeword disappears at each step, possibly exchanging the two sides. -/
theorem Closed.no_match (h : Closed X R) (n : ℕ) (L K : List (List A)) (r : (List A))
    (hn : L.length + K.length ≤ n) (hL : ∀ x ∈ L, x ∈ X) (hK : ∀ x ∈ K, x ∈ X)
    (hr : r ∈ R) (e : L.flatten = r ++ K.flatten) : False := by
  induction n generalizing L K r with
  | zero =>
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    exact h.residualNonempty ((List.append_eq_nil_iff.mp e.symm).1 ▸ hr)
  | succ n ih =>
    cases L with
    | nil => exact h.residualNonempty ((List.append_eq_nil_iff.mp e.symm).1 ▸ hr)
    | cons x L =>
      have hx := hL x (.head ..)
      have ht : ∀ y ∈ L, y ∈ X := fun y hy => hL y (.tail _ hy)
      rw [List.length_cons] at hn
      rw [List.flatten_cons] at e
      rcases List.append_eq_append_iff.mp e with ⟨v, rfl, eq⟩ | ⟨v, rfl, eq⟩
      · have hv : v ≠ [] := by
          rintro rfl
          exact h.disjoint _ hx (by simpa using hr)
        exact ih L K v (by omega) ht hK (h.right x v hx hr hv) eq
      · have hv : v ≠ [] := by
          rintro rfl
          exact h.disjoint _ (by simpa using hx) hr
        exact ih K L v (by omega) hK ht (h.left r v hr hx hv) eq

theorem Closed.uniquelyDecodable (h : Closed X R) :
    IsCode X := by
  intro L K hL hK e
  change ∀ w ∈ L, w ∈ X at hL
  change ∀ w ∈ K, w ∈ X at hK
  induction L generalizing K with
  | nil =>
    cases K with
    | nil => rfl
    | cons y K =>
      have hy := hK y (.head ..)
      exact (h.codeNonempty ((List.append_eq_nil_iff.mp e.symm).1 ▸ hy)).elim
  | cons x L ih =>
    have hx := hL x (.head ..)
    have ht : ∀ z ∈ L, z ∈ X := fun z hz => hL z (.tail _ hz)
    cases K with
    | nil => exact (h.codeNonempty ((List.append_eq_nil_iff.mp e).1 ▸ hx)).elim
    | cons y K =>
      have hy := hK y (.head ..)
      have hs : ∀ z ∈ K, z ∈ X := fun z hz => hK z (.tail _ hz)
      simp only [List.flatten_cons] at e
      by_cases hxy : x = y
      · subst y
        exact congrArg (List.cons x) (ih K (List.append_cancel_left e) ht hs)
      rcases List.append_eq_append_iff.mp e with ⟨v, rfl, eq⟩ | ⟨v, rfl, eq⟩
      · have hv : v ≠ [] := by rintro rfl; simp at hxy
        exact (h.no_match _ L K v le_rfl ht hs (h.base x v hx hy hv) eq).elim
      · have hv : v ≠ [] := by rintro rfl; simp at hxy
        exact (h.no_match _ K L v le_rfl hs ht (h.base y v hy hx hv) eq).elim

def Safe (X : Instance A) (v : (List A)) : Prop :=
  ∀ L K : Instance A, (∀ x ∈ L, x ∈ X) → (∀ x ∈ K, x ∈ X) →
    L.flatten ≠ v ++ K.flatten

private theorem extend {x : (List A)} {L : Instance A} (hx : x ∈ X)
    (hl : ∀ w ∈ L, w ∈ X) : ∀ w ∈ x :: L, w ∈ X := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  exacts [hx, hl _ hw]

/-- Every safe suffix may be kept. Only suffixes of input words are needed. -/
theorem exists_closed (hc : IsCode X) : ∃ R, Closed X R := by
  classical
  let R := (X.flatMap List.tails).filter fun v => decide (Safe X v)
  have mem (v : (List A)) : v ∈ R ↔ (∃ x ∈ X, v <:+ x) ∧ Safe X v := by
    simp [R, List.mem_tails]
  refine ⟨R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hn
    have := hc [[]] [] (by simpa using hn) (by simp) rfl
    contradiction
  · exact fun hn => ((mem _).mp hn).2 [] [] (by simp) (by simp) rfl
  · intro w hw hr
    exact ((mem _).mp hr).2 [w] [] (by simpa using hw) (by simp) rfl
  · intro u v hu huv hv
    refine (mem _).mpr ⟨⟨_, huv, List.suffix_append ..⟩, ?_⟩
    intro L K hL hK he
    have h := hc _ _ (extend hu hL) (extend huv hK) (by simp [he])
    exact hv (by simpa using (List.cons.inj h).1.symm)
  · intro u v hu huv _
    refine (mem _).mpr ⟨⟨_, huv, List.suffix_append ..⟩, ?_⟩
    intro L K hL hK he
    exact ((mem _).mp hu).2 _ _ (extend huv hK) hL (by simp [he])
  · intro u v hu huv _
    obtain ⟨⟨w, hw, hs⟩, h⟩ := (mem _).mp huv
    refine (mem _).mpr ⟨⟨w, hw, (List.suffix_append ..).trans hs⟩, ?_⟩
    intro L K hL hK he
    exact h _ _ (extend hu hL) hK (by simp [he])

end Residual

section Effectivity

variable {α β : Type} [Primcodable α] [Primcodable β] [Primcodable A]

theorem re_witness [Inhabited β] {R : α → β → Prop} (h : PrimrecRel R) :
    REPred fun x => ∃ w, R x w := by
  classical
  let f : ℕ → β := fun n => (Encodable.decode n).getD default
  have hf : Primrec f := Primrec.option_getD_default.comp Primrec.decode
  have hp : PrimrecPred (fun z : α × ℕ => R z.1 (f z.2)) := h.comp .fst (hf.comp .snd)
  have hh : Partrec (fun x => Nat.rfind fun n => Part.some (decide (R x (f n)))) :=
    Partrec.rfind hp.decide.to_comp.partrec
  refine hh.dom_re.of_eq fun x => ?_
  refine (Nat.rfind_dom (p := fun n => Part.some (decide (R x (f n))))).trans ?_
  simp
  exact ⟨fun ⟨n, hn⟩ => ⟨_, hn⟩, fun ⟨w, hw⟩ => ⟨Encodable.encode w, by simpa [f] using hw⟩⟩

theorem mem_prim : PrimrecRel fun (x : α) (l : List α) => x ∈ l :=
  Primrec.eq.exists_mem_list.swap.of_eq (by simp [Function.swap])

theorem sub_prim : PrimrecRel fun (l k : List α) => ∀ x ∈ l, x ∈ k :=
  mem_prim.forall_mem_list

theorem bounded {p : α → β → Prop} {l : α → List β} (hl : Primrec l)
    (hp : PrimrecRel p) : PrimrecPred fun x => ∀ y ∈ l x, p x y :=
  hp.swap.forall_mem_list.comp hl .id

theorem noncode_re : REPred fun X : Instance A => ¬ IsCode X := by
  let conflict := fun (X : Instance A) (z : Instance A × Instance A) =>
    (∀ x ∈ z.1, x ∈ X) ∧ (∀ x ∈ z.2, x ∈ X) ∧ z.1.flatten = z.2.flatten ∧ ¬ z.1 = z.2
  have hp : PrimrecRel conflict := by
    have l : Primrec (fun z : Instance A × Instance A × Instance A => z.2.1) :=
      Primrec.fst.comp .snd
    have k : Primrec (fun z : Instance A × Instance A × Instance A => z.2.2) :=
      Primrec.snd.comp .snd
    exact (sub_prim.comp l .fst).and ((sub_prim.comp k .fst).and
      ((Primrec.eq.comp (Primrec.list_flatten.comp l) (Primrec.list_flatten.comp k)).and
        (Primrec.eq.comp l k).not))
  refine (re_witness hp).of_eq fun X => ?_
  simp only [conflict, Prod.exists, IsCode, InformationTheory.IsUniquelyDecodable,
    Set.mem_ofPred_eq, not_forall, exists_prop]

namespace Residual

/-- All the residual tests have the same finite implementation. -/
def Cuts (X Y R : Instance A) : Prop :=
  ∀ u ∈ X, ∀ w ∈ Y, w ≠ u ++ w.drop u.length ∨ w.drop u.length = [] ∨ w.drop u.length ∈ R

omit [Primcodable A] in
theorem cuts_iff (X Y R : Instance A) :
    Cuts X Y R ↔ ∀ u v, u ∈ X → u ++ v ∈ Y → v ≠ [] → v ∈ R := by
  constructor
  · intro h u v hu huv hv
    simpa [List.drop_left, hv] using h u hu _ huv
  · intro h u hu w hw
    by_cases he : w = u ++ w.drop u.length
    · by_cases hn : w.drop u.length = []
      · exact .inr (.inl hn)
      · exact .inr (.inr (h u _ hu (he ▸ hw : u ++ w.drop u.length ∈ Y) hn))
    · exact .inl he

theorem cuts_prim {X Y R : α → Instance A} (hx : Primrec X) (hy : Primrec Y)
    (hr : Primrec R) : PrimrecPred fun a => Cuts (X a) (Y a) (R a) := by
  unfold Cuts
  refine bounded hx ?_
  change PrimrecPred (fun z : α × List A => ∀ w ∈ Y z.1,
    w ≠ z.2 ++ w.drop z.2.length ∨ w.drop z.2.length = [] ∨ w.drop z.2.length ∈ R z.1)
  refine bounded (hy.comp .fst) ?_
  have hu : Primrec (fun z : (α × List A) × List A => z.1.2) := Primrec.snd.comp .fst
  have hw : Primrec (fun z : (α × List A) × List A => z.2) := .snd
  have hd := Primrec.list_drop.comp (Primrec.list_length.comp hu) hw
  exact (Primrec.eq.comp hw (Primrec.list_append.comp hu hd)).not.or
    ((Primrec.eq.comp hd (.const [])).or (mem_prim.comp hd (hr.comp (Primrec.fst.comp .fst))))

theorem closed_prim : PrimrecRel (@Closed A) := by
  have hx : Primrec (fun z : Instance A × Instance A => z.1) := .fst
  have hr : Primrec (fun z : Instance A × Instance A => z.2) := .snd
  have hd : PrimrecPred fun z : Instance A × Instance A => ∀ w ∈ z.1, w ∉ z.2 :=
    bounded hx (mem_prim.comp .snd (hr.comp .fst)).not
  refine ((mem_prim.comp (.const []) hx).not.and ((mem_prim.comp (.const []) hr).not.and
    (hd.and ((cuts_prim hx hx hr).and ((cuts_prim hr hx hr).and
      (cuts_prim hx hr hr)))))).of_eq fun z => ?_
  simp only [cuts_iff]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩, fun h =>
    ⟨h.codeNonempty, h.residualNonempty, h.disjoint, h.base, h.left, h.right⟩⟩

end Residual

/-- Post's theorem applied to finite residual certificates and ambiguous products. -/
theorem code_computable : ComputablePred (@IsCode A) := by
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨?_, noncode_re⟩
  exact (re_witness Residual.closed_prim).of_eq fun _ =>
    ⟨fun ⟨_, h⟩ => h.uniquelyDecodable, Residual.exists_closed⟩

end Effectivity

end CodeCompletion
