module

public import CodeCompletion.ClockEffective
public import Mathlib.Data.List.Nodup

/-! # A primitive recursive compiler to Boolean matrices

The output consists of a list of column names and a list of Boolean rows.
The column names are independent of the input type and keep track of the
three families of arrows indexed by tokens. A presentation theorem states
that every required column occurs exactly once and that the rows are
exactly those of the table, in that column order.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective
open Turing

variable {A B C Γ Λ : Type}

/-- Rename a token, leaving the flag keys and port names unchanged. -/
def rename (f : A → B) : Wire A → Wire B
  | .inl a => .inl a
  | .inr (s,k) => .inr (s, f k)

theorem rename_injective {f : A → B} (h : Function.Injective f) :
    Function.Injective (rename f) := by
  rintro (a|⟨s,k⟩) (b|⟨t,l⟩) <;> simp [rename, h.eq_iff]

def tagged (xs : List A) (ys : List B) : List (A ⊕ B) :=
  xs.map Sum.inl ++ ys.map Sum.inr

theorem tagged_nodup {xs : List A} {ys : List B} (hx : xs.Nodup) (hy : ys.Nodup) :
    (tagged xs ys).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨hx.map Sum.inl_injective, hy.map Sum.inr_injective, ?_⟩
  intro z a b
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp a
  simp at b

def names [Fintype Γ] [Fintype Λ] (w : List Γ) : List (Raw Γ Λ) :=
  let r := List.range (w.length+1)
  tagged (r ×ˢ r) Finset.univ.toList

def columns [Fintype Γ] [Fintype Λ] (w : List Γ) : List (Wire (Raw Γ Λ)) :=
  tagged Finset.univ.toList (Finset.univ.toList ×ˢ names w)

def candidates [Fintype Γ] [Fintype Λ] (w : List Γ) : List (Draft Γ Λ) :=
  let r := names (Λ := Λ) w
  Finset.univ.toList ×ˢ (r ×ˢ (r ×ˢ (r ×ˢ r)))

def portAt (p : Draft Γ Λ) : Port → Raw Γ Λ
  | .prev => p.2.1
  | .here => p.2.2.1
  | .succ => p.2.2.2.1
  | .future => p.2.2.2.2

def read [DecidableEq Γ] [DecidableEq Λ] (p : Draft Γ Λ) (c : Wire (Raw Γ Λ)) : Bool :=
  Sum.casesOn c (fun f => p.1 f) (fun sk => decide (portAt p sk.1 = sk.2))

abbrev Description := List (Wire ℕ) × List (List Bool)

def Presents (d : Description) (T : Finset (Wire A → Bool)) (f : A → ℕ) : Prop :=
  Function.Injective f ∧ ∃ c : List (Wire A), c.Nodup ∧ (∀ a, a ∈ c) ∧
    d.1 = c.map (rename f) ∧ ∀ l, l ∈ d.2 ↔ ∃ b ∈ T, c.map b = l

section Enumeration
variable [Fintype Γ] [Fintype Λ] (w : List Γ)

theorem mem_names (a : Raw Γ Λ) : a ∈ names w ↔ ∃ k : Token Γ Λ w, name k = a := by
  rcases a with ⟨i,j⟩|p
  · simp only [names, tagged, List.mem_append, List.mem_map, Sum.inl.injEq,
      reduceCtorEq, and_false, exists_false, or_false, exists_eq_right, List.mem_product,
      List.mem_range]
    constructor
    · rintro ⟨hi,hj⟩
      exact ⟨.inl (⟨i,hi⟩,⟨j,hj⟩),rfl⟩
    · rintro ⟨(⟨t,s⟩|q),e⟩
      · cases e
        exact ⟨t.isLt, s.isLt⟩
      · cases e
  · exact iff_of_true (by simp [names, tagged]) ⟨.inr p, rfl⟩

theorem columns_nodup : (columns (Λ := Λ) w).Nodup := by
  apply tagged_nodup (Finset.nodup_toList _)
  apply List.Nodup.product (Finset.nodup_toList _)
  exact tagged_nodup (List.nodup_range.product List.nodup_range) (Finset.nodup_toList _)

theorem mem_columns (a : Wire (Raw Γ Λ)) :
    a ∈ columns w ↔ ∃ c : Wire (Token Γ Λ w), rename name c = a := by
  rcases a with f|⟨s,k⟩
  · exact iff_of_true (by simp [columns, tagged]) ⟨.inl f, rfl⟩
  · simp only [columns, tagged, List.mem_append, List.mem_map, Sum.inr.injEq,
      reduceCtorEq, and_false, exists_false, false_or, exists_eq_right, List.mem_product,
      Finset.mem_toList, Finset.mem_univ, true_and, mem_names]
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨.inr (s,t), rfl⟩
    · rintro ⟨(f|⟨t,l⟩),e⟩
      · cases e
      · exact ⟨l, by cases e; rfl⟩

theorem mem_candidates (d : Draft Γ Λ) :
    d ∈ candidates w ↔ ∃ p : Point (Token Γ Λ w), draft p = d := by
  rcases d with ⟨f,x,y,z,r⟩
  simp only [candidates, List.mem_product, Finset.mem_toList, Finset.mem_univ, true_and,
    mem_names]
  constructor
  · rintro ⟨⟨l,rfl⟩,⟨c,rfl⟩,⟨n,rfl⟩,⟨b,rfl⟩⟩
    exact ⟨(f, fun s => match s with
      | .prev => l
      | .here => c
      | .succ => n
      | .future => b), rfl⟩
  · rintro ⟨p,hp⟩
    simp only [draft, Prod.mk.injEq] at hp
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := hp
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩

end Enumeration

theorem pull_list (f : A → B) {l : List B} (h : ∀ b ∈ l, ∃ a, f a = b) :
    ∃ c, List.map f c = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons b l ih =>
    obtain ⟨a,rfl⟩ := h b (by simp)
    obtain ⟨c,rfl⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨a::c, rfl⟩

section Computation
variable [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ]

omit [Fintype Γ] [Fintype Λ] in
theorem read_draft {w : List Γ} (p : Point (Token Γ Λ w)) (c : Wire (Token Γ Λ w)) :
    read (draft p) (rename name c) = observe p c := by
  rcases c with f|⟨s,k⟩
  · rfl
  · cases s <;> simp [read, rename, observe, draft, portAt, name_injective.eq_iff]

variable [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) (w : List Γ)

def selected : List (Draft Γ Λ) :=
  (candidates w).filter fun d => decide (permitted M w d)

theorem mem_selected (d : Draft Γ Λ) :
    d ∈ selected M w ↔ ∃ p : Point (Token Γ Λ w), valid M w p ∧ draft p = d := by
  simp only [selected, List.mem_filter, mem_candidates, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p,rfl⟩,h⟩
    exact ⟨p,(permitted_draft M p).mp h,rfl⟩
  · rintro ⟨p,h,rfl⟩
    exact ⟨⟨p,rfl⟩,(permitted_draft M p).mpr h⟩

variable [Primcodable Γ] [Primcodable Λ]

def report : Description :=
  ((columns (Λ := Λ) w).map (rename Encodable.encode),
    (selected M w).map fun d => (columns w).map (read d))

theorem presents : Presents (report M w) (table M w) (Encodable.encode ∘ name) := by
  have inj := rename_injective (name_injective (w := w) (Λ := Λ))
  obtain ⟨c,hc⟩ := pull_list (rename (name (w := w) (Λ := Λ)))
    (fun z hz => (mem_columns w z).mp hz)
  refine ⟨Encodable.encode_injective.comp name_injective, c,
    List.Nodup.of_map _ (hc.symm ▸ columns_nodup w), ?_, ?_, ?_⟩
  · intro a
    have hm := (mem_columns w _).mpr ⟨a,rfl⟩
    rw [← hc] at hm
    obtain ⟨z,hz,e⟩ := List.mem_map.mp hm
    exact inj e ▸ hz
  · change (columns w).map _ = _
    rw [← hc, List.map_map]
    congr 1
    funext a
    cases a <;> rfl
  · intro l
    change l ∈ List.map _ (selected M w) ↔ _
    rw [List.mem_map]
    have eq (p : Point (Token Γ Λ w)) :
        (columns w).map (read (draft p)) = c.map (observe p) := by
      rw [← hc, List.map_map]
      exact congrArg (fun g => c.map g) (funext (read_draft p))
    constructor
    · rintro ⟨d,hd,rfl⟩
      obtain ⟨p,hp,rfl⟩ := (mem_selected M w d).mp hd
      exact ⟨_, (mem_table M w _).mpr ⟨p,hp,rfl⟩, (eq p).symm⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨p,hp,rfl⟩ := (mem_table M w b).mp hb
      exact ⟨_, (mem_selected M w _).mpr ⟨p,hp,rfl⟩, eq p⟩

end Computation


section Primitive

variable [Primcodable A] [Primcodable B] [Primcodable C]

theorem product_prim {f : C → List A} {g : C → List B} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun c => f c ×ˢ g c) := by
  have h : Primrec (fun ca : C × A => (g ca.1).map (fun b => (ca.2,b))) :=
    Primrec.list_map (hg.comp .fst) ((Primrec.snd.comp .fst).pair .snd).to₂
  exact Primrec.list_flatMap hf h.to₂

theorem tagged_prim {f : C → List A} {g : C → List B} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun c => tagged (f c) (g c)) :=
  Primrec.list_append.comp (Primrec.list_map hf (Primrec.sumInl.comp .snd).to₂)
    (Primrec.list_map hg (Primrec.sumInr.comp .snd).to₂)

theorem rename_prim {f : A → B} (hf : Primrec f) : Primrec (rename f) := by
  have h : Primrec (fun x : Wire A × (Port × A) => (x.2.1, f x.2.2)) :=
    (Primrec.fst.comp .snd).pair (hf.comp (Primrec.snd.comp .snd))
  have g : Primrec (fun x : Wire A => (Sum.casesOn x
      (fun a => (Sum.inl a : Wire B)) (fun sk => .inr (sk.1,f sk.2)) : Wire B)) :=
    Primrec.sumCasesOn .id (Primrec.sumInl.comp .snd).to₂ (Primrec.sumInr.comp h).to₂
  exact g.of_eq fun x => by cases x <;> rfl

variable [Primcodable Γ] [Primcodable Λ]

theorem port_prim : Primrec₂ (portAt (Γ := Γ) (Λ := Λ)) := by
  have q : Primrec (fun x : Draft Γ Λ × Port => x.1.2) := Primrec.snd.comp .fst
  have f (p : Port) : PrimrecPred (fun x : Draft Γ Λ × Port => x.2 = p) :=
    Primrec.eq.comp .snd (.const _)
  exact (Primrec.ite (f .prev) (Primrec.fst.comp q)
    (Primrec.ite (f .here) (Primrec.fst.comp (Primrec.snd.comp q))
      (Primrec.ite (f .succ) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp q)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp q)))))).of_eq
    fun ⟨d,p⟩ => by cases p <;> simp [portAt]

variable [DecidableEq Γ] [DecidableEq Λ]

theorem read_prim : Primrec₂ (read (Γ := Γ) (Λ := Λ)) := by
  have flag := Primrec.dom_finite (fun x : Flags × Flag => x.1 x.2)
  have gflags : Primrec (fun x : (Draft Γ Λ × Wire (Raw Γ Λ)) × Flag => (x.1.1.1,x.2)) :=
    (Primrec.fst.comp (Primrec.fst.comp .fst)).pair .snd
  have f := Primrec.comp flag gflags
  have g : Primrec (fun x : (Draft Γ Λ × Wire (Raw Γ Λ)) × (Port × Raw Γ Λ) =>
      decide (portAt x.1.1 x.2.1 = x.2.2)) :=
    (Primrec.eq.comp (port_prim.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd)).decide
  unfold Primrec₂ read
  exact Primrec.sumCasesOn .snd f.to₂ g.to₂

variable [Fintype Γ] [Fintype Λ]

omit [DecidableEq Γ] [DecidableEq Λ] in
theorem names_prim : Primrec (names (Γ := Γ) (Λ := Λ)) := by
  have h : Primrec (fun w : List Γ => List.range (w.length+1)) :=
    Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length)
  exact tagged_prim (product_prim h h) (.const _)

omit [DecidableEq Γ] [DecidableEq Λ] in
theorem columns_prim : Primrec (columns (Γ := Γ) (Λ := Λ)) :=
  tagged_prim (.const _) (product_prim (.const _) names_prim)

omit [DecidableEq Γ] [DecidableEq Λ] in
theorem candidates_prim : Primrec (candidates (Γ := Γ) (Λ := Λ)) :=
  product_prim (.const _) (product_prim names_prim
    (product_prim names_prim (product_prim names_prim names_prim)))

variable [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)

theorem selected_prim : Primrec (selected M) := by
  have fil : Primrec₂ (fun w p => if permitted M w p then some p else none) :=
    Primrec.ite (permitted_prim M) (Primrec.option_some.comp .snd) (.const none)
  apply (Primrec.listFilterMap candidates_prim fil).of_eq
  intro w
  unfold selected
  induction candidates (Λ := Λ) w with
  | nil => rfl
  | cons p l ih =>
    by_cases h : permitted M w p <;> simp [h,ih]

theorem report_prim : Primrec (fun w => report M w) := by
  have h : Primrec (fun p : List Γ × Draft Γ Λ => (columns p.1).map (read p.2)) :=
    Primrec.list_map (columns_prim.comp .fst)
      (read_prim.comp (Primrec.snd.comp .fst) .snd).to₂
  exact (Primrec.list_map columns_prim
    ((rename_prim Primrec.encode).comp .snd).to₂).pair (Primrec.list_map (selected_prim M) h.to₂)

end Primitive
end CodeCompletion.Clock.Post.Effective
