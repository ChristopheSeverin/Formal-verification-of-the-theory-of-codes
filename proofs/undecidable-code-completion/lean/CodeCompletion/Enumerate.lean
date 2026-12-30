module

public import CodeCompletion.Replicate
public import CodeCompletion.Compiler
public import Mathlib.Data.List.Sublists

/-! # Enumerating independent copies with finite lists

A row records the names of its signals and their variants. We enumerate
all choices on the active names. The same choice is shared by repeated
occurrences of a name in a given copy of the row.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Grid.Replicate.Enum

variable {I H X Y : Type}

abbrev Rows (X Y : Type) := List (X × List (Y × Bool))

def active (rs : Rows X Y) : List Y := rs.flatMap fun r => r.2.map Prod.fst

variable [DecidableEq Y]

def bit (s : List Y) (y : Y) := decide (y ∈ s)

def duplicate (rs : Rows X Y) : Rows (X × List Y) (Y × Bool) :=
  rs.flatMap fun r => (active rs).sublists'.map fun s =>
    ((r.1,(active rs).filter (bit s)),r.2.map fun t => ((t.1,bit s t.1),t.2))

section Effective

variable [Primcodable X] [Primcodable Y]

omit [DecidableEq Y] in
theorem active_prim : Primrec (@active X Y) := by
  have f : Primrec (fun r : X × List (Y × Bool) => r.2.map Prod.fst) :=
    Primrec.list_map .snd (Primrec.fst.comp .snd).to₂
  exact Primrec.list_flatMap .id (f.comp .snd).to₂

omit [DecidableEq Y] in
theorem subsets_prim : Primrec (@List.sublists' Y) := by
  have step : Primrec (fun p : List Y × (Y × List (List Y)) =>
      p.2.2 ++ p.2.2.map (List.cons p.2.1)) :=
    Primrec.list_append.comp (Primrec.snd.comp .snd)
      (Primrec.list_map (Primrec.snd.comp .snd)
       (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp .fst)) .snd).to₂)
  apply (Primrec.list_foldr .id (.const [[]]) step.to₂).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [id_eq] at ih
    simp [List.sublists'_cons,ih]

theorem bit_prim : Primrec₂ (@bit Y _) := by
  have mem : PrimrecRel (fun s : List Y => fun y => y ∈ s) := by
    apply (Primrec.eq (α := Y)).exists_mem_list.of_eq
    intro p
    simp
  exact mem.decide

theorem dup_prim : Primrec (@duplicate X Y _) := by
  have f : Primrec (fun p : (Rows X Y × (X × List (Y × Bool))) × List Y =>
      ((p.1.2.1, (active p.1.1).filter (bit p.2)),
        p.1.2.2.map fun t => ((t.1,bit p.2 t.1),t.2))) := by
    have mem : PrimrecRel (fun y : Y => fun s : List Y => y ∈ s) := by
      apply ((Primrec.eq (α := Y)).exists_mem_list.comp Primrec.snd Primrec.fst).of_eq
      intro p
      simp
    refine Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp .fst)) ?_) ?_
    · exact mem.listFilter.comp (active_prim.comp (Primrec.fst.comp .fst)) .snd
    · exact Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp .fst))
        (((Primrec.fst.comp .snd).pair
          (bit_prim.comp (Primrec.snd.comp .fst) (Primrec.fst.comp .snd))).pair
          (Primrec.snd.comp .snd)).to₂
  exact Primrec.list_flatMap .id
    (Primrec.list_map (subsets_prim.comp (active_prim.comp .fst)) f.to₂).to₂

end Effective

variable {A : Axis I H} {row : I → X} {signal : H → Y} {rs : Rows X Y}

def Content (A : Axis I H) (signal : H → Y) (i : I) (l : List (Y × Bool)) :=
  ∀ t, t ∈ l ↔ ∃ a ∈ A.row i, (signal a,A.variant i a) = t

structure Presents (A : Axis I H) (row : I → X) (signal : H → Y) (rs : Rows X Y) : Prop where
  rows : Function.Injective row
  names : Function.Injective signal
  all : ∀ i, ∃ l, (row i,l) ∈ rs
  entries : ∀ r ∈ rs, ∃ i, row i = r.1 ∧ Content A signal i r.2

namespace Presents
variable (h : Presents A row signal rs)

include h in
omit [DecidableEq Y] in
theorem active_iff (y : Y) :
    y ∈ active rs ↔ ∃ a : Live A, signal a.val = y := by
  constructor
  · intro hy
    obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp hy
    obtain ⟨i,_,hc⟩ := h.entries r hr
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp ht
    obtain ⟨a,ha,rfl⟩ := (hc t).mp ht
    exact ⟨⟨a,i,ha⟩,eq⟩
  · rintro ⟨⟨a,i,ha⟩,rfl⟩
    obtain ⟨l,hl⟩ := h.all i
    obtain ⟨j,he,hc⟩ := h.entries _ hl
    have := h.rows (show row j = row i from he)
    subst j
    exact List.mem_flatMap.mpr ⟨_,hl, List.mem_map.mpr ⟨_,(hc _).mpr ⟨a,ha,rfl⟩,rfl⟩⟩

def selected (_h : Presents A row signal rs) (c : Live A → Bool) (y : Y) : Bool := by
  classical
  exact decide (∃ a : Live A, signal a.val = y ∧ c a = true)

omit [DecidableEq Y] in
theorem selected_name (c : Live A → Bool) (a : Live A) :
    h.selected c (signal a.val) = c a := by
  have he : (∃ b : Live A, signal b.val = signal a.val ∧ c b = true) ↔ c a = true := by
    constructor
    · rintro ⟨b,hb,hc⟩
      exact (show b = a from Subtype.ext (h.names hb)) ▸ hc
    · exact fun hc => ⟨a,rfl,hc⟩
  simp [selected,he]

def index (h : Presents A row signal rs) (i : I × (Live A → Bool)) :=
  (row i.1,(active rs).filter (h.selected i.2))

def copyName (signal : H → Y) (a : Live A × Bool) := (signal a.1.val,a.2)

omit [DecidableEq Y] in
theorem index_inj : Function.Injective h.index := by
  rintro ⟨i,c⟩ ⟨j,d⟩ eq
  obtain ⟨e,he⟩ := Prod.mk.inj eq
  refine Prod.ext (h.rows e) ?_
  change c = d
  funext a
  have ha := (h.active_iff (signal a.val)).mpr ⟨a,rfl⟩
  have hb := congrArg (fun l => signal a.val ∈ l) he
  simp only [List.mem_filter,ha,true_and,h.selected_name] at hb
  exact Bool.eq_iff_iff.mpr (iff_of_eq hb)

theorem correct :
    Presents (normalized A) h.index (copyName signal) (duplicate rs) := by
  refine ⟨h.index_inj,?_,?_,?_⟩
  · intro a b eq
    exact Prod.ext (Subtype.ext (h.names (congrArg Prod.fst eq))) (congrArg (fun p : Y × Bool => p.2) eq)
  · rintro ⟨i,c⟩
    obtain ⟨l,hl⟩ := h.all i
    let s := (active rs).filter (h.selected c)
    have sub : s ∈ (active rs).sublists' := List.mem_sublists'.mpr List.filter_sublist
    have eq : (active rs).filter (bit s) = s := by
      apply List.filter_congr
      intro y hy
      simp [s,bit,hy]
    refine ⟨l.map (fun t => ((t.1,bit s t.1),t.2)),List.mem_flatMap.mpr ⟨_,hl,List.mem_map.mpr ⟨s,sub,?_⟩⟩⟩
    simp only [eq]
    rfl
  · intro r hr
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hm
    obtain ⟨i,hi,hc⟩ := h.entries p hp
    let c := fun a : Live A => bit s (signal a.val)
    refine ⟨(i,c),Prod.ext hi ?_,?_⟩
    · apply List.filter_congr
      intro y hy
      obtain ⟨a,rfl⟩ := (h.active_iff y).mp hy
      exact h.selected_name c a
    · intro t
      constructor
      · intro ht
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
        obtain ⟨a,ha,rfl⟩ := (hc u).mp hu
        let b : Live A := ⟨a,i,ha⟩
        exact ⟨(b,c b),(mem _ _ _).mpr ⟨(mem_prune A i b).mpr ha,rfl⟩,rfl⟩
      · rintro ⟨⟨a,b⟩,hm,rfl⟩
        obtain ⟨ha,hb⟩ := (mem _ _ _).mp hm
        change c a = b at hb
        subst b
        exact List.mem_map.mpr ⟨_,(hc _).mpr ⟨a.val,(mem_prune A i a).mp ha,rfl⟩,rfl⟩

end Presents

section Incidences
variable [DecidableEq X]

def assemble (index : List X) (entries : List (X × Y × Bool)) : Rows X Y :=
  index.map fun i => (i,(entries.filter fun r => decide (r.1 = i)).map Prod.snd)

omit [DecidableEq Y] in
theorem assemble_prim [Primcodable X] [Primcodable Y] :
    Primrec₂ (@assemble X Y _) := by
  have cmp : PrimrecRel (fun r : X × Y × Bool => fun i : X => r.1 = i) :=
    Primrec.eq.comp (Primrec.fst.comp .fst) .snd
  exact Primrec.list_map .fst (Primrec.snd.pair (Primrec.list_map
    (cmp.listFilter.comp (Primrec.snd.comp .fst) .snd) (Primrec.snd.comp .snd).to₂)).to₂

omit [DecidableEq Y] in
theorem assemble_correct {ix : List X} {es : List (X × Y × Bool)}
    (hi : Function.Injective row) (ha : Function.Injective signal)
    (hx : ∀ x, x ∈ ix ↔ ∃ i, row i = x)
    (he : ∀ p, p ∈ es ↔ ∃ i, ∃ a ∈ A.row i, (row i,signal a,A.variant i a) = p) :
    Presents A row signal (assemble ix es) := by
  refine ⟨hi,ha,fun i => ⟨_,List.mem_map.mpr ⟨_,(hx _).mpr ⟨i,rfl⟩,rfl⟩⟩,?_⟩
  intro r hr
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp hr
  obtain ⟨i,rfl⟩ := (hx x).mp h
  refine ⟨i,rfl,?_⟩
  intro t
  simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨p,⟨hp,eq⟩,rfl⟩
    obtain ⟨j,a,ha,rfl⟩ := (he p).mp hp
    have := hi (show row j = row i from eq)
    subst j
    exact ⟨a,ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,⟨(he _).mpr ⟨i,a,ha,rfl⟩,rfl⟩,rfl⟩

end Incidences
end CodeCompletion.Grid.Replicate.Enum
