module

public import CodeCompletion.ClockLayout

/-! # Effective rows, signals, variants and pins for the entire panel

An incidence is a triple of the row name, the signal name and its variant.
The two directions share row names and have independent incidence lists.
The lists of rows include rows whose equations have no ordinary terms.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective.Links.Layout
open Grid Grid.Panels

abbrev Row := ℕ ⊕ Exclusion
abbrev Sig := Pos ⊕ (Exclusion × Bool)
abbrev Entry := Row × Sig × Bool
abbrev Panel := List Row × List Entry × List Entry × List Sig × List Sig × List (Sig × Sig)

scoped instance rowCoding : Primcodable Row := inferInstance
scoped instance sigCoding : Primcodable Sig := inferInstance
scoped instance entryCoding : Primcodable Entry := inferInstance
scoped instance rowEq : DecidableEq Row := Classical.decEq _
scoped instance sigEq : DecidableEq Sig := Classical.decEq _
scoped instance entryEq : DecidableEq Entry := Classical.decEq _

def indices (e : Instructions) : List Row :=
  (tagged ((equations e).map number) (tests e)).dedup

def principalEntries (d : Bool) (l : Line) : List Entry :=
  (principal d l).map fun p => (.inl (number l), .inl p.1, p.2)

def endPos (d : Bool) (z : Exclusion) : Pos := if d then z.2.2 else z.2.1

def privateSig (b : Bool) (z : Exclusion) : Sig := .inr (z,b)

def auxEntries (d : Bool) (z : Exclusion) : List Entry :=
  [(.inr z,.inl (endPos d z),false),
   (.inr z,privateSig false z,false),
   (.inr z,privateSig true z,false)]

def entries (d : Bool) (e : Instructions) : List Entry :=
  (((equations e).flatMap (principalEntries d)) ++
    ((tests e).flatMap (auxEntries d))).dedup

def signals (d : Bool) (e : Instructions) : List Sig :=
  ((entries d e).map (fun p => p.2.1)).dedup

def markSig (b : Bool) : Sig := .inl (named (.inl (.inl b)))

/-- The only rigid names are the irrelevant marker and the auxiliary
test signals at variant true in the signal name. Their exposure mode
is always false. -/
def rigids (d : Bool) (e : Instructions) : List Sig :=
  markSig (!d) :: (tests e).map (privateSig true)

def origins (e : Instructions) : List (Sig × Sig) :=
  [(markSig false,markSig false), (markSig true,markSig true)] ++
    (tests e).map fun z => (privateSig true z,privateSig true z)

def panel (e : Instructions) : Panel :=
  (indices e,entries false e,entries true e,rigids false e,rigids true e,origins e)

theorem indices_prim : Primrec indices :=
  dedup_prim.comp (tagged_prim
    (Primrec.list_map Links.equations_prim (number_prim.comp .snd).to₂) tests_prim)

theorem principalEntries_prim (d : Bool) : Primrec (principalEntries d) :=
  Primrec.list_map (principal_prim d)
    ((Primrec.sumInl.comp (number_prim.comp .fst)).pair
      ((Primrec.sumInl.comp (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd))).to₂

theorem endPos_prim (d : Bool) : Primrec (endPos d) := by
  cases d
  · exact Primrec.fst.comp .snd
  · exact Primrec.snd.comp .snd

theorem privateSig_prim (b : Bool) : Primrec (privateSig b) :=
  Primrec.sumInr.comp (Primrec.id.pair (.const b))

theorem auxEntries_prim (d : Bool) : Primrec (auxEntries d) := by
  have lift {f : Exclusion → Sig} (h : Primrec f) :
      Primrec (fun z : Exclusion => ((.inr z, f z, false) : Entry)) :=
    Primrec.sumInr.pair (h.pair (.const false))
  exact Primrec.list_cons.comp (lift (Primrec.sumInl.comp (endPos_prim d)))
    (Primrec.list_cons.comp (lift (privateSig_prim false))
      (Primrec.list_cons.comp (lift (privateSig_prim true)) (.const [])))

theorem entries_prim (d : Bool) : Primrec (entries d) :=
  dedup_prim.comp (Primrec.list_append.comp
    (Primrec.list_flatMap Links.equations_prim ((principalEntries_prim d).comp .snd).to₂)
    (Primrec.list_flatMap tests_prim ((auxEntries_prim d).comp .snd).to₂))

theorem signals_prim (d : Bool) : Primrec (signals d) :=
  dedup_prim.comp (Primrec.list_map (entries_prim d)
    (Primrec.fst.comp (Primrec.snd.comp .snd)).to₂)

theorem rigids_prim (d : Bool) : Primrec (rigids d) :=
  Primrec.list_cons.comp (.const _)
    (Primrec.list_map tests_prim ((privateSig_prim true).comp .snd).to₂)

theorem origins_prim : Primrec origins :=
  Primrec.list_append.comp (.const _)
    (Primrec.list_map tests_prim
      (((privateSig_prim true).pair (privateSig_prim true)).comp .snd).to₂)

theorem panel_prim : Primrec panel :=
  indices_prim.pair ((entries_prim false).pair ((entries_prim true).pair
    ((rigids_prim false).pair ((rigids_prim true).pair origins_prim))))

theorem compiled_panel_prim : Primrec (fun m => panel (instructions m)) :=
  panel_prim.comp instructions_prim

variable {e : Instructions}
abbrev RowAt (e : Instructions) := Equation e ⊕ (scheme e).Test
abbrev SigAt (e : Instructions) := Signal (Principal (Equation e) Name) (scheme e).Test

def rowId : RowAt e → Row
  | .inl i => .inl (lineId i)
  | .inr z => .inr (testId z)

def sigId : SigAt e → Sig
  | .inl a => .inl (pos a)
  | .inr (z,b) => privateSig b (testId z)

theorem row_inj : Function.Injective (rowId (e := e)) := by
  rintro (i|z) (j|w) <;> simp [rowId,line_inj.eq_iff,test_inj.eq_iff]

theorem sig_inj : Function.Injective (sigId (e := e)) := by
  rintro (i|⟨z,b⟩) (j|⟨w,c⟩) <;> simp [sigId,privateSig,pos_inj.eq_iff,test_inj.eq_iff]

def endAt (d : Bool) (z : (scheme e).Test) :=
  if d then (scheme e).snd z else (scheme e).fst z

def side (d : Bool) (e : Instructions) : Axis (RowAt e) (SigAt e) :=
  Panels.axis (exposure e d).principal (endAt d)

theorem side_left (e : Instructions) : side false e = (scheme e).leftAxis := rfl
theorem side_right (e : Instructions) : side true e = (scheme e).rightAxis := rfl

theorem pos_end (d : Bool) (z : (scheme e).Test) :
    pos (endAt d z) = endPos d (testId z) := by cases d <;> rfl

theorem mem_indices (e : Instructions) (r : Row) :
    r ∈ indices e ↔ ∃ i : RowAt e, rowId i = r := by
  rw [indices,List.mem_dedup,tagged,List.mem_append]
  constructor
  · rintro (h|h)
    · obtain ⟨_,hm,rfl⟩ := List.mem_map.mp h
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
      exact ⟨.inl ⟨l,hl⟩,rfl⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      obtain ⟨q,rfl⟩ := (mem_tests e z).mp hz
      exact ⟨.inr q,rfl⟩
  · rintro ⟨(i|z),rfl⟩
    · exact .inl (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,i.property,rfl⟩,rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨_,(mem_tests e _).mpr ⟨z,rfl⟩,rfl⟩)


def atSignal (d : Bool) (i : RowAt e) (a : SigAt e) : Entry :=
  (rowId i, sigId a, (side d e).variant i a)

theorem principal_entries_iff (d : Bool) (i : Equation e) (p : Entry) :
    p ∈ principalEntries d i.val ↔
      ∃ a ∈ (side d e).row (.inl i), atSignal d (.inl i) a = p := by
  rw [principalEntries,List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (mem_principal d i q).mp hq
    exact ⟨.inl a, Finset.mem_map.mpr ⟨a,ha,rfl⟩,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    exact ⟨_, (mem_principal d i _).mpr ⟨b,hb,rfl⟩,rfl⟩

theorem aux_entries_iff (d : Bool) (z : (scheme e).Test) (p : Entry) :
    p ∈ auxEntries d (testId z) ↔
      ∃ a ∈ (side d e).row (.inr z), atSignal d (.inr z) a = p := by
  simp only [auxEntries,List.mem_cons,List.not_mem_nil,or_false,← pos_end]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨.inl (endAt d z),by simp [side,Panels.axis],rfl⟩
    · exact ⟨.inr (z,false),by simp [side,Panels.axis],rfl⟩
    · exact ⟨.inr (z,true),by simp [side,Panels.axis],rfl⟩
  · rintro ⟨a,ha,rfl⟩
    simp only [side,Panels.axis,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem mem_entries (d : Bool) (e : Instructions) (p : Entry) :
    p ∈ entries d e ↔ ∃ i : RowAt e, ∃ a ∈ (side d e).row i, atSignal d i a = p := by
  rw [entries,List.mem_dedup,List.mem_append,List.mem_flatMap,List.mem_flatMap]
  constructor
  · rintro (⟨l,hl,h⟩|⟨z,hz,h⟩)
    · exact ⟨.inl ⟨l,hl⟩, (principal_entries_iff (e := e) d ⟨l,hl⟩ p).mp h⟩
    · obtain ⟨w,rfl⟩ := (mem_tests e z).mp hz
      exact ⟨.inr w,(aux_entries_iff d w p).mp h⟩
  · rintro ⟨(i|z),h⟩
    · exact .inl ⟨_,i.property,(principal_entries_iff d i p).mpr h⟩
    · exact .inr ⟨_,(mem_tests e _).mpr ⟨z,rfl⟩,(aux_entries_iff d z p).mpr h⟩

theorem incidence (d : Bool) (i : RowAt e) (a : SigAt e) (b : Bool) :
    (rowId i,sigId a,b) ∈ entries d e ↔ a ∈ (side d e).row i ∧ (side d e).variant i a = b := by
  rw [mem_entries]
  constructor
  · rintro ⟨j,s,hs,h⟩
    simp only [atSignal,Prod.mk.injEq,row_inj.eq_iff,sig_inj.eq_iff] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨hs,rfl⟩
  · rintro ⟨ha,rfl⟩
    exact ⟨i,a,ha,rfl⟩

theorem mem_signals (d : Bool) (e : Instructions) (p : Sig) :
    p ∈ signals d e ↔ ∃ i : RowAt e, ∃ a ∈ (side d e).row i, sigId a = p := by
  rw [signals,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨i,a,ha,rfl⟩ := (mem_entries d e q).mp hq
    exact ⟨i,a,ha,rfl⟩
  · rintro ⟨i,a,ha,rfl⟩
    exact ⟨_,(mem_entries d e _).mpr ⟨i,a,ha,rfl⟩,rfl⟩

theorem mem_rigids (d : Bool) (e : Instructions) (p : Sig) :
    p ∈ rigids d e ↔ ∃ a : SigAt e, (side d e).rigid a ∧ sigId a = p := by
  rw [rigids,List.mem_cons,List.mem_map]
  constructor
  · rintro (rfl|⟨z,hz,rfl⟩)
    · exact ⟨.inl (.inl (.inl (.inl (!d)))),by change d ≠ !d; cases d <;> decide,rfl⟩
    · obtain ⟨w,rfl⟩ := (mem_tests e z).mp hz
      exact ⟨.inr (w,true),rfl,rfl⟩
  · rintro ⟨(a|⟨z,b⟩),h,rfl⟩
    · rcases a with ((b|c)|p)|r
      · change d ≠ b at h
        have e : b = !d := by cases b <;> cases d <;> simp_all
        subst b
        exact .inl rfl
      all_goals exact False.elim h
    · change b = true at h
      subst b
      exact .inr ⟨_,(mem_tests e _).mpr ⟨z,rfl⟩,rfl⟩

theorem mem_origins (e : Instructions) (p : Sig × Sig) :
    p ∈ origins e ↔ ∃ a b, (scheme e).prescribed required a b ∧ (sigId a,sigId b) = p := by
  simp only [origins,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map]
  constructor
  · rintro ((rfl|rfl)|⟨z,hz,rfl⟩)
    · exact ⟨.inl (.inl (.inl (.inl false))),.inl (.inl (.inl (.inl false))),
        ⟨false,rfl,rfl⟩,rfl⟩
    · exact ⟨.inl (.inl (.inl (.inl true))),.inl (.inl (.inl (.inl true))),
        ⟨true,rfl,rfl⟩,rfl⟩
    · obtain ⟨w,rfl⟩ := (mem_tests e z).mp hz
      exact ⟨.inr (w,true),.inr (w,true),rfl,rfl⟩
  · rintro ⟨(a|⟨z,(_|_)⟩),(b|⟨w,(_|_)⟩),h,rfl⟩
    · rcases a with a|a <;> rcases b with b|b
      · obtain ⟨d,rfl,rfl⟩ := h
        cases d
        · exact .inl (.inl rfl)
        · exact .inl (.inr rfl)
      all_goals exact False.elim h
    all_goals try exact False.elim h
    change z = w at h
    subst w
    exact .inr ⟨_,(mem_tests e _).mpr ⟨z,rfl⟩,rfl⟩

end CodeCompletion.Clock.Post.Effective.Links.Layout
