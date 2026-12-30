module

public import CodeCompletion.ClockLinksPrivate

/-! # Primitive recursive generation of principal panels and exclusions

Each principal row is named by its equation. Its four private positions
carry the code of that equation and the two slot bits. An exclusion is
named by its equation and the two positions of the missing cell.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective.Links.Layout
open Grid Grid.Panels

abbrev Line := List Term
abbrev Pos := ℕ ⊕ (ℕ × Bool × Bool)
abbrev Exclusion := ℕ × Pos × Pos

scoped instance nameCoding : Primcodable Name := inferInstance
scoped instance posEq : DecidableEq Pos := Classical.decEq _
scoped instance exclEq : DecidableEq Exclusion := Classical.decEq _
scoped instance posCoding : Primcodable Pos := inferInstance
scoped instance exclCoding : Primcodable Exclusion := inferInstance

def number (l : Line) := Encodable.encode l
def named (a : Name) : Pos := .inl (Encodable.encode a)

theorem number_inj : Function.Injective number := Encodable.encode_injective
theorem named_inj : Function.Injective named :=
  Sum.inl_injective.comp Encodable.encode_injective

def atTerm (d : Bool) (t : Term) : Pos × Bool := (named (name d t), mode d t)

def slots (l : Line) : List (Pos × Bool) :=
  (Finset.univ : Finset (Bool × Bool)).toList.map fun c => (Sum.inr (number l,c),false)

def principal (d : Bool) (l : Line) : List (Pos × Bool) :=
  ((l.map (atTerm d)) ++ slots l).dedup

def positions (d : Bool) (l : Line) : List Pos := (principal d l).map Prod.fst

def cell (t : Term) := (named (name false t), named (name true t))

def forbidden (l : Line) : List (Pos × Pos) :=
  (positions false l ×ˢ positions true l).filter (fun p => decide (p ∉ l.map cell))

def tests (e : Instructions) : List Exclusion :=
  ((equations e).flatMap fun l => (forbidden l).map fun p => (number l,p)).dedup

variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

theorem member_prim : PrimrecRel (fun a : A => fun l : List A => a ∈ l) := by
  apply ((Primrec.eq (α := A)).exists_mem_list.comp Primrec.snd Primrec.fst).of_eq
  intro p
  simp

theorem dedup_prim [DecidableEq A] : Primrec (@List.dedup A _) := by
  have step : Primrec (fun p : List A × (A × List A) =>
      if p.2.1 ∈ p.2.2 then p.2.2 else p.2.1 :: p.2.2) :=
    Primrec.ite (member_prim.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
      (Primrec.snd.comp .snd)
      (Primrec.list_cons.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
  apply (Primrec.list_foldr .id (.const []) step.to₂).of_eq
  intro a
  induction a with
  | nil => rfl
  | cons a l ih => simp only [id_eq] at ih; simp [List.dedup_cons, ih]

theorem sum_prim {f : A → C} {g : B → C} (hf : Primrec f) (hg : Primrec g) :
    Primrec (Sum.elim f g) := by
  have h : Primrec (fun p : A ⊕ B => (Sum.casesOn p f g : C)) :=
    Primrec.sumCasesOn .id (hf.comp .snd).to₂ (hg.comp .snd).to₂
  exact h.of_eq fun p => by cases p <;> rfl

theorem number_prim : Primrec number := Primrec.encode
theorem named_prim : Primrec named := Primrec.sumInl.comp Primrec.encode

def observedName (d : Bool) (z : Bool × PairName × Bool) : Name :=
  .inl (.inr (if d = z.1 then none else some z.2.1))

theorem observedName_prim (d : Bool) : Primrec (observedName d) :=
  Primrec.sumInl.comp (Primrec.sumInr.comp
    (Primrec.ite (Primrec.eq.comp (.const d) .fst) (.const none)
      (Primrec.option_some.comp (Primrec.fst.comp .snd))))

theorem name_prim (d : Bool) : Primrec (name d) := by
  have h := sum_prim (sum_prim (Primrec.sumInl.comp Primrec.sumInl) (observedName_prim d))
    Primrec.sumInr
  exact h.of_eq fun t => by rcases t with ((b|⟨a,p,s⟩)|x) <;> rfl

theorem mode_prim (d : Bool) : Primrec (mode d) := by
  have h : Primrec (fun z : Bool × PairName × Bool => if d = z.1 then z.2.2 else false) :=
    Primrec.ite (Primrec.eq.comp (.const d) .fst) (Primrec.snd.comp .snd) (.const false)
  have f : Primrec (fun t : Term => Sum.elim
      (Sum.elim (fun _ => false) (fun z => if d = z.1 then z.2.2 else false))
      (fun _ => false) t) :=
    sum_prim (sum_prim (.const false) h) (.const false)
  exact f.of_eq fun t => by rcases t with ((b|⟨a,p,s⟩)|x) <;> rfl

theorem atTerm_prim (d : Bool) : Primrec (atTerm d) :=
  (named_prim.comp (name_prim d)).pair (mode_prim d)

theorem slots_prim : Primrec slots :=
  Primrec.list_map (.const _)
    ((Primrec.sumInr.comp ((number_prim.comp .fst).pair .snd)).pair (.const false)).to₂

theorem principal_prim (d : Bool) : Primrec (principal d) :=
  dedup_prim.comp (Primrec.list_append.comp
    (Primrec.list_map .id ((atTerm_prim d).comp .snd).to₂) slots_prim)

theorem positions_prim (d : Bool) : Primrec (positions d) :=
  Primrec.list_map (principal_prim d) (Primrec.fst.comp .snd).to₂

theorem cell_prim : Primrec cell :=
  (named_prim.comp (name_prim false)).pair (named_prim.comp (name_prim true))

theorem forbidden_prim : Primrec forbidden := by
  let _ : DecidableRel (fun p : Pos × Pos => fun l : List (Pos × Pos) => p ∉ l) :=
    fun _ _ => inferInstance
  have check : PrimrecRel (fun p : Pos × Pos => fun l : List (Pos × Pos) => p ∉ l) :=
    member_prim.not
  exact check.listFilter.comp (product_prim (positions_prim false) (positions_prim true))
    (Primrec.list_map .id (cell_prim.comp .snd).to₂)

theorem tests_prim : Primrec tests := by
  have g : Primrec (fun l : Line => (forbidden l).map (fun p => (number l,p))) :=
    Primrec.list_map forbidden_prim ((number_prim.comp .fst).pair .snd).to₂
  exact dedup_prim.comp (Primrec.list_flatMap Links.equations_prim (g.comp .snd).to₂)


variable {e : Instructions}

def lineId (i : Equation e) := number i.val

def pos : Principal (Equation e) Name → Pos
  | .inl a => named a
  | .inr (i,c) => .inr (lineId i,c)

def pairId (ab : Principal (Equation e) Name × Principal (Equation e) Name) : Pos × Pos :=
  (pos ab.1,pos ab.2)

def testId (z : (scheme e).Test) : Exclusion := (lineId z.1,pairId z.2.val)

theorem line_inj : Function.Injective (lineId (e := e)) :=
  fun _ _ h => Subtype.ext (number_inj h)

theorem pos_inj : Function.Injective (pos (e := e)) := by
  rintro (a|⟨i,c⟩) (b|⟨j,d⟩) <;>
    simp [pos,named,Encodable.encode_injective.eq_iff,line_inj.eq_iff]

theorem pair_inj : Function.Injective (pairId (e := e)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [pairId,pos_inj.eq_iff]

theorem test_inj : Function.Injective (testId (e := e)) := by
  rintro ⟨i,⟨p,hp⟩⟩ ⟨j,⟨q,hq⟩⟩ he
  obtain ⟨eq,r⟩ := Prod.mk.inj he
  obtain rfl := line_inj eq
  obtain rfl := pair_inj r
  rfl

open scoped Classical in
theorem private_mem {I T H : Type} {ts : I → Finset T}
    (A : Exposure ts H) (i j : I) (c : Bool × Bool) :
    Sum.inr (j,c) ∈ A.principal.row i ↔ i = j := by
  simp [Exposure.principal]

theorem mem_principal (d : Bool) (i : Equation e) (p : Pos × Bool) :
    p ∈ principal d i.val ↔
      ∃ a ∈ (exposure e d).principal.row i,
        (pos a,(exposure e d).principal.variant i a) = p := by
  rw [principal,List.mem_dedup,List.mem_append]
  constructor
  · rintro (h|h)
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      have ht' : t ∈ terms e i := List.mem_toFinset.mpr ht
      refine ⟨.inl ((exposure e d).name t),
        ((exposure e d).mem ..).mpr ⟨t,ht',rfl⟩, ?_⟩
      rw [(exposure e d).variant ht']
      rfl
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      exact ⟨.inr (i,c), (private_mem ..).mpr rfl, rfl⟩
  · rintro ⟨(a|⟨j,c⟩),ha,rfl⟩
    · obtain ⟨t,ht,rfl⟩ := ((exposure e d).mem ..).mp ha
      rw [(exposure e d).variant ht]
      exact .inl (List.mem_map.mpr ⟨t,List.mem_toFinset.mp ht,rfl⟩)
    · obtain rfl := (private_mem ..).mp ha
      exact .inr (List.mem_map.mpr ⟨c,by simp,rfl⟩)

theorem mem_positions (d : Bool) (i : Equation e) (p : Pos) :
    p ∈ positions d i.val ↔ ∃ a ∈ (exposure e d).principal.row i, pos a = p := by
  rw [positions,List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (mem_principal d i q).mp hq
    exact ⟨a,ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,(mem_principal d i _).mpr ⟨a,ha,rfl⟩,rfl⟩

open scoped Classical in
theorem forbidden_iff {I T H G : Type} {ts : I → Finset T}
    (S : Scheme ts H G) (i : I) (a : Principal I H) (b : Principal I G) :
    (a,b) ∈ S.forbidden i ↔
      (a ∈ S.left.principal.row i ∧ b ∈ S.right.principal.row i) ∧
        ¬ ∃ t ∈ ts i, S.cell t = (a,b) := by
  simp only [Scheme.forbidden,Finset.mem_sdiff,Finset.mem_product,Finset.mem_image]

theorem mem_cell (i : Equation e) (a b : Principal (Equation e) Name) :
    (pos a,pos b) ∈ i.val.map cell ↔ ∃ t ∈ terms e i, (scheme e).cell t = (a,b) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨t,ht,eq⟩
    exact ⟨t,List.mem_toFinset.mpr ht,pair_inj eq⟩
  · rintro ⟨t,ht,eq⟩
    exact ⟨t,List.mem_toFinset.mp ht,congrArg pairId eq⟩

theorem mem_forbidden (i : Equation e) (p : Pos × Pos) :
    p ∈ forbidden i.val ↔ ∃ a ∈ (scheme e).forbidden i, pairId a = p := by
  obtain ⟨x,y⟩ := p
  rw [forbidden,List.mem_filter,List.mem_product,decide_eq_true_eq,
    mem_positions false i,mem_positions true i]
  constructor
  · rintro ⟨⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,h⟩
    exact ⟨(a,b),(forbidden_iff _ _ _ _).mpr
      ⟨⟨ha,hb⟩,mt (mem_cell i a b).mpr h⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,h,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨⟨ha,hb⟩,hmiss⟩ := (forbidden_iff _ _ _ _).mp h
    exact ⟨⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,mt (mem_cell i a b).mp hmiss⟩

theorem mem_tests (e : Instructions) (p : Exclusion) :
    p ∈ tests e ↔ ∃ z : (scheme e).Test, testId z = p := by
  rw [tests,List.mem_dedup,List.mem_flatMap]
  constructor
  · rintro ⟨l,hl,h⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨q,hq,rfl⟩ := (mem_forbidden (e := e) ⟨l,hl⟩ a).mp ha
    exact ⟨⟨⟨l,hl⟩,⟨q,hq⟩⟩,rfl⟩
  · rintro ⟨⟨i,⟨p,hp⟩⟩,rfl⟩
    exact ⟨i.val,i.property,List.mem_map.mpr
      ⟨_,(mem_forbidden i _).mpr ⟨p,hp,rfl⟩,rfl⟩⟩

end CodeCompletion.Clock.Post.Effective.Links.Layout
