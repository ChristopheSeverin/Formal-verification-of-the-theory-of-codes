module

public import CodeCompletion.GraphView
public import CodeCompletion.EnumeratePanels

/-! # Numbering the live rows and signals of replicated panels

The table of active names supplies all signal identifiers. Filtering that
table for the rigid and pinned names prevents inactive signals from being
reintroduced. Both members of every duplicated signal are retained.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Grid Grid.Replicate Grid.Replicate.Enum
open Clock.Post.Effective Clock.Post.Effective.Links.Layout

namespace Serial

variable {X Y Z : Type} [Primcodable X] [Primcodable Y]

def rowIds (rs : Rows X Y) : List ℕ :=
  (rs.map (fun p => Encodable.encode p.1)).dedup

def sigIds (ys : List Y) : List ℕ :=
  (ys.map Encodable.encode).dedup

def triples (rs : Rows X Y) : List (ℕ × ℕ × Bool) :=
  (rs.flatMap fun p => p.2.map fun t =>
    (Encodable.encode p.1, Encodable.encode t.1,t.2)).dedup

omit [Primcodable Y] in
theorem rows_correct {I H : Type} {A : Axis I H} {r : I → X} {s : H → Y}
    {rs : Rows X Y} (h : Presents A r s rs) (x : ℕ) :
    x ∈ rowIds rs ↔ ∃ i, Encodable.encode (r i) = x := by
  rw [rowIds,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨i,hi,_⟩ := h.entries p hp
    exact ⟨i,congrArg _ hi⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨l,hl⟩ := h.all i
    exact ⟨_,hl,rfl⟩

theorem rowIds_prim : Primrec (@rowIds X Y _) :=
  dedup_prim.comp (Primrec.list_map .id (Primrec.encode.comp (Primrec.fst.comp .snd)).to₂)

theorem sigIds_prim : Primrec (@sigIds Y _) :=
  dedup_prim.comp (Primrec.list_map .id (Primrec.encode.comp .snd).to₂)

theorem triples_prim : Primrec (@triples X Y _ _) := by
  have f : Primrec (fun p : X × List (Y × Bool) =>
      p.2.map fun t => (Encodable.encode p.1, Encodable.encode t.1,t.2)) :=
    Primrec.list_map .snd ((Primrec.encode.comp (Primrec.fst.comp .fst)).pair
      ((Primrec.encode.comp (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd))).to₂
  exact dedup_prim.comp (Primrec.list_flatMap .id (f.comp .snd).to₂)

variable {I H : Type} {A : Axis I H} {r : I → X} {s : H → Y} {rs : Rows X Y}

omit [Primcodable X] [Primcodable Y] in
theorem active_correct (h : Presents A r s rs) (hu : ∀ a, ∃ i, a ∈ A.row i) (y : Y) :
    y ∈ active rs ↔ ∃ a : H, s a = y := by
  rw [h.active_iff]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.val,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a,hu a⟩,rfl⟩

omit [Primcodable X] in
theorem signals_correct (h : Presents A r s rs) (hu : ∀ a, ∃ i, a ∈ A.row i) (x : ℕ) :
    x ∈ sigIds (active rs) ↔ ∃ a, Encodable.encode (s a) = x := by
  simp only [sigIds,List.mem_dedup,List.mem_map,active_correct h hu]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,⟨a,rfl⟩,rfl⟩

theorem triples_correct (h : Presents A r s rs) (p : ℕ × ℕ × Bool) :
    p ∈ triples rs ↔ ∃ i, ∃ a ∈ A.row i,
      (Encodable.encode (r i),Encodable.encode (s a),A.variant i a) = p := by
  rw [triples,List.mem_dedup,List.mem_flatMap]
  constructor
  · rintro ⟨w,hw,hm⟩
    obtain ⟨i,hi,hc⟩ := h.entries w hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    obtain ⟨a,ha,rfl⟩ := (hc t).mp ht
    exact ⟨i,a,ha,by rw [hi]⟩
  · rintro ⟨i,a,ha,rfl⟩
    obtain ⟨l,hl⟩ := h.all i
    obtain ⟨j,hj,hc⟩ := h.entries _ hl
    have := h.rows (show r j = r i from hj)
    subst j
    exact ⟨_,hl,List.mem_map.mpr ⟨_,(hc _).mpr ⟨a,ha,rfl⟩,rfl⟩⟩

variable [DecidableEq Z]

def selected (key : Y → Z) (rs : Rows X Y) (zs : List Z) : List Y :=
  (active rs).filter fun y => decide (key y ∈ zs)

def table (key : Y → Z) (rs : Rows X Y) (zs : List Z) : View :=
  (rowIds rs,sigIds (active rs),triples rs,sigIds (selected key rs zs))

theorem selected_prim [Primcodable Z] {key : Y → Z} (hk : Primrec key) :
    Primrec₂ (@selected X Y Z _ key) := by
  have test : PrimrecRel (fun y : Y => fun zs : List Z => key y ∈ zs) :=
    member_prim.comp (hk.comp .fst) .snd
  exact test.listFilter.comp (active_prim.comp .fst) .snd

theorem table_prim [Primcodable Z] {key : Y → Z} (hk : Primrec key) :
    Primrec₂ (@table X Y Z _ _ _ key) :=
  (rowIds_prim.comp .fst).pair ((sigIds_prim.comp (active_prim.comp .fst)).pair
    ((triples_prim.comp .fst).pair (sigIds_prim.comp ((selected_prim hk).comp .fst .snd))))

def model (h : Presents A r s rs) (hu : ∀ a, ∃ i, a ∈ A.row i)
    {key : Y → Z} {zs : List Z} (hr : ∀ a, A.rigid a ↔ key (s a) ∈ zs) :
    Represents A (table key rs zs) where
  row i := Encodable.encode (r i)
  sig a := Encodable.encode (s a)
  row_inj := Encodable.encode_injective.comp h.rows
  sig_inj := Encodable.encode_injective.comp h.names
  rows := rows_correct h
  signals := signals_correct h hu
  inc := triples_correct h
  rigid x := by
    change x ∈ sigIds (selected key rs zs) ↔ _
    simp only [sigIds,selected,List.mem_dedup,List.mem_map,List.mem_filter,
      decide_eq_true_eq,active_correct h hu]
    constructor
    · rintro ⟨y,⟨⟨a,rfl⟩,ha⟩,rfl⟩
      exact ⟨a,(hr a).mpr ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨_,⟨⟨a,rfl⟩,(hr a).mp ha⟩,rfl⟩

end Serial

open Clock.Post.Effective.Links

def view (d : Bool) (e : Instructions) : View :=
  Serial.table Prod.fst (expanded d e) (rigids d e)

theorem view_prim (d : Bool) : Primrec (view d) :=
  (Serial.table_prim Primrec.fst).comp (expanded_prim d) (rigids_prim d)

def axisView (d : Bool) (e : Instructions) :
    Represents (normalized (side d e)) (view d e) :=
  Serial.model (represents d e) (normalized_used _) (key := Prod.fst) (rigid_iff d e)

def left (e : Instructions) : Represents (A e) (view false e) := axisView false e
def right (e : Instructions) : Represents (B e) (view true e) := axisView true e


namespace Serial

variable {X X' Y Z : Type} [Primcodable Y] [DecidableEq Z]

/-- Only use pairs of signals which survive pruning. The product is
taken after replication, so each surviving pin has four lifts. -/
def pairs (key : Y → Z) (ls : Enum.Rows X Y) (rs : Enum.Rows X' Y)
    (zs : List (Z × Z)) : List (ℕ × ℕ) :=
  (((active ls ×ˢ active rs).filter fun p => decide ((key p.1,key p.2) ∈ zs)).map
    fun p => (Encodable.encode p.1,Encodable.encode p.2)).dedup

theorem pairs_prim [Primcodable X] [Primcodable X'] [Primcodable Z] {key : Y → Z}
    (hk : Primrec key) {W : Type} [Primcodable W]
    {l : W → Enum.Rows X Y} {r : W → Enum.Rows X' Y} {z : W → List (Z × Z)}
    (hl : Primrec l) (hr : Primrec r) (hz : Primrec z) :
    Primrec (fun w => pairs key (l w) (r w) (z w)) := by
  have test : PrimrecRel (fun p : Y × Y => fun zs : List (Z × Z) =>
      (key p.1,key p.2) ∈ zs) :=
    member_prim.comp (((hk.comp .fst).pair (hk.comp .snd)).comp .fst) .snd
  have names : Primrec (fun p : Y × Y => (Encodable.encode p.1,Encodable.encode p.2)) :=
    (Primrec.encode.comp .fst).pair (Primrec.encode.comp .snd)
  exact dedup_prim.comp (Primrec.list_map
    (test.listFilter.comp (product_prim (active_prim.comp hl) (active_prim.comp hr)) hz)
    (names.comp .snd).to₂)

theorem pairs_correct {I J H G : Type} {L : Axis I H} {R : Axis J G}
    {r : I → X} {r' : J → X'} {s : H → Y} {s' : G → Y}
    {ls : Enum.Rows X Y} {rs : Enum.Rows X' Y}
    (hl : Presents L r s ls) (hr : Presents R r' s' rs)
    (hu : ∀ a, ∃ i, a ∈ L.row i) (hv : ∀ b, ∃ j, b ∈ R.row j)
    {key : Y → Z} {zs : List (Z × Z)} {p : H → G → Prop}
    (hp : ∀ a b, p a b ↔ (key (s a),key (s' b)) ∈ zs) (q : ℕ × ℕ) :
    q ∈ pairs key ls rs zs ↔ ∃ a b, p a b ∧ (Encodable.encode (s a),Encodable.encode (s' b)) = q := by
  simp only [pairs,List.mem_dedup,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x,y⟩,⟨hm,hk⟩,rfl⟩
    rw [List.mem_product,active_correct hl hu,active_correct hr hv] at hm
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := hm
    exact ⟨a,b,(hp a b).mpr hk,rfl⟩
  · rintro ⟨a,b,h,rfl⟩
    refine ⟨(s a,s' b),⟨?_,(hp a b).mp h⟩,rfl⟩
    rw [List.mem_product,active_correct hl hu,active_correct hr hv]
    exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩

end Serial

def pins (e : Instructions) : List (ℕ × ℕ) :=
  Serial.pairs Prod.fst (expanded false e) (expanded true e) (origins e)

theorem pins_prim : Primrec pins :=
  Serial.pairs_prim Primrec.fst (expanded_prim false) (expanded_prim true) origins_prim

theorem mem_pins (e : Instructions) (p : ℕ × ℕ) :
    p ∈ pins e ↔ ∃ a b, origin e a b ∧ ((left e).sig a,(right e).sig b) = p :=
  Serial.pairs_correct (represents_left e) (represents_right e) (normalized_used _)
    (normalized_used _) (key := Prod.fst) (pinned_iff e) p

theorem pin_iff (e : Instructions) (a : AxisH e) (b : AxisG e) :
    ((left e).sig a,(right e).sig b) ∈ pins e ↔ origin e a b := by
  rw [mem_pins]
  constructor
  · rintro ⟨x,y,h,eq⟩
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
    exact (left e).sig_inj e₁ ▸ (right e).sig_inj e₂ ▸ h
  · exact fun h => ⟨a,b,h,rfl⟩

theorem compiled_view_prim (d : Bool) : Primrec (fun m => view d (instructions m)) :=
  (view_prim d).comp instructions_prim

theorem compiled_pins_prim : Primrec (fun m => pins (instructions m)) :=
  pins_prim.comp instructions_prim

end CodeCompletion.GraphCode
