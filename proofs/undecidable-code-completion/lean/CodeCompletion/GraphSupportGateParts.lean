module

public import CodeCompletion.GraphSupportGateLabels

/-! # Finite languages on a single transfer

The edge embedding distinguishes the outer alphabet from the gate.
Consequently the word determines its two parts uniquely. The correction
languages can be combined with any other terms disjoint from this family
of words, even if those terms also use the gate with further connectors.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Continuation

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes
open Lift.Cycle.Numbering (Column)

variable {E I H : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}

theorem gateWord_inj {g : Tags A → E} (inj : Function.Injective g) :
    Function.Injective (Function.uncurry (gateWord g)) := by
  let f : Node I (Graph.Copy A) → E := g ∘ rimLetter
  let t : Node I H → E := g ∘ coreLetter
  have hf : Function.Injective f :=
    inj.comp (fun _ _ h => vertexPhase.injective (Sum.inl.inj (Sum.inr.inj h)))
  have ht : Function.Injective t :=
    inj.comp (fun _ _ h => vertexPhase.injective (Sum.inl.inj h))
  have apart (u) : f u ≠ g (transferTag A) := by
    intro e
    have := inj e
    cases this
  rintro ⟨x,y⟩ ⟨z,w⟩ eq
  change x.map f ++ g (transferTag A) :: y.map t =
    z.map f ++ g (transferTag A) :: w.map t at eq
  induction x generalizing z with
  | nil =>
    cases z with
    | nil =>
      exact Prod.ext rfl (List.map_injective_iff.mpr ht (List.cons.inj eq).2)
    | cons u z => exact (apart u (List.cons.inj eq).1.symm).elim
  | cons u x ih =>
    cases z with
    | nil => exact (apart u (List.cons.inj eq).1).elim
    | cons v z =>
      obtain ⟨e,rest⟩ := List.cons.inj eq
      obtain rfl := hf e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ih z rest)
      rfl

variable (R : Represents A v) (d : Bool) (g : Tags A → E)

/-- The retained strict prefixes, with the single continuation at b. -/
def leftPart : Set (Word E) :=
  {z | ∃ u y, retained R d u y ∧
    gateWord g ((R.outer.numbering .outer).arc u .origin 0) y = z}

/-- Exactly the continuations missing at outer delay zero. -/
def rightPart : Set (Word E) :=
  {z | ∃ u w, late u = some w ∧
    gateWord g ((R.outer.numbering .outer).arc u .origin 0) (after R d w) = z}

variable [Fintype (Node I (Graph.Copy A))] (hn : 2 ≤ n) (hr : RigidFirst A)

variable [Fintype (Column (outerOrders A))]

theorem rightPart_eq :
    rightPart R d g = Function.uncurry (gateWord g) ''
      {z | 0 < (table R d hn hr).correctQ z.1 z.2} := by
  ext z
  constructor
  · rintro ⟨u,w,e,rfl⟩
    exact ⟨(_, _),(right_iff R d hn hr u 0 _).mpr ⟨rfl,w,e,rfl⟩,rfl⟩
  · rintro ⟨⟨x,y⟩,hx,rfl⟩
    change 0 < (table R d hn hr).correctQ x y at hx
    obtain ⟨⟨u,h⟩,_⟩ := (table R d hn hr).supported x y (by omega)
    obtain ⟨k,rfl⟩ := h.as_arc
    obtain ⟨rfl,w,e,rfl⟩ := (right_iff R d hn hr u k y).mp hx
    exact ⟨u,w,e,rfl⟩

theorem leftPart_eq :
    leftPart R d g = Function.uncurry (gateWord g) ''
      {z | 0 < (table R d hn hr).correctP z.1 z.2} := by
  ext z
  constructor
  · rintro ⟨u,y,h,rfl⟩
    exact ⟨(_, _),(left_iff R d hn hr u 0 y).mpr ⟨rfl,h⟩,rfl⟩
  · rintro ⟨⟨x,y⟩,hx,rfl⟩
    change 0 < (table R d hn hr).correctP x y at hx
    obtain ⟨⟨u,h⟩,_⟩ := (table R d hn hr).supported x y (by omega)
    obtain ⟨k,rfl⟩ := h.as_arc
    obtain ⟨rfl,hk⟩ := (left_iff R d hn hr u k y).mp hx
    exact ⟨u,y,hk,rfl⟩

include hn hr in
theorem finite_parts : (leftPart R d g).Finite ∧ (rightPart R d g).Finite := by
  rw [leftPart_eq R d g hn hr,rightPart_eq R d g hn hr]
  exact ⟨(table R d hn hr).finiteP.image _,(table R d hn hr).finiteQ.image _⟩

theorem mem_leftPart (inj : Function.Injective g) (x : Word (Node I (Graph.Copy A)))
    (y : Word (Node I H)) :
    gateWord g x y ∈ leftPart R d g ↔ 0 < (table R d hn hr).correctP x y := by
  rw [leftPart_eq R d g hn hr]
  constructor
  · rintro ⟨z,h,e⟩
    obtain rfl := gateWord_inj inj (a₂ := (x,y)) e
    exact h
  · exact fun h => ⟨(x,y),h,rfl⟩

theorem mem_rightPart (inj : Function.Injective g) (x : Word (Node I (Graph.Copy A)))
    (y : Word (Node I H)) :
    gateWord g x y ∈ rightPart R d g ↔ 0 < (table R d hn hr).correctQ x y := by
  rw [rightPart_eq R d g hn hr]
  constructor
  · rintro ⟨z,h,e⟩
    obtain rfl := gateWord_inj inj (a₂ := (x,y)) e
    exact h
  · exact fun h => ⟨(x,y),h,rfl⟩

/-- Adding the two correction languages gives the transfer tables for
the resulting factors. The other paths may use any further connectors. -/
theorem transfer_tables {C : E → E → Prop} {P Q : Set (Word E)}
    (inj : Function.Injective g)
    (pre : ∀ t, (R.outer.numbering .outer).next t = .origin →
      C (g (rimLetter t)) (g (transferTag A)))
    (post : C (g (transferTag A)) (g (coreLetter .origin)))
    (hp : ∀ x y, gateWord g x y ∉ P) (hq : ∀ x y, gateWord g x y ∉ Q) :
    TransferTables d R hn hr g C (P ∪ leftPart R d g) (Q ∪ rightPart R d g) where
  before := pre
  afterEdge := post
  lossP _ _ x y _ _ := by
    change gateWord g x y ∈ P ∪ leftPart R d g ↔ _
    rw [Set.mem_union,or_iff_right (hp x y),mem_leftPart R d g hn hr inj]
  lossQ _ _ x y _ _ := by
    change gateWord g x y ∈ Q ∪ rightPart R d g ↔ _
    rw [Set.mem_union,or_iff_right (hq x y),mem_rightPart R d g hn hr inj]

end CodeCompletion.GraphCode.Continuation
