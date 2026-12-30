module

public import CodeCompletion.GraphAssembly
public import CodeCompletion.LiftConcreteDefectsGraph

/-! # Composability in the typed graph

Ports retain the identity of the cycle and of the vertex. A missing
port is an external endpoint. In particular two missing ports can never
form a connection. Unused probe letters are isolated.
-/

@[expose] public noncomputable section

namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes
open scoped Classical

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View}

abbrev Port (A : Grid.Axis I H) := Node I H ⊕ Node I (Graph.Copy A)

def ends (d : Bool) (L : Represents A v) : Tags A → Option (Port A) × Option (Port A)
  | .inl r =>
    let a := vertexPhase.symm r
    (some (.inl a),some (.inl ((L.numbering (zone d)).next a)))
  | .inr (.inl r) =>
    let a := vertexPhase.symm r
    (some (.inr a),some (.inr ((L.outer.numbering .outer).next a)))
  | .inr (.inr (.inl (k,i))) =>
    (none,some (.inr (vertexPhase.symm (Graph.start k i))))
  | .inr (.inr (.inr (.inl D))) =>
    (if Phase.Probe (Graph.inc A) D then some (.inl .origin) else none,none)
  | .inr (.inr (.inr (.inr (.inl D)))) =>
    (if Phase.Probe (Graph.inc (outerAxis A)) D then some (.inr .origin) else none,none)
  | .inr (.inr (.inr (.inr (.inr _)))) => (some (.inr .origin),some (.inl .origin))

def join {X : Type} (x y : Option X) : Prop := ∃ a, x = some a ∧ y = some a

def follows (d : Bool) (L : Represents A v) (a b : Tags A) :=
  join (ends d L a).2 (ends d L b).1

def ports (L : Represents A v) (R : Represents B w) :
    Alphabet A B → Option (Port A ⊕ Port B) × Option (Port A ⊕ Port B)
  | .inl a => ((ends true L a).1.map Sum.inl,(ends true L a).2.map Sum.inl)
  | .inr (.inl a) => ((ends false R a).2.map Sum.inr,(ends false R a).1.map Sum.inr)
  | .inr (.inr _) => (some (.inl (.inl .origin)),some (.inr (.inl .origin)))

def compose (L : Represents A v) (R : Represents B w) (a b : Alphabet A B) :=
  join (ports L R a).2 (ports L R b).1

abbrev west (A : Grid.Axis I H) (B : Grid.Axis J G) : Tags A → Alphabet A B := Sum.inl
abbrev east (A : Grid.Axis I H) (B : Grid.Axis J G) : Tags B → Alphabet A B := Sum.inr ∘ Sum.inl
abbrev cross (A : Grid.Axis I H) (B : Grid.Axis J G) : Alphabet A B := .inr (.inr ())

variable (L : Represents A v) (R : Represents B w)

theorem west_iff (a b : Tags A) :
    compose L R (.inl a) (.inl b) ↔ follows true L a b := by
  simp only [compose,ports,follows,join]
  cases (ends true L a).2 <;> cases (ends true L b).1 <;> simp

theorem east_iff (a b : Tags B) :
    compose L R (east A B a) (east A B b) ↔ follows false R b a := by
  simp only [compose,ports,follows,join,east,Function.comp_apply]
  cases (ends false R a).1 <;> cases (ends false R b).2 <;> simp [eq_comm]

theorem to_center (a : Tags A) :
    compose L R (.inl a) (cross A B) ↔ (ends true L a).2 = some (.inl .origin) := by
  simp only [compose,ports,join]
  cases (ends true L a).2 <;> simp [eq_comm]

theorem from_center (a : Tags B) :
    compose L R (cross A B) (east A B a) ↔ (ends false R a).2 = some (.inl .origin) := by
  simp only [compose,ports,east,Function.comp_apply,join]
  cases (ends false R a).2 <;> simp

def countSide (A : Grid.Axis I H) : Tags A → ℕ
  | .inl _ | .inr (.inl _) => 0
  | _ => 1

def charge (A : Grid.Axis I H) (B : Grid.Axis J G) : Alphabet A B → ℕ
  | .inl a => countSide A a
  | .inr (.inl a) => countSide B a
  | .inr (.inr _) => 1

def degree (x : Word (Alphabet A B)) := (x.map (charge A B)).sum

def noEntry (x : Word (Alphabet A B)) :=
  (∀ k i, west A B (entryTag A k i) ∉ x) ∧ (∀ k i, east A B (entryTag B k i) ∉ x)

end CodeCompletion.GraphCode.Network
