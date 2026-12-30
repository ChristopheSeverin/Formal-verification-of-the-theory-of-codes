module

public import CodeCompletion.LiftConcrete
public import CodeCompletion.LiftRelabel

/-! # Positive coefficients on a cycle and at a fresh entry

Agreement of the factors is needed only on composable words in the
cycle. Every cut of a relabelled walk comes from a cut of that same
walk, so the argument also applies when the ambient alphabet is larger.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Lift Lift.Cycle ThreeWordCodes ThreeWordCodes.WordSeries
open scoped ThreeWordCodes.WordSeries

variable {E F : Type*} {R : E → E → Prop} {P Q : Set (Word E)}

theorem positive_reverse (w : Word E) :
    w ∈ positivePaths (revRel R) (mirror Q) (mirror P) ↔
      w.reverse ∈ positivePaths R P Q := by
  have mirror_poly (X : Set (Word E)) : poly (mirror X) = backwards (poly X) := by
    funext z
    by_cases hz : z.reverse ∈ X <;> simp [mirror,poly,backwards,hz]
  unfold positivePaths
  simp only [Set.mem_ofPred_eq,List.isChain_reverse,mirror_poly]
  rw [← backwards_conv,← backwards_letters (E := E),← backwards_conv,
    ← backwards_conv,← conv_assoc]
  simp [backwards,backwards_letters]
  exact fun _ => Iff.rfl

/-- At an edge omitted by both factors there is no unmarked cut.
If the edge is first, a marked cut contributes only its suffix in Q. -/
theorem entry_coefficient {a : E} (unit : [] ∈ P)
    (hp : ∀ w, a :: w ∉ P) (hq : ∀ w, a :: w ∉ Q) (w : Word E) :
    (poly P ⋆ poly Q) (a :: w) = 0 ∧
      ((poly P ⋆ letters) ⋆ poly Q) (a :: w) = poly Q w := by
  have vanish : shift a (poly P) = 0 := by
    funext u
    simp [shift,poly,hp]
  have mark : shift a (poly P ⋆ letters) = epsilon := by
    funext u
    rw [shift,conv_cons,vanish,zero_conv]
    cases u <;> simp [poly,unit,letters,epsilon]
  constructor
  · rw [conv_cons,vanish,zero_conv]
    simp [poly,hq]
  · rw [conv_cons,mark,epsilon_conv,conv_nil]
    simp [letters]

theorem entry_positive {a : E} (unit : [] ∈ P)
    (hp : ∀ w, a :: w ∉ P) (hq : ∀ w, a :: w ∉ Q) (w : Word E) :
    a :: w ∈ positivePaths R P Q ↔ (a :: w).IsChain R ∧ w ∈ Q := by
  obtain ⟨neg,pos⟩ := entry_coefficient unit hp hq w
  unfold positivePaths
  simp only [Set.mem_ofPred_eq,neg,pos]
  by_cases hw : w ∈ Q <;> simp [poly,hw]

/-- A map from cycle letters to ambient edges, with equality of the
two factor languages on pure walks. -/
structure CycleAgreement {I S : Type*} {l : Layout I S} (B : Numbering l) (o : Orders I S)
    (f : Vertex I S → E) (R : E → E → Prop) (P Q : Set (Word E)) : Prop where
  step : ∀ a b, B.follows a b → R (f a) (f b)
  left : ∀ w, w.IsChain B.follows → (w.map f ∈ P ↔ w ∈ B.language (Numbering.left o))
  right : ∀ w, w.IsChain B.follows → (w.map f ∈ Q ↔ w ∈ B.language (Numbering.right o))

namespace CycleAgreement

variable {I S : Type*} {l : Layout I S} {B : Numbering l} {o : Orders I S}
  {f : Vertex I S → E} (h : CycleAgreement B o f R P Q)

private theorem map_product {p q : Series E} {s t : Series F} {g : F → E}
    {T : F → F → Prop} {w : Word F} (hw : w.IsChain T)
    (hs : ∀ x, x.IsChain T → p (x.map g) = s x) (ht : ∀ x, x.IsChain T → q (x.map g) = t x) :
    (p ⋆ q) (w.map g) = (s ⋆ t) w := by
  have e : (p ⋆ q) (w.map g) = ((p ∘ List.map g) ⋆ (q ∘ List.map g)) w := by
    clear hs ht hw
    induction w generalizing p with
    | nil => rfl
    | cons a w ih =>
      rw [List.map_cons,conv_cons,conv_cons,ih]
      rfl
  exact e.trans (conv_chain hw hs ht)

include h

theorem chain {w : Word (Vertex I S)} (hw : w.IsChain B.follows) : (w.map f).IsChain R :=
  (List.isChain_map _).mpr (hw.imp (fun {a b} => h.step a b))

theorem left_nil : [] ∈ P := (h.left [] .nil).mpr (B.left_empty o)
theorem right_nil : [] ∈ Q := (h.right [] .nil).mpr (B.right_empty o)

theorem left_poly (w : Word (Vertex I S)) (hw : w.IsChain B.follows) :
    poly P (w.map f) = poly (B.language (Numbering.left o)) w := by
  by_cases mem : w.map f ∈ P
  · simp [poly,mem,(h.left w hw).mp mem]
  · simp [poly,mem,mt (h.left w hw).mpr mem]

theorem right_poly (w : Word (Vertex I S)) (hw : w.IsChain B.follows) :
    poly Q (w.map f) = poly (B.language (Numbering.right o)) w := by
  by_cases mem : w.map f ∈ Q
  · simp [poly,mem,(h.right w hw).mp mem]
  · simp [poly,mem,mt (h.right w hw).mpr mem]

theorem unmarked {w : Word (Vertex I S)} (hw : w.IsChain B.follows) :
    (poly P ⋆ poly Q) (w.map f) =
      (poly (B.language (Numbering.left o)) ⋆ poly (B.language (Numbering.right o))) w :=
  map_product hw h.left_poly h.right_poly

theorem marked {w : Word (Vertex I S)} (hw : w.IsChain B.follows) :
    ((poly P ⋆ letters) ⋆ poly Q) (w.map f) =
      ((poly (B.language (Numbering.left o)) ⋆ letters) ⋆
        poly (B.language (Numbering.right o))) w := by
  refine map_product hw (fun x hx => map_product hx h.left_poly ?_) h.right_poly
  rintro (_|⟨a,_|⟨b,w⟩⟩) _ <;> rfl

/-- No sign or support is lost when the ambient factors have additional
paths involving other edges. -/
theorem good {w : Word (Vertex I S)} (ne : w ≠ []) (hw : w.IsChain B.follows) :
    Good (poly P) (poly Q) (w.map f) := by
  rw [Good,h.unmarked hw,h.marked hw]
  exact (B.positive o).1 _ ne hw

theorem support {w : Word (Vertex I S)} (hw : w.IsChain B.follows) :
    w.map f ∈ positivePaths R P Q ↔ w ∈ B.turns o := by
  rw [← (B.positive o).2]
  unfold positivePaths
  simp only [Set.mem_ofPred_eq,h.chain hw,hw,true_and,h.unmarked hw,h.marked hw]

theorem turn (u : Vertex I S) :
    (B.arc u u (o.order u)).map f ∈ positivePaths R P Q :=
  (h.support (B.run_arc u u _).chain).mpr ⟨u,rfl⟩

theorem rigid_turn {u : Vertex I S} (ho : o.order u = 1) :
    (B.arc u u 1).map f ∈ positivePaths R P Q := ho ▸ h.turn u

theorem entry {a : E} (hp : ∀ w, a :: w ∉ P) (hq : ∀ w, a :: w ∉ Q)
    {u v : Vertex I S} {d : ℕ} (adj : R a (f u)) (contact : Numbering.right o u v d) :
    a :: (B.arc u v d).map f ∈ positivePaths R P Q := by
  rw [entry_positive h.left_nil hp hq]
  have run := B.run_arc u v d
  refine ⟨?_,(h.right _ run.chain).mpr ⟨u,v,d,contact,rfl⟩⟩
  have hc := h.chain run.chain
  generalize B.arc u v d = w at run hc ⊢
  cases run with
  | nil => exact .singleton _
  | cons _ => exact List.isChain_cons_cons.mpr ⟨adj,hc⟩

end CycleAgreement

end CodeCompletion.GraphCode
