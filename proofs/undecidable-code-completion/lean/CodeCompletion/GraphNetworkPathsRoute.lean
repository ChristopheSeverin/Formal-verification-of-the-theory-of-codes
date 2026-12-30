module

public import CodeCompletion.GraphNetwork
public import CodeCompletion.GraphSupportGateParts

/-! # Exhausting the composable words on one side

The initial and final ports are retained. The classification also keeps
the isolated letters, which by themselves are composable words.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes
open Continuation (coreLetter rimLetter)
open scoped Classical

variable {I H : Type} {A : Grid.Axis I H} {v : View} {d : Bool} {L : Represents A v}

def coreEnd (A : Grid.Axis I H) (D : Set (Phase I H)) : Tags A :=
  .inr (.inr (.inr (.inl D)))

def rimEnd (A : Grid.Axis I H) (D : Set (Phase I (Graph.Copy A))) : Tags A :=
  .inr (.inr (.inr (.inr (.inl D))))

abbrev innerWord (A : Grid.Axis I H) := List.map (coreLetter (A := A))
abbrev outerWord (A : Grid.Axis I H) := List.map (rimLetter (A := A))

inductive Leg (d : Bool) (L : Represents A v) :
    Option (Port A) → Option (Port A) → Word (Tags A) → Prop
  | core {u w x} (run : (L.numbering (zone d)).Runs u x w) :
      Leg d L (some (.inl u)) (some (.inl w)) (innerWord A x)
  | rim {u w x} (run : (L.outer.numbering .outer).Runs u x w) :
      Leg d L (some (.inr u)) (some (.inr w)) (outerWord A x)
  | probe {u x D} (run : (L.numbering (zone d)).Runs u x .origin)
      (valid : Phase.Probe (Graph.inc A) D) :
      Leg d L (some (.inl u)) none (innerWord A x ++ [coreEnd A D])
  | rimProbe {u x D} (run : (L.outer.numbering .outer).Runs u x .origin)
      (valid : Phase.Probe (Graph.inc (outerAxis A)) D) :
      Leg d L (some (.inr u)) none (outerWord A x ++ [rimEnd A D])
  | gate {u x w y} (pre : (L.outer.numbering .outer).Runs u x .origin)
      (post : (L.numbering (zone d)).Runs .origin y w) :
      Leg d L (some (.inr u)) (some (.inl w))
        (outerWord A x ++ transferTag A :: innerWord A y)
  | gateProbe {u x y D} (pre : (L.outer.numbering .outer).Runs u x .origin)
      (post : (L.numbering (zone d)).Runs .origin y .origin)
      (valid : Phase.Probe (Graph.inc A) D) :
      Leg d L (some (.inr u)) none
        (outerWord A x ++ transferTag A :: (innerWord A y ++ [coreEnd A D]))
  | isolated (a : Tags A) (src : (ends d L a).1 = none) (dst : (ends d L a).2 = none) :
      Leg d L none none [a]

theorem Leg.single (a : Tags A) (h : ∀ k i, entryTag A k i ≠ a) :
    Leg d L (ends d L a).1 (ends d L a).2 [a] := by
  rcases a with r|r|⟨k,i⟩|D|D|⟨⟩
  · obtain ⟨u,rfl⟩ := vertexPhase.surjective r
    simp only [ends,Equiv.symm_apply_apply]
    exact .core (x := [u]) (.cons (.nil _))
  · obtain ⟨u,rfl⟩ := vertexPhase.surjective r
    simp only [ends,Equiv.symm_apply_apply]
    exact .rim (x := [u]) (.cons (.nil _))
  · exact (h k i rfl).elim
  · by_cases hv : Phase.Probe (Graph.inc A) D
    · simp only [ends,ite_eq_left hv]
      exact .probe (.nil _) hv
    · simp only [ends,ite_eq_right hv]
      exact .isolated _ (by simp [ends,hv]) rfl
  · by_cases hv : Phase.Probe (Graph.inc (outerAxis A)) D
    · simp only [ends,ite_eq_left hv]
      exact .rimProbe (.nil _) hv
    · simp only [ends,ite_eq_right hv]
      exact .isolated _ (by simp [ends,hv]) rfl
  · exact .gate (.nil _) (.nil _)

theorem Leg.prepend {p : Port A} {q : Option (Port A)} {x : Word (Tags A)}
    (a : Tags A) (h : ∀ k i, entryTag A k i ≠ a) (e : (ends d L a).2 = some p)
    (tail : Leg d L (some p) q x) : Leg d L (ends d L a).1 q (a :: x) := by
  rcases a with r|r|⟨k,i⟩|D|D|⟨⟩
  · obtain ⟨u,rfl⟩ := vertexPhase.surjective r
    simp only [ends,Equiv.symm_apply_apply,Option.some.injEq] at e ⊢
    subst p
    cases tail with
    | core run => exact .core (.cons run)
    | probe run valid => exact .probe (.cons run) valid
  · obtain ⟨u,rfl⟩ := vertexPhase.surjective r
    simp only [ends,Equiv.symm_apply_apply,Option.some.injEq] at e ⊢
    subst p
    cases tail with
    | rim run => exact .rim (.cons run)
    | rimProbe run valid => exact .rimProbe (.cons run) valid
    | gate pre post => exact .gate (.cons pre) post
    | gateProbe pre post valid => exact .gateProbe (.cons pre) post valid
  · exact (h k i rfl).elim
  · cases e
  · cases e
  · simp only [ends,Option.some.injEq] at e ⊢
    subst p
    cases tail with
    | core run => exact .gate (.nil _) run
    | probe run valid => exact .gateProbe (.nil _) run valid



theorem classify_leg {x : Word (Tags A)} (path : x.IsChain (follows d L))
    (avoid : ∀ k i, entryTag A k i ∉ x) :
    ∃ p q, Leg d L p q x ∧ (∀ a, x.head? = some a → (ends d L a).1 = p) ∧
      (∀ a, x.getLast? = some a → (ends d L a).2 = q) := by
  induction x with
  | nil =>
    exact ⟨some (.inl .origin), _, .core (x := []) (.nil _), by simp, by simp⟩
  | cons a xs ih =>
    have ha : ∀ k i, entryTag A k i ≠ a := by
      intro k i e
      exact avoid k i (List.mem_cons.mpr (.inl e))
    cases xs with
    | nil =>
      exact ⟨_,_, Leg.single a ha, by simp, by simp⟩
    | cons b ys =>
      obtain ⟨p,q,h,hs,he⟩ := ih path.tail (fun k i hm => avoid _ _ (.tail _ hm))
      obtain ⟨j,hae,hbe⟩ := (List.isChain_cons_cons.mp path).1
      have e := (hs b rfl).symm.trans hbe
      subst p
      refine ⟨_,q,Leg.prepend a ha hae h,by simp,?_⟩
      simpa using he

theorem terminal_leg {x : Word (Tags A)} (path : x.IsChain (follows d L))
    (avoid : ∀ k i, entryTag A k i ∉ x)
    (last : ∀ a, x.getLast? = some a → (ends d L a).2 = some (.inl .origin)) :
    ∃ p, Leg d L p (some (.inl .origin)) x := by
  cases x with
  | nil => exact ⟨_,.core (x := []) (.nil _)⟩
  | cons a xs =>
    obtain ⟨p,q,h,_,he⟩ := classify_leg path avoid
    have e : (a :: xs).getLast? = some ((a :: xs).getLast (by simp)) :=
      List.getLast?_eq_some_getLast _
    rw [← last _ e,he _ e]
    exact ⟨p,h⟩

def sideCost (A : Grid.Axis I H) (x : Word (Tags A)) := (x.map (countSide A)).sum

@[simp] theorem cost_append (x y : Word (Tags A)) :
    sideCost A (x ++ y) = sideCost A x + sideCost A y := by simp [sideCost]

@[simp] theorem cost_cons (a : Tags A) (x : Word (Tags A)) :
    sideCost A (a :: x) = countSide A a + sideCost A x := by simp [sideCost]

@[simp] theorem cost_nil (A : Grid.Axis I H) : sideCost A [] = 0 := rfl

@[simp] theorem cost_inner (x : Word (Node I H)) :
    sideCost A (innerWord A x) = 0 := by
  induction x <;> simp_all [innerWord,countSide,coreLetter]

@[simp] theorem cost_outer (x : Word (Node I (Graph.Copy A))) :
    sideCost A (outerWord A x) = 0 := by
  induction x <;> simp_all [outerWord,countSide,rimLetter]

@[simp] theorem cost_gate : countSide A (transferTag A) = 1 := rfl
@[simp] theorem cost_core (D : Set (Phase I H)) : countSide A (coreEnd A D) = 1 := rfl
@[simp] theorem cost_rim (D : Set (Phase I (Graph.Copy A))) :
    countSide A (rimEnd A D) = 1 := rfl

end CodeCompletion.GraphCode.Network
