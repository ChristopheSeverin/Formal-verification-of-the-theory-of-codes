module

public import CodeCompletion.GraphNetworkRead
public import CodeCompletion.GraphNetworkValidityExtras

/-! # Assembling the path factors

The path classification leaves only an initial transfer followed by
an exit. The reversed case with both transfers is already an instance
of the forward case after reversing the whole word.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift.Cycle.Numbering (Column)
open scoped Classical

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

open Lift (poly Good mirror)

def Later (L : Represents A v) (R : Represents B w) (P Q : Set (Word (Alphabet A B))) :=
  ∀ z, Many true L (west A B) false R (east A B) (cross A B) z → Good (poly P) (poly Q) z

def Earlier (L : Represents A v) (R : Represents B w) (P Q : Set (Word (Alphabet A B))) :=
  ∀ u k t z y, Exit (east A B) true L (west A B) (cross A B) z y →
    west A B (transferTag A) ∉ y →
    Good (poly (mirror Q)) (poly (mirror P))
      (toOrigin R (east A B) u k ++ east A B (transferTag B) ::
        (through false R (east A B) t ++ z :: y))

theorem reverse_many {L : Represents A v} {R : Represents B w}
    {P Q : Set (Word (Alphabet A B))} (h : Later L R P Q) (g : Earlier L R P Q) :
    ∀ z, Many false R (east A B) true L (west A B) (cross A B) z →
      Good (poly (mirror Q)) (poly (mirror P)) z := by
  rintro z ⟨u,k,t,a,y,ex,rfl⟩
  cases ex with
  | probe hD => exact g _ _ _ _ _ (.probe hD) (by simp)
  | center j r =>
    apply g _ _ _ _ _ (.center j r)
    simp [west,coreLetter,transferTag]
  | both i d m =>
    apply (good_reverse _).mpr
    apply h
    refine ⟨i,d,m,_,_,.both u k t,?_⟩
    simp [List.reverse_append,List.append_assoc]

variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)


variable [Fintype (Node J G)] [Fintype (Node I H)]
    [Fintype (Column (innerOrders B hn hr))]

variable [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]
    [Fintype (Node J (Graph.Copy B))] [Fintype (Column (outerOrders B))]

local notation "U" => factors D L R hn hl hr

theorem factors_paths (p : Bool) {z} (h : z ∈ U p) : z.IsChain (compose L R) :=
  h.elim (base_paths D L R hn hl hr p) (extras_paths D L R hn hl hr p)

theorem factors_labels :
    Lift.Labels (U true) (U false)
      (Lift.rk ∘ Prod.fst ∘ Defects.endpoints L R)
      (Lift.tk ∘ Prod.snd ∘ Defects.endpoints L R) :=
  (base_labels D L R hn hl hr).union (extras_labels D L R hn hl hr)

theorem realize (a : Later L R (U true) (U false)) (b : Earlier L R (U true) (U false)) :
    ∃ F : Lift.Factors (Alphabet A B), Tables D L R hn hl hr F.compose F.P F.Q := by
  have t := factors_tables D L R hn hl hr
  have sep := separated D L R hn hl hr (extras_separate D L R hn hl hr)
  exact ⟨{
    compose := compose L R
    P := U true
    Q := U false
    paths := fun _ h => factors_paths D L R hn hl hr true h
    qpaths := fun _ h => factors_paths D L R hn hl hr false h
    p0 := Or.inl (base_empty D L R hn hl hr true)
    q0 := Or.inl (base_empty D L R hn hl hr false)
    fp := factors_finite D L R hn hl hr true
    fq := factors_finite D L R hn hl hr false
    r := Lift.rk ∘ Prod.fst ∘ Defects.endpoints L R
    t := Lift.tk ∘ Prod.snd ∘ Defects.endpoints L R
    labels := factors_labels D L R hn hl hr
    positive := good_all t sep a (reverse_many a b)
  },t⟩

end CodeCompletion.GraphCode.Network
