module

public import CodeCompletion.LiftMultipleSpells
public import CodeCompletion.GraphSheetRightGain

/-! # The right transfer followed by the central connector

Work in local orientation at the right transfer. The last signed
coefficient is computed in the opposite direction on the left inner
cycle, where the additional correction replaces the private supply by
the stable column. Only prefixes and suffixes of the given run enter
the argument.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift (Good poly mirror backwards backwards_conv backwards_letters)
open Lift.Multiple (signed)
open Lift.Cycle.Numbering (Column incident signed_map signed_sum)
open Lift.Cycle.Numbering.Continuation (capacity tailValue)
open ThreeWordCodes.WordSeries
open scoped Classical ThreeWordCodes.WordSeries

variable {I H J G E : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

private theorem reverse_signed (p q : Series E) (x : Word E) :
    signed p q x.reverse = signed (backwards q) (backwards p) x := by
  change (backwards ((p ⋆ letters) ⋆ q) x : ℤ) - backwards (p ⋆ q) x = _
  rw [backwards_conv,backwards_conv,backwards_conv,backwards_letters,← conv_assoc]
  rfl

private theorem signed_private [Fintype (Graph.Copy B ⊕ J)] (R : Represents B w)
    (u : Node J (Graph.Copy B)) (k : ℕ) (p : Series E)
    (f : Graph.Copy B ⊕ J → Series E) (x : Word E) :
    let O := R.outer.numbering .outer
    signed p (fun y => privateValue u k (fun s => f s y)) x =
      ∑ s, (O.token (.delta s) (O.arc u .origin k) : ℤ) * signed p (f s) x := by
  let O := R.outer.numbering .outer
  let weight (s : Graph.Copy B ⊕ J) := O.token (.delta s) (O.arc u .origin k)
  have he : (fun y => privateValue u k (fun s => f s y)) =
      fun y => ∑ s, f s y * weight s := by
    funext y
    dsimp only [weight]
    cases u <;> cases k <;> simp [Lift.Cycle.Numbering.token_arc,privateValue]
  rw [he,signed_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)
    [Fintype (Node J G)] [Fintype (Node I H)] [Fintype (Column (innerOrders B hn hr))]
    {X : Family A B} (hX : Separate X)

local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)
local notation "O" => R.outer.numbering Zone.outer
local notation "U" => extend D L R hn hl hr X
local notation "pE" => poly (mirror (U false))
local notation "qE" => poly (mirror (U true))
local notation "linkD" => D.link L R hn hl hr
local notation "lW" => west A B
local notation "rW" => east A B
local notation "K" => cross A B

variable (read : ∀ (p : Bool) (a : Form A B), 2 ≤ a.num →
  poly (extend D L R hn hl hr X p) (spell L R a) = coeff D L R hn hl hr p a)


include hX in
private theorem east_tail (a : Node I H) (j : ℕ) (z : Node J G) (i : ℕ) :
    tailValue (RB) (qE) (rW ∘ coreLetter) (K)
      (((LB).arc a .origin j).map (lW ∘ coreLetter)).reverse z i =
      (linkD).correctP ((LB).arc a .origin j) ((RB).arc z .origin i).reverse := by
  rw [tailValue,poly_mirror,← map_plain L true (lW),← plain_reverse,spell_plain,
    center_read D L R hn hl hr hX]
  rfl

include hX in
private theorem east_core (x : Word (Node I H)) :
    backwards (qE) (x.map (lW ∘ coreLetter)) = (LB).P (innerOrders A hn hl) x := by
  rw [backwards,poly_mirror_reverse]
  exact poly_equiv ((projectWest D L R hn hl hr hX).core true x)

include read in
private theorem east_span (p : Bool) (u : Node J (Graph.Copy B)) (k e : ℕ)
    (a : Node I H) (j : ℕ) :
    poly (mirror (U p)) (way R false (rW) u k (e+1) (K)
      (((LB).arc a .origin j).map (lW ∘ coreLetter)).reverse) =
    privateValue u k (fun s => if p then D.rightLoad L hn hl s e ((LB).arc a .origin j)
      else D.rightSupply L R hn hl hr s e ((LB).arc a .origin j)) := by
  rw [← map_plain L true (lW),right_extra D L R hn hl hr read]
  rfl

include hX in
private theorem east_capacity (e : ℕ) (a : Node I H) (j : ℕ) (s : Graph.Copy B ⊕ J) :
    let x := (LB).arc a .origin j
    let y := (x.map (lW ∘ coreLetter)).reverse
    let k := delay false (A := B) (.signal s)
    capacity (RB) (qE) (rW ∘ coreLetter) (K) y forget (Attached.lag false) e s =
      if e < k then (LB).P (innerOrders A hn hl) x else (linkD).correctP x
        ((RB).arc (.signal (forget s)) .origin (e-k)).reverse := by
  dsimp only [capacity,Attached.lag]
  rw [east_tail D L R hn hl hr hX]
  rw [← east_core D L R hn hl hr hX]
  rfl


include hX read

private theorem east_far [Fintype (Graph.Copy B ⊕ J)]
    (u : Node J (Graph.Copy B)) (k e : ℕ) (a : Node I H) (j : ℕ) :
    let x := (LB).arc a .origin j
    let y := (x.map (lW ∘ coreLetter)).reverse
    signed (fun i => (pE) (way R false (rW) u k (e+1) (K) i)) (qE) y =
      ∑ s, ((O).token (.delta s) ((O).arc u .origin k) : ℤ) *
        ((D.rightCap L R hn hl hr s e x : ℤ) - capacity (RB) (qE)
          (rW ∘ coreLetter) (K) y forget (Attached.lag false) e s) := by
  let f (s : Graph.Copy B ⊕ J) := D.rightSupply L R hn hl hr s e
  dsimp only
  rw [reverse_signed]
  refine Eq.trans (signed_map (lW ∘ coreLetter) _ _ ((LB).P (innerOrders A hn hl))
    (fun z => privateValue u k (fun s => f s z)) ((LB).arc a .origin j)
    (fun z _ => east_core D L R hn hl hr hX z) ?_) ?_
  · intro z hz
    obtain ⟨b,i,rfl⟩ := (LB).suffix_terminal a j hz
    exact east_span D L R hn hl hr read false u k e b i
  · rw [signed_private R u k]
    apply Finset.sum_congr rfl
    intro s _
    have c := east_capacity D L R hn hl hr hX e a j s
    dsimp only at c
    rw [c]
    exact congrArg (fun z : ℤ => ((O).token (.delta s) ((O).arc u .origin k) : ℤ) * z)
      (D.right_gain L R hn hl hr s e a j)


theorem center_right [Fintype (Node J (Graph.Copy B))] [Fintype (Column (outerOrders B))]
    [Fintype J] [Fintype (Graph.Copy B ⊕ J)]
    (u : Node J (Graph.Copy B)) (k t : ℕ) (a : Node I H) (j : ℕ) :
    Good (poly (mirror (U false))) (poly (mirror (U true)))
      (way R false (rW) u k t (K) (((LB).arc a .origin j).map (lW ∘ coreLetter)).reverse) := by
  let M := projectEast D L R hn hl hr hX
  cases t with
  | zero =>
    refine M.zero_gap u k _ _ ?_ ?_ ?_
    · have h := (east_tail D L R hn hl hr hX a j .origin 0).trans
        (D.correctP_zero L R hn hl hr 0 _ .origin (.inl rfl))
      rw [tailValue,(RB).arc_zero,List.map_nil,List.nil_append] at h
      exact h
    · intro z i
      rw [← map_plain L true (lW)]
      exact right_extra D L R hn hl hr read true z i 0 (.plain a j)
    · intro y hy
      have suf := hy.reverse
      rw [List.reverse_reverse] at suf
      obtain ⟨z,hz,eq⟩ := List.suffix_map_iff.mp suf
      obtain ⟨b,i,rfl⟩ := (LB).suffix_terminal a j hz
      have target : y = ((leg L true (.plain b i)).map (lW)).reverse := by
        rw [map_plain,← eq,List.reverse_reverse]
      rw [target]
      exact right_extra D L R hn hl hr read false u k 0 (.plain b i)
  | succ e =>
    let x := (LB).arc a .origin j
    refine M.positive_gap u k e _ _ (fun s => D.rightLoad L hn hl s e x)
      (fun s => D.rightCap L R hn hl hr s e x)
      (fun s => D.rightLoad_le L R hn hl hr s e x)
      (fun z i => east_span D L R hn hl hr read true z i e a j)
      ?_ ?_ (east_far D L R hn hl hr hX read u k e a j)
    · intro z i hz
      refine (east_tail D L R hn hl hr hX a j z i).trans
        (D.correctP_zero L R hn hl hr i x z ?_)
      exact hz.imp_right Or.inl
    · intro b
      rw [Attached.incidents]
      exact (east_tail D L R hn hl hr hX a j (.a b) e).trans
        (D.rightLoad_sum L R hn hl hr e x b).symm

end CodeCompletion.GraphCode.Network
