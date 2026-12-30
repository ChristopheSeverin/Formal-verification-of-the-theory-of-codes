module

public import CodeCompletion.LiftMultipleNetwork
public import CodeCompletion.GraphNetworkCorrections

/-! # Suffixes of wings and projection along spanning words -/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift (Good poly mirror)
open Lift.Cycle.Numbering (Column incident)
open Lift.Cycle.Numbering.Continuation (capacity tailValue)
open scoped Classical

variable {I H J G E : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

theorem map_plain (L : Represents A v) (b : Bool) (f : Tags A → E) (u : Node I H) (k : ℕ) :
    (leg L b (.plain u k)).map f =
      ((L.numbering (zone b)).arc u .origin k).map (f ∘ coreLetter) :=
  List.map_map

theorem map_turn (L : Represents A v) (b : Bool) (f : Tags A → E)
    (u : Node I (Graph.Copy A)) (k t : ℕ) :
    (leg L b (.turn u k t)).map f =
      toOrigin L f u k ++ f (transferTag A) :: through b L f t := by
  change (markOut A _ ++ transferTag A :: markIn A _).map f = _
  rw [List.map_append,List.map_cons,markOut,markIn,List.map_map,List.map_map]

theorem prefix_leg (L : Represents A v) (b : Bool) (f : Tags A → E)
    (l : Wing A) {x : Word E} (h : x <+: ((leg L b l).map f).reverse) :
    ∃ r, x = ((leg L b r).map f).reverse := by
  have suf := h.reverse
  rw [List.reverse_reverse] at suf
  let T := L.numbering (zone b)
  have simple (u : Node I H) (j : ℕ)
      (hx : x.reverse <:+ (T.arc u .origin j).map (f ∘ coreLetter)) :
      ∃ r, x = ((leg L b r).map f).reverse := by
    obtain ⟨z,hz,e⟩ := List.suffix_map_iff.mp hx
    obtain ⟨a,i,rfl⟩ := T.suffix_terminal u j hz
    exact ⟨.plain a i,by rw [map_plain,← e,List.reverse_reverse]⟩
  cases l with
  | plain u k =>
    rw [map_plain] at suf
    exact simple u k suf
  | turn u k d =>
    rw [map_turn] at suf
    obtain ⟨w,eq⟩ := suf
    have large (a : Word E) (ha : a <:+ toOrigin L f u k)
        (e : x.reverse = a ++ f (transferTag A) :: through b L f d) :
        ∃ r, x = ((leg L b r).map f).reverse := by
      obtain ⟨z,hz,rfl⟩ := List.suffix_map_iff.mp ha
      obtain ⟨p,i,rfl⟩ := (L.outer.numbering .outer).suffix_terminal u k hz
      exact ⟨.turn p i d,by rw [map_turn,← e,List.reverse_reverse]⟩
    rcases List.append_eq_append_iff.mp eq with ⟨a,ha,e⟩|⟨a,_,e⟩
    · exact large a ⟨w,ha.symm⟩ e
    · rcases List.suffix_cons_iff.mp (show x.reverse <:+ f (transferTag A) :: through b L f d
        from ⟨a,e.symm⟩) with full|short
      · exact large [] List.nil_suffix full
      · exact simple .origin d short


theorem poly_mirror (P : Set (Word E)) (x : Word E) :
    poly (mirror P) x = poly P x.reverse := poly_equiv Iff.rfl

theorem poly_mirror_reverse (P : Set (Word E)) (x : Word E) :
    poly (mirror P) x.reverse = poly P x := by rw [poly_mirror,List.reverse_reverse]

theorem spell_left (L : Represents A v) (R : Represents B w)
    (u : Node I (Graph.Copy A)) (k t : ℕ) (y : Wing B) :
    spell L R (.both (.turn u k t) y) =
      way L true (west A B) u k t (cross A B) (orient A B (leg R false y)) := by
  rw [spell,passage,map_turn,List.append_assoc,List.cons_append]

theorem spell_right (L : Represents A v) (R : Represents B w)
    (u : Node J (Graph.Copy B)) (k t : ℕ) (x : Wing A) :
    spell L R (.both x (.turn u k t)) =
      (way R false (east A B) u k t (cross A B) ((leg L true x).map (west A B)).reverse).reverse := by
  simp only [spell,passage,orient,map_turn,way,List.reverse_append,List.reverse_cons,
    List.reverse_reverse,List.append_assoc,List.nil_append,List.cons_append]

theorem spell_probeL (L : Represents A v) (R : Represents B w)
    (u : Node I (Graph.Copy A)) (k t : ℕ) (D : Set (Phase I H)) :
    spell L R (.probeL (.turn u k t) D) =
      way L true (west A B) u k t (west A B (coreEnd A D)) [] := by
  rw [spell,tipped,List.map_append,map_turn,List.append_assoc,List.cons_append]
  rfl

theorem spell_probeR (L : Represents A v) (R : Represents B w)
    (u : Node J (Graph.Copy B)) (k t : ℕ) (D : Set (Phase J G)) :
    spell L R (.probeR (.turn u k t) D) =
      (way R false (east A B) u k t (east A B (coreEnd B D)) []).reverse := by
  rw [spell,tipped,orient,List.map_append,map_turn,List.append_assoc,List.cons_append]
  rfl

theorem spell_from (L : Represents A v) (R : Represents B w)
    (u : Node I H) (k : ℕ) (y : Wing B) :
    spell L R (.both (.plain u k) y) =
      ((L.numbering (zone true)).arc u .origin k).map (west A B ∘ coreLetter) ++
        cross A B :: orient A B (leg R false y) := by
  rw [spell,passage,map_plain]

theorem spell_plain (L : Represents A v) (R : Represents B w)
    (u : Node I H) (k : ℕ) (a : Node J G) (j : ℕ) :
    spell L R (.both (.plain u k) (.plain a j)) =
      bridge A B ((L.numbering (zone true)).arc u .origin k)
        ((R.numbering (zone false)).arc a .origin j).reverse := by
  rw [spell_from,orient,map_plain,bridge,List.map_reverse]
  rfl

theorem plain_reverse (L : Represents A v) (R : Represents B w)
    (u : Node I H) (k : ℕ) (a : Node J G) (j : ℕ) :
    spell L R (.both (.plain u k) (.plain a j)) =
      (((R.numbering (zone false)).arc a .origin j).map (east A B ∘ coreLetter) ++
        cross A B :: ((leg L true (.plain u k)).map (west A B)).reverse).reverse := by
  rw [spell,passage,orient,map_plain R,List.reverse_append,List.reverse_cons,
    List.reverse_reverse,List.append_assoc,List.singleton_append]


variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)
    [Fintype (Node J G)] [Fintype (Node I H)] [Fintype (Column (innerOrders B hn hr))]
    {X : Family A B} (hX : Separate X)

local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)
local notation "U" => extend D L R hn hl hr X
local notation "P" => poly (U true)
local notation "Q" => poly (U false)
local notation "fc" => coeff D L R hn hl hr
local notation "linkD" => D.link L R hn hl hr
local notation "lW" => west A B
local notation "rW" => east A B
local notation "K" => cross A B

variable (read : ∀ (p : Bool) (a : Form A B), 2 ≤ a.num →
  poly (extend D L R hn hl hr X p) (spell L R a) = coeff D L R hn hl hr p a)

include hX in
theorem center_read (p : Bool) (x : Word (Node I H)) (y : Word (Node J G)) :
    poly (U p) (bridge A B x y) = middle D L R hn hl hr p x y := by
  apply poly_coeff (extend_bridge D L R hn hl hr hX p x y)
  have e := (linkD).binary (D.balanced L R hn hl hr) x y
  cases p <;> simp only [middle,Bool.false_eq_true,ite_true,ite_false] <;> omega

include read in
theorem left_extra (p : Bool) (u : Node I (Graph.Copy A)) (k t : ℕ) (y : Wing B) :
    poly (U p) (way L true (lW) u k t (K) (orient A B (leg R false y))) =
      fc p (.both (.turn u k t) y) := by
  exact (congrArg (poly (U p)) (spell_left L R u k t y)).symm.trans
    (read p (.both (.turn u k t) y) (by change 2 ≤ 1 + (1 + y.num); omega))
include read in
theorem right_extra (p : Bool) (u : Node J (Graph.Copy B)) (k t : ℕ) (x : Wing A) :
    poly (mirror (U p)) (way R false (rW) u k t (K) ((leg L true x).map (lW)).reverse) =
      fc p (.both x (.turn u k t)) := by
  exact (poly_mirror (U p) _).trans ((congrArg (poly (U p)) (spell_right L R u k t x)).symm.trans
    (read p (.both x (.turn u k t)) (by change 2 ≤ x.num + (1 + 1); omega)))
include read in
theorem left_noP (u : Node I (Graph.Copy A)) (k t : ℕ) (y : Wing B)
    (i : Word (Alphabet A B)) (hi : i <+: orient A B (leg R false y)) :
    (P) (way L true (lW) u k t (K) i) = 0 := by
  obtain ⟨r,rfl⟩ := prefix_leg R false (rW) y hi
  change (P) (way L true (lW) u k t (K) (orient A B (leg R false r))) = _
  refine (left_extra D L R hn hl hr read true u k t r).trans ?_
  cases t <;> cases r <;> rfl

end CodeCompletion.GraphCode.Network
