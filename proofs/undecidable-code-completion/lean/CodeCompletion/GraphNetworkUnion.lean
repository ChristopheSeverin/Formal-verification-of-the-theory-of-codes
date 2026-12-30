module

public import CodeCompletion.GraphNetworkProjection
public import CodeCompletion.GraphSheetDefectsLabels

/-! # Superposition on the two wings and the central connector

The languages on the right are reversed and exchanged. The only overlap
between wings is the empty word, which occurs on both sides. Corrections
of degree at least two preserve all the single-connector tables.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift.Cycle.Numbering (Column)
open scoped Classical

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

abbrev Family (A : Grid.Axis I H) (B : Grid.Axis J G) :=
  Bool → Set (Word (Alphabet A B))

def orient (A : Grid.Axis I H) (B : Grid.Axis J G) (x : Word (Tags B)) :=
  (x.map (east A B)).reverse

def bridge (A : Grid.Axis I H) (B : Grid.Axis J G) (x : Word (Node I H))
    (y : Word (Node J G)) :=
  x.map (leftLetter A B) ++ cross A B :: y.map (rightLetter A B)

theorem west_deg (B : Grid.Axis J G) (x : Word (Tags A)) :
    degree (x.map (west A B)) = (envelope x).length := by
  rw [envelope_size,degree,List.map_map]
  rfl

theorem east_deg (A : Grid.Axis I H) (x : Word (Tags B)) :
    degree (orient A B x) = (envelope x).length := by
  rw [envelope_size,degree,orient,List.map_reverse,List.sum_reverse,List.map_map]
  rfl

theorem bridge_deg (x : Word (Node I H)) (y : Word (Node J G)) :
    degree (bridge A B x y) = 1 := by
  have h : degree ((markIn A x).map (west A B)) = 0 := by rw [west_deg,in_empty]; rfl
  have k : degree (orient A B (markIn B y)) = 0 := by rw [east_deg,in_empty]; rfl
  rw [markIn,List.map_map] at h
  rw [degree,orient,markIn,List.map_reverse,List.sum_reverse,← degree,List.map_map] at k
  change degree (x.map (leftLetter A B)) = 0 at h
  change degree (y.map (rightLetter A B)) = 0 at k
  rw [degree,bridge,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  change degree (x.map (leftLetter A B)) + (1 + degree (y.map (rightLetter A B))) = _
  rw [h,k]

theorem bridge_inj {x u : Word (Node I H)} {y t : Word (Node J G)}
    (e : bridge A B x y = bridge A B u t) : x = u ∧ y = t := by
  induction x generalizing u with
  | nil =>
    cases u with
    | nil =>
      have h : Function.Injective (rightLetter A B) :=
        fun _ _ i => vertexPhase.injective (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj i)))
      exact ⟨rfl,List.map_injective_iff.mpr h (List.cons.inj e).2⟩
    | cons => cases e
  | cons a x ih =>
    cases u with
    | nil => cases e
    | cons b u =>
      have h := ih (List.cons.inj e).2
      have hab : a = b := vertexPhase.injective (Sum.inl.inj (Sum.inl.inj (List.cons.inj e).1))
      exact ⟨congrArg₂ List.cons hab h.1,h.2⟩

theorem apart_wings {x : Word (Tags A)} {y : Word (Tags B)}
    (e : x.map (west A B) = orient A B y) : x = [] ∧ y = [] := by
  rw [orient,← List.map_reverse] at e
  cases h : y.reverse with
  | nil =>
    rw [h] at e
    exact ⟨List.map_eq_nil_iff.mp e,List.reverse_eq_nil_iff.mp h⟩
  | cons a z => rw [h] at e; cases x <;> cases e

theorem no_west_cross (x : Word (Tags A)) : cross A B ∉ x.map (west A B) := by
  simp [west,cross]

theorem no_east_cross (y : Word (Tags B)) : cross A B ∉ orient A B y := by
  simp [orient,east,cross]

theorem bridge_cross (x : Word (Node I H)) (y : Word (Node J G)) :
    cross A B ∈ bridge A B x y := by simp [bridge]

theorem bridge_clean (x : Word (Node I H)) (y : Word (Node J G)) :
    noEntry (bridge A B x y) := by
  simp [noEntry,bridge,west,east,leftLetter,rightLetter,cross,entryTag]

def Separate (X : Family A B) := ∀ p x, x ∈ X p → 2 ≤ degree x ∧ noEntry x

variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "linkD" => D.link L R hn hl hr

variable [Fintype (Node J G)] [Fintype (Node I H)]
    [Fintype (Column (innerOrders B hn hr))]

def middle (p : Bool) :=
  if p then (linkD).correctP else (linkD).correctQ

def center (p : Bool) :=
  Sheet.patch (leftLetter A B) (rightLetter A B) (cross A B) (middle D L R hn hl hr p)

def base (p : Bool) :=
  List.map (west A B) '' localPart L true hn hl p ∪
  orient A B '' localPart R false hn hr (!p) ∪ center D L R hn hl hr p

def extend (X : Family A B) (p : Bool) := base D L R hn hl hr p ∪ X p

local notation "U" => base D L R hn hl hr
local notation "V" => extend D L R hn hl hr

theorem base_clean (p : Bool) {z} (h : z ∈ U p) : noEntry z := by
  rcases h with ((⟨x,h,rfl⟩|⟨x,h,rfl⟩)|⟨x,y,_,rfl⟩)
  · simp [noEntry,west,east,excludes L true hn hl h]
  · simp [noEntry,orient,west,east,excludes R false hn hr h]
  · exact bridge_clean _ _

theorem base_degree (p : Bool) {z} (h : z ∈ U p) : degree z ≤ 1 := by
  rcases h with ((⟨x,h,rfl⟩|⟨x,h,rfl⟩)|⟨x,y,_,rfl⟩)
  · rw [west_deg,envelope_size]
    exact small L true hn hl h
  · rw [east_deg,envelope_size]
    exact small R false hn hr h
  · exact (bridge_deg x y).le

theorem base_empty (p : Bool) : [] ∈ U p :=
  Or.inl (Or.inl ⟨[],local_empty _ _ _ _ _,rfl⟩)

theorem readWest (p : Bool) (x : Word (Tags A)) :
    x.map (west A B) ∈ U p ↔ x ∈ localPart L true hn hl p := by
  refine ⟨?_,fun h => Or.inl (Or.inl ⟨x,h,rfl⟩)⟩
  rintro ((⟨y,h,e⟩|⟨y,_,e⟩)|⟨u,t,_,e⟩)
  · have eq : y = x := List.map_injective_iff.mpr Sum.inl_injective e
    exact eq ▸ h
  · rw [(apart_wings e.symm).1]; exact local_empty _ _ _ _ _
  · exact False.elim (no_west_cross x (by rw [← e]; exact bridge_cross u t))

theorem readEast (p : Bool) (y : Word (Tags B)) :
    orient A B y ∈ U p ↔ y ∈ localPart R false hn hr (!p) := by
  refine ⟨?_,fun h => Or.inl (Or.inr ⟨y,h,rfl⟩)⟩
  rintro ((⟨x,_,e⟩|⟨x,h,e⟩)|⟨u,t,_,e⟩)
  · rw [(apart_wings e).2]; exact local_empty _ _ _ _ _
  · have eq : x = y := List.map_injective_iff.mpr
      (Sum.inr_injective.comp Sum.inl_injective) (List.reverse_injective e)
    exact eq ▸ h
  · exact False.elim (no_east_cross y (by rw [← e]; exact bridge_cross u t))

theorem readBridge (p : Bool) (x : Word (Node I H)) (y : Word (Node J G)) :
    bridge A B x y ∈ U p ↔ 0 < middle D L R hn hl hr p x y := by
  refine ⟨?_,fun h => Or.inr ⟨x,y,h,rfl⟩⟩
  rintro ((⟨u,_,e⟩|⟨t,_,e⟩)|⟨u,t,h,e⟩)
  · exact False.elim (no_west_cross u (e.symm ▸ bridge_cross x y))
  · exact False.elim (no_east_cross t (e.symm ▸ bridge_cross x y))
  · obtain ⟨rfl,rfl⟩ := bridge_inj e
    exact h

variable {X : Family A B} (hX : Separate X)

include hX in
theorem extend_small (p : Bool) {z} (h : degree z ≤ 1) :
    z ∈ V X p ↔ z ∈ U p := by
  refine ⟨?_,Or.inl⟩
  rintro (a|a)
  · exact a
  · have := (hX p z a).1; omega

include hX in
theorem extend_clean (p : Bool) {z} (h : z ∈ V X p) : noEntry z :=
  h.elim (base_clean D L R hn hl hr p) (fun h => (hX p z h).2)

theorem extend_large (p : Bool) {z} (h : 2 ≤ degree z) :
    z ∈ V X p ↔ z ∈ X p := by
  refine ⟨?_,Or.inr⟩
  rintro (a|a)
  · have := base_degree D L R hn hl hr p a; omega
  · exact a

end CodeCompletion.GraphCode.Network
