module

public import CodeCompletion.GraphNetworkForms
public import CodeCompletion.LiftMultipleGraph
public import CodeCompletion.GraphSheetRight

/-! # The spanning corrections on the typed graph

There are four kinds of additions. Probe corrections are local to a
wing. Across the center the right transfer contributes to both factors,
whereas a left transfer contributes only to the second factor. A pair
of transfers is treated in the latter case with the private column.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift.Cycle.Numbering (Column)
open scoped Classical

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

theorem leg_avoid (L : Represents A v) (b : Bool) (x : Wing A) (k i) :
    entryTag A k i ∉ leg L b x := by
  intro hi
  have h : entryTag A k i ∈ envelope (leg L b x) := List.mem_filter.mpr ⟨hi,rfl⟩
  cases x <;> simp [leg,in_empty,gate_trace,entryTag,transferTag] at h

theorem spell_clean (L : Represents A v) (R : Represents B w) (a : Form A B) :
    noEntry (spell L R a) := by
  cases a <;> simp [spell,noEntry,passage,tipped,orient,west,east,
    leg_avoid,cross,show ∀ (T : Set (Phase I H)) k i, entryTag A k i ≠ innerExit A T from
      fun _ _ _ e => nomatch e,
    show ∀ (T : Set (Phase J G)) k i, entryTag B k i ≠ innerExit B T from
      fun _ _ _ e => nomatch e]
  intro k i h; cases h

def probeCoeff (A : Grid.Axis I H) (b : Bool) (T : Set (Phase I H)) : Wing A → ℕ
  | .turn u k (d+1) => if Phase.Probe (Graph.inc A) T then
      privateValue u k (probeShare A b T d) else 0
  | _ => 0

variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)


variable [Fintype (Node J G)] [Fintype (Node I H)]
    [Fintype (Column (innerOrders B hn hr))]

local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)

def coeff (p : Bool) : Form A B → ℕ
  | .probeL x T => if p then 0 else probeCoeff A true T x
  | .probeR y T => if p then probeCoeff B false T y else 0
  | .both (.turn u k (d+1)) (.plain v j) =>
    if p then 0 else privateValue u k (D.tailShare R hn hr d ((RB).arc v .origin j).reverse)
  | .both (.turn u k (d+1)) (.turn v j t) =>
    if p then 0 else privateValue u k (bothShare D hn hr d v j t)
  | .both (.plain u k) (.turn v j (e+1)) =>
    privateValue v j (fun s => if p then D.rightLoad L hn hl s e ((LB).arc u .origin k)
      else D.rightSupply L R hn hl hr s e ((LB).arc u .origin k))
  | _ => 0

def extras (p : Bool) : Set (Word (Alphabet A B)) :=
  spell L R '' {a | 0 < coeff D L R hn hl hr p a}

def factors := extend D L R hn hl hr (extras D L R hn hl hr)

theorem coeff_large (p : Bool) (a : Form A B) (h : 0 < coeff D L R hn hl hr p a) :
    2 ≤ a.num := by
  cases a with
  | probeL x T => cases x <;> simp [coeff,probeCoeff,Form.num,Wing.num] at h ⊢
  | probeR y T => cases y <;> simp [coeff,probeCoeff,Form.num,Wing.num] at h ⊢
  | both x y => cases x <;> cases y <;> simp [coeff,Form.num,Wing.num] at h ⊢

theorem extras_separate : Separate (extras D L R hn hl hr) := by
  rintro p z ⟨a,h,rfl⟩
  rw [spell_num]
  exact ⟨coeff_large D L R hn hl hr p a h,spell_clean L R a⟩

theorem extras_read (p : Bool) (a : Form A B) :
    spell L R a ∈ extras D L R hn hl hr p ↔ 0 < coeff D L R hn hl hr p a :=
  (spell_inj L R).mem_set_image

end CodeCompletion.GraphCode.Network
