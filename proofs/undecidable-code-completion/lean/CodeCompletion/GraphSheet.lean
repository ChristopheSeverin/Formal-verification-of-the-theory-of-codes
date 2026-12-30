module

public import CodeCompletion.GraphCycleCosts
public import CodeCompletion.LiftCentralRows

/-! # The matrix used on the central edge

A private row uses the current signal index without a shift. Ordinary
rows use all incident shifts at once. Translating the anchor of a slice
before applying the rectangular equation handles both cases. We adjoin
one absent signal on either side for the two origins.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Lift.Central Finset
open scoped Classical

variable {I J H G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}

structure Sheet (A : Grid.Axis I H) (B : Grid.Axis J G) (n : ℕ) where
  R : Rectangle I J H G
  left : R.left = A.row
  right : R.right = B.row
  eta : ∀ i h, R.eta i h = Grid.offset (A.variant i h)
  eta' : ∀ j g, R.eta' j g = Grid.offset (B.variant j g)
  periodic : ∀ h g x y, R.X h g x y =
    R.X h g (x % (A.period n h : ℤ)) (y % (B.period n g : ℤ))

def zeroPad (X : H → G → ℕ) : Option H → Option G → ℕ
  | some h, some g => X h g
  | _, _ => 0

def pad (D : Slice H G) : Slice (Option H) (Option G) where
  left := D.left.image some
  right := D.right.image some
  X := zeroPad D.X
  special := by
    rw [sum_image (Option.some_injective _).injOn]
    simp only [sum_image (Option.some_injective G).injOn]
    exact D.special
  row := by
    rintro (_|h)
    · simp [zeroPad]
    · rw [sum_image (Option.some_injective _).injOn]
      exact D.row h
  col := by
    rintro (_|g)
    · simp [zeroPad]
    · rw [sum_image (Option.some_injective _).injOn]
      exact D.col g
  bit := by
    rintro (_|h) (_|g) <;> first | exact Nat.zero_le _ | exact D.bit h g

def anchor (A : Grid.Axis I H) (i : I) (u : Node I H) (d : ℕ) : ℤ :=
  match u with
  | .signal (.inl h) | .delta (.inl h) => d + (Grid.offset (A.variant i h) : ℤ)
  | _ => d

def index (A : Grid.Axis I H) (i : I) (u : Node I H) (d : ℕ) (h : H) : ℤ :=
  anchor A i u d - Grid.offset (A.variant i h)

def width (A : Grid.Axis I H) (n : ℕ) : Option H → ℕ
  | none => 1
  | some h => A.period n h

def waitTime (A : Grid.Axis I H) (i : I) : Option H → ℕ
  | none => 1
  | some h => Grid.offset (A.variant i h)

theorem waitBound (A : Grid.Axis I H) (i : I) (h : Option H) : waitTime A i h ≤ 2 := by
  cases h <;> simp [waitTime,Grid.offset]
  split <;> decide

def delayed : Marker (Option H) → Marker (Option G) → Bool
  | .beta, .z | .delta _, .b => true
  | _, _ => false

def penalty (A : Grid.Axis I H) (n : ℕ) : Node I H → ℕ
  | .delta (.inl h) => A.period n h
  | .origin | .signal (.inr _) => 1
  | _ => 0

namespace Sheet

variable (D : Sheet A B n)

def window (i : I) (j : J) (u : Node I H) (d : ℕ) (v : Node J G) (e : ℕ) :=
  pad (D.R.slice i j (anchor A i u d) (anchor B j v e))

theorem window_X (i : I) (j : J) (u : Node I H) (d : ℕ)
    (v : Node J G) (e : ℕ) (h : H) (g : G) :
    (D.window i j u d v e).X (some h) (some g) =
      D.R.X h g (index A i u d h) (index B j v e g) := by
  simp only [window,pad,zeroPad,Rectangle.slice,D.eta,D.eta',index]

theorem congruent (h : H) (g : G) {x y x' y' : ℤ}
    (l : Int.ModEq (A.period n h) x x') (r : Int.ModEq (B.period n g) y y') :
    D.R.X h g x y = D.R.X h g x' y' := by
  rw [D.periodic h g x y,D.periodic h g x' y',show _ = _ from l,show _ = _ from r]

end Sheet
end CodeCompletion.GraphCode
