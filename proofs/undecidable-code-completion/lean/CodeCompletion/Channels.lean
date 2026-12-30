module

public import CodeCompletion.Observations
public import CodeCompletion.ClockTable
public import CodeCompletion.Rectangles

/-! # From rectangle observations to a finite Boolean table

The readout on a line uses the two variants of a fixed signal. The other
signal can change at each arrow. We build the two real masks once, then
reuse them in every arrow, including the continuation of each arrow.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion.Grid

open Clock Clock.Post

variable {I J H G : Type} {A : Axis I H} {B : Axis J G} {n m : ℕ} [NeZero n] [NeZero m]

/-- On one axis, group together all observations available from a common signal. -/
structure Channel (n : ℕ) [NeZero n] (G : Type) where
  mask : Bool → Fin n → ℝ
  pairs : G → Bool → Fin n → ℝ
  input : G → Fin n → ℝ
  read : ∀ g s, conv (mask s) (input g) = pairs g s

namespace Channel

variable (C : Channel n G)

def Link (a b : Fin n → Bool) : Prop :=
  ∃ g, C.pairs g false = (fun i => value (a i)) ∧ C.pairs g true = (fun i => value (b i))

def Next (a b : Fin n → Bool) : Prop :=
  C.Link a b ∧ ∃ c, C.Link b c

theorem signal {a b : Fin n → Bool} (h : C.Link a b) :
    ∃ f, conv (C.mask false) f = (fun i => value (a i)) ∧
         conv (C.mask true) f = (fun i => value (b i)) := by
  obtain ⟨g,e₁,e₂⟩ := h
  exact ⟨C.input g, (C.read g false).trans e₁, (C.read g true).trans e₂⟩

def common (one : C.Link (fun _ => true) (fun _ => true)) : Masks (Fin n) where
  A := C.mask false
  B := C.mask true
  constant := by simpa only [value_true] using C.signal one

omit [NeZero n] in
theorem binary (a : Fin n → Bool) : Binary fun i => value (a i) := by
  intro i
  cases e : a i <;> simp [Bit]

theorem arrow {a b : Fin n → Bool} (h : C.Next a b)
    {M : Masks (Fin n)} (left : M.A = C.mask false) (right : M.B = C.mask true) :
    M.Arrow (fun i => value (a i)) (fun i => value (b i)) := by
  obtain ⟨hab,c,hbc⟩ := h
  obtain ⟨f,fa,fb⟩ := C.signal hab
  obtain ⟨g,gb,gc⟩ := C.signal hbc
  rw [← left] at fa gb
  rw [← right] at fb gc
  exact ⟨⟨f,g,fa.symm ▸ binary a,fb.symm ▸ binary b,gc.symm ▸ binary c,fb.trans gb.symm⟩,fa,fb⟩

end Channel

namespace Data

variable (D : Data A B)

def rowChannel (h : H) (d : D.U.n h ∣ n) (y : Fin m) : Channel n G where
  mask s := liftMask n _ (D.U.mask h s)
  pairs g s x := D.weight h g s false x.val y.val
  input g x := D.horizontalInput h g false y.val x.val
  read g s := funext fun x => D.horizontal h g s false d x y.val

def colChannel (g : G) (d : D.V.n g ∣ m) (x : Fin n) : Channel m H where
  mask t := liftMask m _ (D.V.mask g t)
  pairs h t y := D.weight h g false t x.val y.val
  input h y := D.verticalInput h g false x.val y.val
  read h t := funext fun y => D.vertical h g false t d x.val y

end Data

variable {K : Type}

/-- Wire pairs for the horizontal arrows in the finite table. -/
inductive Along : Wire K → Wire K → Prop
  | start : Along (.inl .u) (.inl .ux)
  | diag : Along (.inl .e) (.inl .ex)
  | fixed : Along (.inl .ey) (.inl .e)
  | order : Along (.inl .l) (.inl .lx)
  | prev (k : K) : Along (.inr (.prev,k)) (.inr (.here,k))
  | succ (k : K) : Along (.inr (.here,k)) (.inr (.succ,k))

inductive Across : Wire K → Wire K → Prop
  | start : Across (.inl .v) (.inl .vy)
  | diag : Across (.inl .e) (.inl .ey)
  | order : Across (.inl .l) (.inl .ly)
  | future (k : K) : Across (.inr (.here,k)) (.inr (.future,k))

/-- The diagonal equations required of a grid. The only witnesses in the
local relation are selector variables. Each link states equalities of
two observed sums to bits. -/
structure Readout (D : Data A B) (T : Finset (Wire K → Bool))
    (n m : ℕ) [NeZero n] [NeZero m] where
  h : H
  g : G
  horizontal : D.U.n h ∣ n
  vertical : D.V.n g ∣ m
  oneX : (D.rowChannel h horizontal (0 : Fin m)).Link (fun _ => true) (fun _ => true)
  oneY : (D.colChannel g vertical (0 : Fin n)).Link (fun _ => true) (fun _ => true)
  bits : Fin n → Fin m → Wire K → Bool
  u : Fin n → Bool
  v : Fin m → Bool
  hu : ∃ i, u i
  hv : ∃ j, v j
  markU : ∀ i j, bits i j (.inl .u) = u i
  markV : ∀ i j, bits i j (.inl .v) = v j
  select : ∀ i j, ∃ s : (Wire K → Bool) → ℕ, (∑ a ∈ T, s a) = 1 ∧
    ∀ w, (bits i j w).toNat + (∑ a ∈ T, if a w then 0 else s a) = 1
  rows : ∀ w z, Along w z → ∀ j, (D.rowChannel h horizontal j).Next
    (fun i => bits i j w) (fun i => bits i j z)
  cols : ∀ w z, Across w z → ∀ i, (D.colChannel g vertical i).Next
    (fun j => bits i j w) (fun j => bits i j z)

namespace Readout

variable {D : Data A B} {T : Finset (Wire K → Bool)}
variable (W : Readout D T n m)

def X := (D.rowChannel W.h W.horizontal (0 : Fin m)).common W.oneX
def Y := (D.colChannel W.g W.vertical (0 : Fin n)).common W.oneY

theorem along {w z : Wire K} (e : Along w z) (j : Fin m) :
    W.X.Arrow (fun i => value (W.bits i j w)) (fun i => value (W.bits i j z)) :=
  (D.rowChannel W.h W.horizontal j).arrow (W.rows _ _ e j) rfl rfl

theorem across {w z : Wire K} (e : Across w z) (i : Fin n) :
    W.Y.Arrow (fun j => value (W.bits i j w)) (fun j => value (W.bits i j z)) :=
  (D.colChannel W.g W.vertical i).arrow (W.cols _ _ e i) rfl rfl

def solution : Solution (Fin n) (Fin m) T where
  X := W.X
  Y := W.Y
  bits := W.bits
  member i j := (Rectangles.truth_table T _).mpr (W.select i j)
  u := W.u
  v := W.v
  hu := W.hu
  hv := W.hv
  firstU := W.markU
  firstV := W.markV
  au j := by simpa only [W.markU] using W.along .start j
  av i := by simpa only [W.markV] using W.across .start i
  ex := W.along .diag
  ey := W.across .diag
  fixed := W.along .fixed
  lx := W.along .order
  ly := W.across .order
  prev j k := W.along (.prev k) j
  succ j k := W.along (.succ k) j
  future i k := W.across (.future k) i

include W in
theorem satisfiable : Satisfiable T := ⟨n,m,inferInstance,inferInstance,⟨W.solution⟩⟩

end Readout
end CodeCompletion.Grid
