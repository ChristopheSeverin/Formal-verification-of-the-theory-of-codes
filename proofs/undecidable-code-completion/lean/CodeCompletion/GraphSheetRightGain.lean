module

public import CodeCompletion.GraphSheetRightDemand
public import CodeCompletion.LiftMultiple

/-! # Replacing the initial right private contribution by a stable column

At each active copy, the chosen signal is visible in the stable private
column with the same residue. Inverting the inner cycle at the actual
terminal arc changes its coefficient from the initial master to the
entire column. This is the signed contribution of the opposite correction.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Sheet

open Lift Lift.Cycle.Numbering Lift.Central Reading.Graph Finset ThreeWordCodes
open scoped Classical

variable {I J H G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}
    {v w : View} (D : Sheet A B n) (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "lo" => innerOrders A hn hl
local notation "ro" => innerOrders B hn hr
local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)
local notation "linkD" => D.link L R hn hl hr

variable [Nonempty I] [Nonempty J]
open ThreeWordCodes.WordSeries
open scoped ThreeWordCodes.WordSeries

variable [Fintype (Node J G)] [Fintype (Node I H)]

omit [Fintype (Node I H)] in
theorem choice_le (g : Copy B) (e : ℕ) (i : LateIndex lo) :
    D.rightChoice hn hl g e i ≤
      Lift.Central.L (linkD).rightTable (linkD).tx (copyColumn hn hr e g) i := by
  let y : Node J G := .signal (.inl g.val.1)
  let t := copyColumn hn hr e g
  let k : Fin ((ro).order y) := ⟨copyIndex B n e g,copyIndex_lt hn B e g⟩
  let z : NaturalIndex ro := ⟨y,k⟩
  have reach : reaches B t.site y := .inr rfl
  have eq : k = residue ro (R.route (zone false)) t.site t.idx y := by
    rw [← residue_iff,R.inner_charge false hn hr reach]
    change Nat.ModEq (B.period n g.val.1) (B.period n g.val.1 + k.val) k.val
    simp [Nat.ModEq]
  have stable : (linkD).rightTable.stable t z = 1 := by
    change ((RB).naturalColumns ro).stable t z = 1
    have pos := (RB).natural_stable ro t.site t.idx z
    rw [classify_section] at pos
    rw [pos,ite_eq_left ⟨(Represents.inner_allowed hn hr _ _).mpr reach,eq⟩]
  have le : (linkD).tx i z * (linkD).rightTable.stable t z ≤
      Lift.Central.L (linkD).rightTable (linkD).tx t i :=
    single_le_sum (f := fun a => (linkD).tx i a * (linkD).rightTable.stable t a)
      (fun _ _ => Nat.zero_le _) (mem_univ z)
  rw [stable,Nat.mul_one] at le
  exact (D.rightChoice_eq hn hl hr g e i k rfl).symm.le.trans le

theorem rightLoad_le (g : Copy B ⊕ J) (e : ℕ) (x : Word (Node I H)) :
    D.rightLoad L hn hl g e x ≤ D.rightCap L R hn hl hr g e x := by
  rcases g with a|j
  · simp only [rightCap,rightLoad,rightGate]
    split
    · exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (D.choice_le L R hn hl hr a e i)
    · exact Nat.le_refl _
  · exact Nat.zero_le _


theorem right_active (g : Copy B) (e : ℕ) (u : Node I H) (d : ℕ)
    (h : e < Grid.offset g.val.2) :
    ((LB).W lo ⋆ D.rightCap L R hn hl hr (.inl g) e) ((LB).arc u .origin d) +
      D.rightSupply L R hn hl hr (.inl g) e ((LB).arc u .origin d) = 1 := by
  let weight := Lift.Central.L (linkD).rightTable (linkD).tx (copyColumn hn hr e g)
  have he : D.rightCap L R hn hl hr (.inl g) e =
      (LB).weighted (fun i => i.1.1) (stored lo (penalty A n)) weight := by
    funext x
    simp [rightCap,rightGate,h,weight]
  rw [he,columns_actual,rightSupply,rightGate,ite_eq_left h,extend_terminal]
  exact (D.balanced L R hn hl hr).stable.G_identity (u,d) (copyColumn hn hr e g)

theorem right_active_gain (g : Copy B) (e : ℕ) (u : Node I H) (d : ℕ)
    (h : e < Grid.offset g.val.2) :
    let x := (LB).arc u .origin d
    Multiple.signed ((LB).P lo) (D.rightSupply L R hn hl hr (.inl g) e) x =
      (D.rightCap L R hn hl hr (.inl g) e x : ℤ) - (LB).P lo x := by
  let C := D.rightCap L R hn hl hr (.inl g) e
  let S := D.rightSupply L R hn hl hr (.inl g) e
  have inv : ∀ y, y <:+ (LB).arc u .origin d →
      ((LB).W lo ⋆ C) y + S y = 1 + ((LB).W lo ⋆ 0) y := by
    intro y hy
    obtain ⟨a,k,rfl⟩ := (LB).suffix_terminal u d hy
    have zero : ((LB).W lo ⋆ 0) ((LB).arc a .origin k) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨_,_,_,_,bad⟩ := conv_pos.mp pos
      exact (lt_irrefl 0) bad
    rw [zero,Nat.add_zero]
    exact D.right_active L R hn hl hr g e a k h
  have eq := Connector.eliminate ((LB).W_nil lo) ((LB).factor lo u d) inv
  simp only [C,S,Nat.mul_one,Pi.zero_apply,Nat.add_zero] at eq
  dsimp only [Multiple.signed]
  omega


theorem right_gain (g : Copy B ⊕ J) (e : ℕ) (u : Node I H) (d : ℕ) :
    let x := (LB).arc u .origin d
    let k := GraphCode.Continuation.delay false (A := B) (.signal g)
    Multiple.signed ((LB).P lo) (D.rightSupply L R hn hl hr g e) x =
      (D.rightCap L R hn hl hr g e x : ℤ) -
        ((if e < k then (LB).P lo x else (linkD).correctP x
          ((RB).arc (.signal (GraphCode.Continuation.forget g)) .origin (e-k)).reverse : ℕ) : ℤ) := by
  dsimp only
  split
  · rename_i h
    rcases g with a|j
    · exact D.right_active_gain L R hn hl hr a e u d h
    · exact (Nat.not_lt_zero e h).elim
  · rename_i h
    have inactive : ∀ f, rightGate g e f = 0 := by
      intro f
      rcases g with a|j
      · change ¬e < Grid.offset a.val.2 at h
        simp [rightGate,h]
      · rfl
    rw [Multiple.signed_right_zero _ (D.rightSupply L R hn hl hr g e) _ (fun _ _ => inactive _),rightCap,inactive,
      D.correctP_zero L R hn hl hr _ _ _ (.inr (.inr ⟨_,rfl⟩))]
    simp

end CodeCompletion.GraphCode.Sheet
