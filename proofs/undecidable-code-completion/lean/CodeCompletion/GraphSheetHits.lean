module

public import CodeCompletion.GraphSheetEvaluation
public import CodeCompletion.GraphSupportGraph

/-! # The prescribed contacts and pins occur at their literal delays -/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Sheet

open Reading Grid.Replicate Grid.Replicate.Blocks Lift.Cycle.Numbering

variable {I J H G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}
    {v w : View} [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "lo" => innerOrders A hn hl
local notation "ro" => innerOrders B hn hr

def firstIndex (o : Lift.Cycle.Orders I (H ⊕ I)) (u : Node I H) : NaturalIndex o :=
  ⟨u,⟨0,order_pos o _⟩⟩

theorem first_hit (u : Phase I H) (s : Phase J G) (d : ℕ)
    (h : let x := vertexPhase.symm u
         let y := vertexPhase.symm s
         0 < (D.atRow x 0 y 0).entry (mark x) (mark y))
    (e : let x := vertexPhase.symm u
         let y := vertexPhase.symm s
         stored lo (penalty A n) (firstIndex lo x,delayed (mark x) (mark y)) = d) :
    LinkHit (D.link L R hn hl hr) u d s := by
  let x := vertexPhase.symm u
  let y := vertexPhase.symm s
  let i : LateIndex lo := (firstIndex lo x, delayed (mark x) (mark y))
  let j := firstIndex ro y
  refine ⟨i,j,?_,rfl,e,rfl,rfl⟩
  change 0 < D.matrix hn hl hr i j
  rw [matrix,ite_eq_left (show i.2 = delayed (mark i.1.1) (mark j.1) from rfl)]
  exact h

theorem contacts (i : I) (j : J) (u : Phase I H) (d : ℕ) (s : Phase J G)
    (h : Phase.Contact i j u d s) : LinkHit (D.link L R hn hl hr) u d s := by
  apply D.first_hit L R hn hl hr
  · cases h <;> exact Nat.one_pos
  · cases h <;> rfl

theorem pin (h : H) (g : G) (p : D.R.X h g 0 0 = 1) :
    LinkHit (D.link L R hn hl hr) (.signal h) 0 (.signal g) := by
  apply D.first_hit L R hn hl hr
  · let x : Node I H := .signal (.inl h)
    let y : Node J G := .signal (.inl g)
    change 0 < (D.atRow x 0 y 0).X (some h) (some g)
    rw [atRow,window_X]
    simp [x,y,index,anchor,p]
  · rfl

end CodeCompletion.GraphCode.Sheet
