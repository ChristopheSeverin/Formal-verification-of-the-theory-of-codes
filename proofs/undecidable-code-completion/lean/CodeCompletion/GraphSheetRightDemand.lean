module

public import CodeCompletion.GraphSheetRight

/-! # Exact loss of the ordinary right row on an actual arc

The difference between stable and transient visibility at a right
start is a sum over all missing contacts. At the ordinary start a,
only exposed ordinary signals can be missing. Each such contact
uses the residue of its own copy, independently of the incident row.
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

theorem rightChoice_eq (g : Copy B) (e : ℕ) (i : LateIndex lo)
    (k : Fin ((ro).order (.signal (.inl g.val.1)))) (hk : k.val = copyIndex B n e g) :
    D.matrix hn hl hr i ⟨.signal (.inl g.val.1),k⟩ = D.rightChoice hn hl g e i := by
  obtain ⟨⟨x,r⟩,b⟩ := i
  cases b <;> rcases x with _|i|i|i|i|i|(h|i)|(h|i)
  all_goals try rfl
  simp [matrix,mark,delayed,Slice.entry,rightChoice,atRow,D.window_X,index,anchor,hk]

variable [Fintype (Node J G)]

def missingContact (i : LateIndex lo) (u : Node J G) (e : ℕ) (y : Node J G) :=
  D.matrix hn hl hr i ⟨y,residue ro (R.route (zone false)) u e y⟩ *
    early e (innerCost false B n u y)


theorem loss_sum (i : LateIndex lo) (u : Node J G) (e : ℕ) :
    Px (linkD).rightTable (linkD).tx i (u,e) =
      ∑ y ∈ univ.filter (reaches B u), D.missingContact R hn hl hr i u e y := by
  let f (z : NaturalIndex ro) := D.matrix hn hl hr i z *
    early e (charge ro (R.route (zone false)) u z.1)
  have miss :
      (∑ z, ((RB).naturalColumns ro).stable (classify ro (u,e)) z * f z) =
        ∑ y ∈ univ.filter (reaches B u), D.missingContact R hn hl hr i u e y := by
    rw [natural_sum]
    simp only [Represents.inner_allowed hn hr]
    exact sum_congr rfl fun y hy => by
      simp only [f,missingContact,R.inner_charge false hn hr (mem_filter.mp hy).2]
  rw [← miss,Px]
  apply Nat.sub_eq_of_eq_add
  unfold Lift.Central.L Tw
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  change D.matrix hn hl hr i z * ((RB).naturalColumns ro).stable (classify ro (u,e)) z =
    ((RB).naturalColumns ro).stable (classify ro (u,e)) z * f z +
    D.matrix hn hl hr i z * ((RB).naturalColumns ro).actual (u,e) z
  rw [natural_actual]
  unfold f early
  split <;> simp [mul_comm]


omit [Nonempty J] in
theorem sum_copies [Fintype (Copy B ⊕ J)] (j : J) (f : Node J G → ℕ)
    (hm : f (.m j) = 0) (ha : f (.a j) = 0) :
    (∑ y ∈ univ.filter (reaches B (.a j)), f y) =
      ∑ a ∈ univ.filter (hits (outerAxis B) j), f (.signal (Continuation.forget a)) := by
  let V := univ.filter (hits (outerAxis B) j)
  let p : Copy B ⊕ J → Node J G := fun a => .signal (Continuation.forget a)
  have inj : Set.InjOn p V := fun a ha b hb e =>
    Continuation.hits_inj j (mem_filter.mp ha).2 (mem_filter.mp hb).2 (Cycle.Vertex.signal.inj e)
  rw [← show (∑ y ∈ V.image p, f y) = ∑ a ∈ V, f (.signal (Continuation.forget a)) from sum_image inj]
  symm
  apply sum_subset
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,.inr (.inr ⟨_,(Continuation.hits_iff j _).mpr
      ⟨a,(mem_filter.mp ha).2,rfl⟩,rfl⟩)⟩
  · intro y hy no
    rcases (mem_filter.mp hy).2 with rfl|rfl|⟨t,ht,rfl⟩
    · exact hm
    · exact ha
    obtain ⟨a,h,rfl⟩ := (Continuation.hits_iff j t).mp ht
    exact (no (mem_image_of_mem p (show a ∈ V from mem_filter.mpr ⟨mem_univ _,h⟩))).elim

variable [Fintype (Copy B ⊕ J)]

theorem demand_row (i : LateIndex lo) (j : J) (e : ℕ) :
    Px (linkD).rightTable (linkD).tx i (.a j,e) =
      ∑ a ∈ univ.filter (hits (outerAxis B) j),
        rightGate a e (fun g => D.rightChoice hn hl g e i) := by
  rw [D.loss_sum L R hn hl hr,sum_copies j]
  · apply sum_congr rfl
    rintro (g|t) h
    · have h' := (mem_outerAxis B j g).mp (mem_filter.mp h).2
      have idx := copyIndex_residue R hn hr e g j h'
      simp only [missingContact,Continuation.forget,innerCost,h'.2,
        D.rightChoice_eq hn hl hr g e i _ idx.symm,early,rightGate]
      split <;> simp
    · simp [missingContact,Continuation.forget,innerCost,early,rightGate]
  · simp [missingContact,innerCost,early]
  · simp [missingContact,innerCost,early]


variable [Fintype (Node I H)]

theorem rightLoad_sum (e : ℕ) (x : Word (Node I H)) (j : J) :
    (∑ a ∈ univ.filter (hits (outerAxis B) j), D.rightLoad L hn hl a e x) =
      (linkD).correctP x ((RB).arc (.a j) .origin e).reverse := by
  change _ = (linkD).correctP x ((linkD).R.arc (.a j) .origin e).reverse
  rw [Link.correctP,List.reverse_reverse]
  simp only [weighted,extend_terminal,D.demand_row L R hn hl hr,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  rintro (g|t) _
  · by_cases h : e < Grid.offset g.val.2
    · simp only [rightLoad,rightGate,h,ite_true]; rfl
    · simp [rightLoad,rightGate,h]
  · simp [rightLoad,rightGate]

omit [Fintype (Copy B ⊕ J)] in
theorem correctP_zero (e : ℕ) (x : Word (Node I H)) (u : Node J G)
    (hu : u = .origin ∨ (∃ j, u = .z j ∨ u = .c j) ∨ ∃ s, u = .signal s) :
    (linkD).correctP x ((RB).arc u .origin e).reverse = 0 := by
  have hc : ∀ y, innerCost false B n u y = 0 := by
    intro y
    rcases hu with rfl|⟨j,rfl|rfl⟩|⟨s,rfl⟩ <;> rfl
  change (linkD).correctP x ((linkD).R.arc u .origin e).reverse = 0
  simp [Link.correctP,weighted,extend_terminal,D.loss_sum L R hn hl hr,
    missingContact,hc,early]

end CodeCompletion.GraphCode.Sheet
