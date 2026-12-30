module

public import CodeCompletion.Lift

/-! # The finite check of the lifting labels

The endpoint classes forget row numbers, delays and the distinction between an
ordinary signal and its copies. The last theorem takes *containments* of the
actual defects in these classes as hypotheses. It checks the label inequalities
for every class, including the side reversal, transfers, corrections and probes.
-/

@[expose] public section

namespace CodeCompletion.Lift

open ThreeWordCodes

/-- Types of vertices in a single cycle. -/
inductive Phase
  | origin | m | f | delta | c | b | a | z | beta | h
  deriving DecidableEq

/-- A vertex after forgetting indices. -/
inductive Place
  | left (p : Phase)
  | right (p : Phase)
  | source
  | sink

/-- The two columns at each phase, in global direction. -/
def labels : Place → ℤ × ℤ
  | .left .origin | .left .m | .left .delta => (2,2)
  | .left .f => (1,2)
  | .left .c => (0,2)
  | .left .b | .left .beta => (0,0)
  | .left .a => (2,0)
  | .left .z => (0,-1)
  | .left .h => (1,0)
  | .right .origin | .right .m | .right .f | .right .delta => (2,1)
  | .right .c => (2,0)
  | .right .b | .right .beta | .right .h => (1,0)
  | .right .a => (1,1)
  | .right .z => (0,0)
  | .source => (-2,0)
  | .sink => (0,-1)

def rk (p : Place) : ℤ := (labels p).1

def tk (p : Place) : ℤ := (labels p).2

def Master : Phase → Prop
  | .origin | .m | .f | .delta | .c => True
  | _ => False

/-- In local direction. The transfer from outer b to inner a is
included in the second case. -/
inductive LocalP : Phase → Phase → Prop
  | masters {u v : Phase} : Master u → Master v → LocalP u v
  | block {v : Phase} : v ∈ [.a,.b,.h,.beta] → LocalP .b v

/-- Local right defects in a cycle or across the transfer. -/
inductive LocalQ : Phase → Phase → Prop
  | row {u v : Phase} : u ∈ [.m,.a] → v ∈ [.a,.h,.beta] → LocalQ u v
  | ordinary : LocalQ .delta .h
  | control : LocalQ .f .beta
  | block : LocalQ .b .z

/-- Central losses and the extra terms from the right attachment. -/
inductive AcrossP : Phase → Phase → Prop
  | signal {v : Phase} : v ∈ [.m,.a,.delta] → AcrossP .h v
  | toM {u : Phase} : u ∈ [.c,.z] → AcrossP u .m
  | toB {u : Phase} : u ∈ [.beta,.c,.z] → AcrossP u .b
  | control : AcrossP .f .f

/-- Central deficits and corrections through either or both transfers. -/
inductive AcrossQ : Phase → Phase → Prop
  | high {u v : Phase} : u ∈ [.m,.a,.delta] → AcrossQ u v
  | low {u v : Phase} : u ∈ [.f,.h] → v ∈ [.b,.c] → AcrossQ u v

inductive LeftClass : Place → Place → Prop
  | localLeft {u v : Phase} : LocalP u v → LeftClass (.left u) (.left v)
  | localRight {u v : Phase} : LocalQ u v → LeftClass (.right v) (.right u)
  | central {u v : Phase} : AcrossP u v → LeftClass (.left u) (.right v)
  | probe {v : Phase} : LeftClass .source (.right v)

inductive RightClass : Place → Place → Prop
  | localLeft {u v : Phase} : LocalQ u v → RightClass (.left u) (.left v)
  | localRight {u v : Phase} : LocalP u v → RightClass (.right v) (.right u)
  | central {u v : Phase} : AcrossQ u v → RightClass (.left u) (.right v)
  | probe {u : Phase} : RightClass (.left u) .sink

variable {u v : Phase}

theorem LocalP.valid (h : LocalP u v) :
    rk (.left u) ≤ tk (.left v) ∧ tk (.right u) < rk (.right v) := by
  cases h with
  | @masters u v hu hv =>
    have lu : rk (.left u) ≤ 2 := by cases u <;> decide
    have lv : tk (.left v) = 2 := by cases v <;> simp_all [Master,tk,labels]
    have ru : tk (.right u) < 2 := by cases u <;> decide
    have rv : rk (.right v) = 2 := by cases v <;> simp_all [Master,rk,labels]
    rw [lv,rv]
    exact ⟨lu,ru⟩
  | block hv =>
    simp at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide

theorem LocalQ.valid (h : LocalQ u v) :
    tk (.left v) < rk (.left u) ∧ rk (.right v) ≤ tk (.right u) := by
  cases h with
  | row hu hv =>
    simp at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
  | _ => decide

theorem AcrossP.valid (h : AcrossP u v) : rk (.left u) ≤ tk (.right v) := by
  cases h with
  | signal hv =>
    simp at hv
    rcases hv with rfl | rfl | rfl <;> decide
  | toM hu =>
    simp at hu
    rcases hu with rfl | rfl <;> decide
  | toB hu =>
    simp at hu
    rcases hu with rfl | rfl | rfl <;> decide
  | control => decide

theorem AcrossQ.valid (h : AcrossQ u v) : tk (.right v) < rk (.left u) := by
  cases h with
  | high hu =>
    have bound : tk (.right v) < 2 := by cases v <;> decide
    simp at hu
    rcases hu with rfl | rfl | rfl <;> exact bound
  | low hu hv =>
    simp at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

theorem LeftClass.valid {x y : Place} (h : LeftClass x y) : rk x ≤ tk y := by
  cases h with
  | localLeft p => exact p.valid.1
  | localRight q => exact q.valid.2
  | central p => exact p.valid
  | @probe v => cases v <;> decide

theorem RightClass.valid {x y : Place} (h : RightClass x y) : tk y < rk x := by
  cases h with
  | localLeft q => exact q.valid.1
  | localRight p => exact p.valid.2
  | central q => exact q.valid
  | @probe u => cases u <;> decide

variable {E : Type*} {P Q : Set (Word E)}

/-- Check the lifting inequalities using only the endpoint classes.
`src` and `dst` record the types of the source and target of each edge. -/
theorem labels_of_classes (src dst : E → Place)
    (left : ∀ (u : Word E) (a i : E), u ++ [a] ∈ P → u ∉ P →
      (u ++ [a]).head? = some i → LeftClass (src i) (dst a))
    (right : ∀ (u : Word E) (a i : E), a :: u ∈ Q → u ∉ Q →
      (a :: u).getLast? = some i → RightClass (src a) (dst i)) :
    Labels P Q (rk ∘ src) (tk ∘ dst) where
  left u a i hp hn hi := (left u a i hp hn hi).valid
  right u a i hp hn hi := (right u a i hp hn hi).valid

end CodeCompletion.Lift
