module

public import CodeCompletion.PanelsComplete
public import CodeCompletion.GraphExact
public import CodeCompletion.Slices
public import CodeCompletion.ReadingGraphWords
public import CodeCompletion.LiftEncoding

/-! # The finite completion problem

The reduction computes the entire binary instance. Its necessity direction
is unconditional. The remaining obligation in statement_of_build is the
construction of the global finite path factors on positive instances.
-/

@[expose] public section
noncomputable section

namespace CodeCompletion

open SubalgebraFreeness Universal Clock Encoding ThreeWordCodes

/-- Finite initial program and tape simulation for the universal input. -/
abbrev program (m : ℕ) := Post.rule machine (Universal.input m)

/-- The input is the natural number m. The sizes of the two cycles are
unbounded existential witnesses. -/
def Feasible (m : ℕ) : Prop :=
  ∃ (i j : ℕ) (_ : NeZero i) (_ : NeZero j), Nonempty (System (Fin i) (Fin j) (program m))

theorem feasible_iff (m : ℕ) : Feasible m ↔ Halts m := by
  constructor
  · rintro ⟨i,j,hi,hj,⟨W⟩⟩
    exact Post.halts_of_system machine (Universal.input m) W
  · intro hm
    obtain ⟨n,hn,W⟩ := (Post.cyclic_iff_halts machine (Universal.input m)).mpr hm
    exact ⟨n,n,hn,hn,W⟩

theorem masked_systems_not_coRE : ¬ REPred fun m => ¬ Feasible m := by
  intro h
  exact no_negative_search (h.of_eq fun m => not_congr (feasible_iff m))

theorem masked_systems_undecidable : ¬ ComputablePred Feasible :=
  fun h => masked_systems_not_coRE h.not.to_re

/-- The actual finite Boolean table for the input number. -/
def inputTable (m : ℕ) := Post.table machine (Universal.input m)

theorem table_not_coRE : ¬ REPred fun m => ¬ Post.Satisfiable (inputTable m) := by
  intro h
  exact no_negative_search (h.of_eq fun m =>
    not_congr (Post.table_iff_halts machine (Universal.input m)))

theorem table_undecidable :
    ¬ ComputablePred fun m => Post.Satisfiable (inputTable m) :=
  fun h => table_not_coRE h.not.to_re

/-- The graph and the rectangular data for one instance. -/
structure Diagram where
  plan : Plan
  I : Type
  J : Type
  H : Type
  G : Type
  rows : Finite I
  cols : Finite J
  leftSignals : Finite H
  rightSignals : Finite G
  A : Grid.Axis I H
  B : Grid.Axis J G
  pins : H → G → Prop
  V : Type
  U : Type
  leftCopies : Finite V
  rightCopies : Finite U
  left : Reading.Graph.Side A V
  right : Reading.Graph.Side B U
  labels : Reading.Graph.Labels left
  labels' : Reading.Graph.Labels right
  central : List Bool
  required : ∀ w, Reading.Graph.Required labels labels' central pins w → w ∈ plan.words

namespace Diagram

variable (d : Diagram)

/-- The order and cut tests are consequences of the word inclusions.
This implication has no hypothesis about any reading in the completion. -/
theorem solves_of_completion (hc : Completable d.plan.words) :
    ∃ D : Grid.Data d.A d.B, D.Solves d.pins := by
  obtain ⟨M,sub,hm⟩ := hc
  have guard := d.plan.guards_mem (M := ↑M) sub
  exact Reading.Graph.solves_of_required d.labels d.labels' (x := d.central) hm
    (Finset.finite_toSet M) guard (fun w hw => sub w (d.required w hw))

/-- The local factors are needed only on the original edge alphabet.
The conditions are coefficient inequalities on composable paths, plus
the two label inequalities for the missing prefixes and suffixes. -/
structure Factors where
  compose : Fin d.plan.size → Fin d.plan.size → Prop
  P : Set (List (Fin d.plan.size))
  Q : Set (List (Fin d.plan.size))
  paths : ∀ w ∈ P, w.IsChain compose
  qpaths : ∀ w ∈ Q, w.IsChain compose
  p0 : [] ∈ P
  q0 : [] ∈ Q
  fp : P.Finite
  fq : Q.Finite
  r : Fin d.plan.size → ℤ
  t : Fin d.plan.size → ℤ
  labels : Lift.Labels P Q r t
  positive : ∀ w, w ≠ [] → w.IsChain compose → Lift.Good (Lift.poly P) (Lift.poly Q) w
  strict : ∀ w ∈ d.plan.paths, w ∈ Lift.positivePaths compose P Q

theorem complete_of_factors (C : d.Factors) : Completable d.plan.words :=
  graph_complete (Lift.edge_certificate C.paths C.qpaths C.p0 C.q0 C.fp C.fq
    C.labels C.positive) C.strict

/-- The construction only requires a periodic family of binary matrices
with the specific incidences and delays, and the prescribed origins. -/
structure Central (n : ℕ) where
  R : Lift.Central.Rectangle d.I d.J d.H d.G
  left : R.left = d.A.row
  right : R.right = d.B.row
  eta : ∀ i h, R.eta i h = Grid.offset (d.A.variant i h)
  eta' : ∀ j g, R.eta' j g = Grid.offset (d.B.variant j g)
  periodic : ∀ h g x y, R.X h g x y =
    R.X h g (x % (d.A.period n h : ℤ)) (y % (d.B.period n g : ℤ))
  prescribed : ∀ h g, d.pins h g → R.X h g 0 0 = 1

def toCentral {n : ℕ} [NeZero n] {P : Grid.Physical d.A d.B n} (hp : P.Exact d.pins) :
    d.Central n where
  R := P.data.central (P.solves hp) d.A.special d.B.special d.left.used d.right.used
  left := rfl
  right := rfl
  eta _ _ := rfl
  eta' _ _ := rfl
  periodic h g x y := congrArg Reading.indicator (propext (P.data.periodic h g x y))
  prescribed h g p := by
    change Reading.indicator (P.data.F h g 0 0) = 1
    simp [Reading.indicator,(P.solves hp).1 h g p]

def Build : Prop :=
  ∀ n : ℕ, 2 ≤ n → d.Central n → Nonempty d.Factors

end Diagram

open Clock.Post.Effective

/-- The order on each of the four cycles and the numbering of the
edges are left free. The two axes and the pins are completely fixed by
the instructions. -/
structure Realization (e : Instructions) where
  plan : Plan
  left : Reading.Graph.Layout (Links.A e)
  right : Reading.Graph.Layout (Links.B e)
  central : List Bool
  prescriptions : ∀ w, w ∈ plan.words ↔
    w = [true] ∨ w = [false,false] ∨ w = false :: List.replicate (plan.size+1) true ∨
    Reading.Graph.Required left.labels right.labels central (Links.origin e) w

namespace Realization
variable {e : Instructions} (F : Realization e)

def diagram : Diagram where
  plan := F.plan
  I := Links.AxisI e
  J := Links.AxisJ e
  H := Links.AxisH e
  G := Links.AxisG e
  rows := inferInstance
  cols := inferInstance
  leftSignals := inferInstance
  rightSignals := inferInstance
  A := Links.A e
  B := Links.B e
  pins := Links.origin e
  V := Reading.Graph.Copy (Links.A e)
  U := Reading.Graph.Copy (Links.B e)
  leftCopies := inferInstance
  rightCopies := inferInstance
  left := F.left.side
  right := F.right.side
  labels := F.left.labels
  labels' := F.right.labels
  central := F.central
  required w h := (F.prescriptions w).mpr (.inr (.inr (.inr h)))

/-- There is no assumption about decoding a completion. -/
theorem necessary (h : Completable F.plan.words) : Solvable e := by
  obtain ⟨P,hP⟩ := F.diagram.solves_of_completion h
  exact Links.sound (e := e) P hP

/-- The selected realization uses the primitive recursive graph compiler. -/
def compiled (e : Instructions) : Realization e where
  plan := GraphCode.plan e
  left := GraphCode.layout true (GraphCode.left e) (GraphCode.normalized_ok _)
  right := GraphCode.layout false (GraphCode.right e) (GraphCode.normalized_ok _)
  central := GraphCode.center
  prescriptions w := by
    rw [GraphCode.plan,GraphCode.words]
    apply or_congr_right
    apply or_congr_right
    apply or_congr_right
    exact GraphCode.prescriptions (GraphCode.left e) (GraphCode.right e)
        (GraphCode.normalized_ok _) (GraphCode.normalized_ok _) (GraphCode.mem_pins e) w

theorem exists_graph (e : Instructions) : Nonempty (Realization e) := ⟨compiled e⟩

theorem halts_of_completion {m : ℕ} (R : Realization (instructions m))
    (h : Completable R.plan.words) : Halts m :=
  (instructions_iff m).mp (R.necessary h)

/-- The order-independent grid construction supplies the central
equations of the converse, with all prescribed bit origins. -/
theorem sufficient {m : ℕ} (R : Realization (instructions m))
    (hb : R.diagram.Build) (h : Halts m) : Completable R.plan.words := by
  obtain ⟨n,hn,le,P,hP⟩ := Links.special_of_halts h
  exact R.diagram.complete_of_factors (hb n le (R.diagram.toCentral hP)).some

theorem completion_iff {m : ℕ} (R : Realization (instructions m))
    (hb : R.diagram.Build) : Completable R.plan.words ↔ Halts m :=
  ⟨R.halts_of_completion, R.sufficient hb⟩

end Realization

/-- Conditional reduction. All construction obligations are explicit.
The conclusion includes the code promise and every finite alphabet of
cardinality at least two. -/
theorem statement_of_diagrams (d : ∀ m, Realization (instructions m))
    (effective : Computable fun m => (d m).plan.description)
    (build : ∀ m, (d m).diagram.Build) : Statement :=
  statement_of_binary (Plan.effective (P := fun m => (d m).plan) effective)
    (fun _ => one_mem _) (fun m => (d m).halts_of_completion)
    (fun m => (d m).sufficient (build m))

/-- The binary compiler is primitive recursive even before the code test. -/
def instanceWords (m : ℕ) := (Realization.compiled (instructions m)).plan.words

theorem instance_prim : Primrec instanceWords := GraphCode.compiled_prim

theorem halts_of_completable {m : ℕ} (h : Completable (instanceWords m)) : Halts m :=
  (Realization.compiled (instructions m)).halts_of_completion h

/-- Only the global path-factor construction remains. All data of the
instance, including the list of numbered prescriptions, are fixed. -/
theorem statement_of_build
    (build : ∀ m, (Realization.compiled (instructions m)).diagram.Build) : Statement :=
  statement_of_diagrams (fun m => Realization.compiled (instructions m))
    (GraphCode.plan_prim.to_comp.comp instructions_prim.to_comp) build

end CodeCompletion
