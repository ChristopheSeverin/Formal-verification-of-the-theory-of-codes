module

public import CodeCompletion.PanelsComplete
public import CodeCompletion.GraphNetworkComplete
public import CodeCompletion.Slices
public import CodeCompletion.ReadingGraphWords
public import CodeCompletion.LiftEncoding

/-! # The finite completion problem

The binary instance is primitive recursive. Its finite maximal
completions exist exactly on the halting inputs. The last two theorems
exclude negative semidecision, hence also decision, on the code promise.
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
structure Factors extends Lift.Factors (Fin d.plan.size) where
  strict : ∀ w ∈ d.plan.paths, w ∈ Lift.positivePaths compose P Q

theorem complete_of_factors (C : d.Factors) : Completable d.plan.words :=
  graph_complete (Lift.edge_certificate C.paths C.qpaths C.p0 C.q0 C.fp C.fq
    C.labels C.positive) C.strict

/-- The construction only requires a periodic family of binary matrices
with the specific incidences and delays, and the prescribed origins. -/
structure Central (n : ℕ) extends GraphCode.Sheet d.A d.B n where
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

/-- Reduction for a computable family of diagrams.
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

/-- Reduction for the fixed family of numbered instructions. -/
theorem statement_of_build
    (build : ∀ m, (Realization.compiled (instructions m)).diagram.Build) : Statement :=
  statement_of_diagrams (fun m => Realization.compiled (instructions m))
    (GraphCode.plan_prim.to_comp.comp instructions_prim.to_comp) build

namespace GraphCode

open Clock.Post.Effective.Links
open Lift.Cycle.Numbering (Column)

/-- Realizing all the tables on the four-cycle alphabet suffices.
The prescribed support is a consequence of the local tables. -/
def Assembly (e : Instructions) : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (D : Sheet (Links.A e) (Links.B e) n),
    (∀ h g, Links.origin e h g → D.R.X h g 0 0 = 1) →
    ∀ [Nonempty (AxisI e)] [Nonempty (AxisJ e)]
      [Fintype (Node (AxisI e) (AxisH e))] [Fintype (Node (AxisJ e) (AxisG e))]
      [Fintype (Node (AxisI e) (Reading.Graph.Copy (Links.A e)))]
      [Fintype (Node (AxisJ e) (Reading.Graph.Copy (Links.B e)))]
      [Fintype (Column (outerOrders (Links.A e)))]
      [Fintype (Column (outerOrders (Links.B e)))]
      [Fintype (Column (innerOrders (Links.B e) hn (right_first e)))],
    ∃ F : Lift.Factors (Edges e), Tables D (left e) (right e) hn (left_first e) (right_first e)
      F.compose F.P F.Q

theorem build_of_assembly {e : Instructions} (h : Assembly e) :
    (Realization.compiled e).diagram.Build := by
  intro n hn C
  let _ : Nonempty (AxisI e) := ⟨.inl (markRow e false),fun _ => false⟩
  let _ : Nonempty (AxisJ e) := ⟨.inl (markRow e true),fun _ => false⟩
  let _ := ((left e).numbering .left).vertex_finite
  let _ := ((right e).numbering .right).vertex_finite
  let _ := ((left e).outer.numbering .outer).vertex_finite
  let _ := ((right e).outer.numbering .outer).vertex_finite
  let _ := Fintype.ofFinite (Node (AxisI e) (AxisH e))
  let _ := Fintype.ofFinite (Node (AxisJ e) (AxisG e))
  let _ := Fintype.ofFinite (Node (AxisI e) (Reading.Graph.Copy (Links.A e)))
  let _ := Fintype.ofFinite (Node (AxisJ e) (Reading.Graph.Copy (Links.B e)))
  let _ := Fintype.ofFinite (Column (outerOrders (Links.A e)))
  let _ := Fintype.ofFinite (Column (outerOrders (Links.B e)))
  let _ := Fintype.ofFinite (Column (innerOrders (Links.B e) hn (right_first e)))
  obtain ⟨F,T⟩ := h n hn C.toSheet C.prescribed
  obtain ⟨D,support⟩ := bound_generators F
    (Tables.generators _ _ _ _ _ _ T C.prescribed)
  exact ⟨⟨D,support⟩⟩

end GraphCode

theorem statement_of_assembly
    (build : ∀ m, GraphCode.Assembly (instructions m)) : Statement :=
  statement_of_build fun m => GraphCode.build_of_assembly (build m)

namespace GraphCode

/-- All tables are realized by a single pair of finite path factors.
Neither the construction nor positivity requires restrictions on pins. -/
theorem assembly (e : Instructions) : Assembly e := by
  intro n hn D _ _ _ _ _ _ _ _ _ _
  exact Network.complete D (left e) (right e) hn (left_first e) (right_first e)

end GraphCode

/-- The compiler maps natural numbers to finite binary word lists.
Its output is completable exactly when the universal machine halts. -/
theorem completable_iff_halts (m : ℕ) :
    Completable (instanceWords m) ↔ Halts m :=
  (Realization.compiled (instructions m)).completion_iff
    (GraphCode.build_of_assembly (GraphCode.assembly (instructions m)))

/-- Even the negative answers cannot be recognized on the promise.
Off the promise the recognizer may behave arbitrarily. -/
theorem no_negative_on_codes (A : Type) [Fintype A] [Nontrivial A] [Primcodable A] :
    ¬ RejectsOnCodes A := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne A
  have eq (m : ℕ) :
      Completable ((instanceWords m).map (List.map (binaryLetters a b))) ↔ Halts m :=
    (rename_iff (one_mem _) (binaryLetters_injective hab)).trans (completable_iff_halts m)
  exact reduction ((rename_prim a b).to_comp.comp instance_prim.to_comp)
    (fun m => (eq m).mp) (fun m => (eq m).mpr)

/-- For each fixed finite alphabet of size at least two, no partial
algorithm decides inclusion in a finite maximal code on all finite codes. -/
theorem finite_maximal_completion_undecidable : Statement :=
  fun A _ _ _ h => no_negative_on_codes A h.rejects

end CodeCompletion
