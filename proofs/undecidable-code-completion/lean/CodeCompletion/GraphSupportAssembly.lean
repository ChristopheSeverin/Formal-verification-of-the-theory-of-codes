module

public import CodeCompletion.GraphSupportTransfer
public import CodeCompletion.GraphSupportContinuation
public import CodeCompletion.GraphSupportGraph

/-! # The single transfers supply the last local prescriptions

For every pair of phases and every pair of nonnegative delays the
coefficient is computed in the graph alphabet. Its positive support
is exactly the prescribed transfer. Both sides use this calculation,
with reversal and exchange of factors on the right.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes
open Lift.Cycle.Numbering (Column Link)
open Lift (Good poly positivePaths mirror revRel)

variable {I H J G : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}

def transferTag (A : Grid.Axis I H) : Tags A := .inr (.inr (.inr (.inr (.inr ()))))

/-- An arbitrary path using just the transfer as connector. -/
def crossingPath (h : Represents A v) (d : Bool) (u : Phase I (Graph.Copy A)) (k : ℕ)
    (r : Phase I H) (e : ℕ) :=
  h.rimPath u .origin k ++ [transferTag A] ++ h.corePath d .origin r e

variable [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]
variable {E : Type*}

abbrev TransferTables (d : Bool) (h : Represents A v) (hn : 2 ≤ n) (hr : RigidFirst A)
    (g : Tags A → E) (C : E → E → Prop) (P Q : Set (Word E)) :=
  TransferAgreement (Continuation.table h d hn hr)
    (fun x => g (.inr (.inl (vertexPhase x)))) (fun x => g (.inl (vertexPhase x)))
    (g (transferTag A)) C P Q

namespace SideAgreement

variable {h : Represents A v} {d : Bool} {hn : 2 ≤ n} {hr : RigidFirst A}
    {g : Tags A → E} {C : E → E → Prop} {P Q : Set (Word E)}
    (S : SideAgreement d h hn hr g C P Q) (T : TransferTables d h hn hr g C P Q)

include S T

theorem crossing_good (u : Phase I (Graph.Copy A)) (k : ℕ) (r : Phase I H) (e : ℕ) :
    Good (poly P) (poly Q) ((crossingPath h d u k r e).map g) := by
  rw [crossingPath,List.map_append,List.map_append,List.map_singleton,List.append_assoc,
    h.map_rimPath,h.map_corePath]
  exact T.good S.rim S.core
    ((h.outer.numbering .outer).run_arc (vertexPhase.symm u) .origin k)
    ((h.numbering (zone d)).run_arc .origin (vertexPhase.symm r) e)

theorem crossing_support (u : Phase I (Graph.Copy A)) (k : ℕ) (r : Phase I H) (e : ℕ) :
    (crossingPath h d u k r e).map g ∈ positivePaths C P Q ↔
      k = 0 ∧ r = Phase.project (fun w => w.val.1) u ∧ e = Represents.fee d u := by
  rw [crossingPath,List.map_append,List.map_append,List.map_singleton,List.append_assoc,
    h.map_rimPath,h.map_corePath]
  let x := vertexPhase.symm u
  let y := vertexPhase.symm r
  let L := h.outer.numbering .outer
  let R := h.numbering (zone d)
  have cut := T.support_iff S.rim S.core (L.run_arc x .origin k) (R.run_arc .origin y e)
  change (_ ∈ positivePaths C P Q) ↔ _ at cut
  refine cut.trans ?_
  change (0 < poly {Continuation.after h d x} (R.arc .origin y e) ∧
    L.arc x .origin 0 = L.arc x .origin k) ↔ _
  have proj : Phase.project (fun w : Graph.Copy A => w.val.1) u =
      vertexPhase (Continuation.dropCopy x) := by
    simpa [x] using Continuation.proj_drop (vertexPhase.symm u)
  have fee : Represents.fee d u = Continuation.delay d x := by
    simp [Continuation.delay,x]
  rw [proj,fee]
  constructor
  · rintro ⟨hit,zero⟩
    have eq : R.arc .origin y e = Continuation.after h d x := by
      by_contra he
      simp [poly,he] at hit
    have run := R.run_arc .origin y e
    rw [eq] at run
    have dest := run.finish (Continuation.after_run h d x)
    refine ⟨(L.arc_inj zero).symm,?_,?_⟩
    · rw [← dest]
      exact (vertexPhase.apply_symm_apply _).symm
    · apply R.arc_inj (u := .origin) (v := Continuation.dropCopy x)
      rw [← dest]
      unfold Continuation.after at eq
      rw [← dest] at eq
      exact eq
  · rintro ⟨rfl,rfl,rfl⟩
    refine ⟨?_,rfl⟩
    simp [poly,y,Continuation.after,R]

theorem transfer (u : Phase I (Graph.Copy A)) :
    (h.transferPath d u).map g ∈ positivePaths C P Q := by
  have hit := (S.crossing_support T u 0
    (Phase.project (fun w => w.val.1) u) (Represents.fee d u)).mpr ⟨rfl,rfl,rfl⟩
  unfold crossingPath transferTag at hit
  exact hit

end SideAgreement
/-- Reversing the path and exchanging its factors preserves the
coefficient inequality required by the lifting argument. -/
theorem good_reverse {P Q : Set (Word E)} (x : Word E) :
    Good (poly (mirror Q)) (poly (mirror P)) x ↔ Good (poly P) (poly Q) x.reverse := by
  open Lift ThreeWordCodes.WordSeries in
    have e (U : Set (Word E)) : poly (mirror U) = backwards (poly U) := by
      funext w
      by_cases hw : w.reverse ∈ U <;> simp [mirror,poly,backwards,hw]
    unfold Good
    rw [e,e,← backwards_conv,← backwards_letters (E := E),← backwards_conv,
      ← backwards_conv,← conv_assoc]
    simp [backwards,backwards_letters]

variable {B : Grid.Axis J G} {w : View} {L : Represents A v} {R : Represents B w}
    [Fintype (Node J (Graph.Copy B))] [Fintype (Column (outerOrders B))]
    {M N : Type} [Fintype M] [Fintype N]
    {C : Alphabet A B → Alphabet A B → Prop} {P Q : Set (Word (Alphabet A B))}

/-- All the listed generators follow from agreement with the specified
tables, balance of the central matrix and its indicated positive entries. -/
theorem Generators.of_tables {hn : 2 ≤ n} {hl : RigidFirst A} {hr : RigidFirst B}
    {pins : H → G → Prop}
    {D : Link (L.route .left) (R.route .right) (innerOrders A hn hl) (innerOrders B hn hr) M N}
    [Fintype (Column (innerOrders B hn hr))]
    (cl : SideAgreement true L hn hl Sum.inl C P Q)
    (cr : SideAgreement false R hn hr (Sum.inr ∘ Sum.inl)
      (revRel C) (mirror Q) (mirror P))
    (pl : ProbeTables true L hn hl Sum.inl C P Q)
    (pr : ProbeTables false R hn hr (Sum.inr ∘ Sum.inl)
      (revRel C) (mirror Q) (mirror P))
    (tl : TransferTables true L hn hl Sum.inl C P Q)
    (tr : TransferTables false R hn hr (Sum.inr ∘ Sum.inl)
      (revRel C) (mirror Q) (mirror P))
    (central : LinkAgreement D (leftLetter A B) (rightLetter A B) (.inr (.inr ())) C P Q)
    (bal : D.Balanced)
    (ordinary : ∀ i j u d s, Phase.Contact i j u d s → LinkHit D u d s)
    (pinned : ∀ h g, pins h g → LinkHit D (.signal h) 0 (.signal g)) :
    Generators L R pins (positivePaths C P Q) :=
  Generators.of_agreement cl cr pl pr (cl.transfer tl)
    (fun u => (positive_reverse _).mp (cr.transfer tr u)) central bal ordinary pinned

end CodeCompletion.GraphCode
