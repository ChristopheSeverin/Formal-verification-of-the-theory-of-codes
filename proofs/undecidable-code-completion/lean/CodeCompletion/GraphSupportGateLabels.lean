module

public import CodeCompletion.GraphSupportGate

/-! # Defect classes for paths containing just the transfer

At a left defect the residual continuation must be the one surviving
prefix at a twin vertex. On the right every correction already has
one of the three allowed endpoint pairs.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Continuation

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes
open Lift.Cycle.Numbering (Column virtual base strict)
open Lift (LocalP LocalQ)

variable {I H : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}
    {R : Represents A v} {d : Bool} {hn : 2 ≤ n} {hr : RigidFirst A}
    {u : Node I (Graph.Copy A)} {w : Node I H}
    {x : Word (Node I (Graph.Copy A))} {y z : Word (Node I H)}

def rimLetter (u : Node I (Graph.Copy A)) : Tags A := .inr (.inl (vertexPhase u))

def gateWord {E : Type*} (g : Tags A → E)
    (x : Word (Node I (Graph.Copy A))) (y : Word (Node I H)) :=
  x.map (g ∘ rimLetter) ++ g (transferTag A) :: y.map (g ∘ coreLetter)

theorem retained_shorten (h : retained R d u y) (pref : z <+: y)
    (nt : ∀ i, u ≠ .b i) : retained R d u z := by
  refine ⟨h.1,?_⟩
  have p := h.2
  cases u with
  | b i => exact (nt i rfl).elim
  | _ => exact ⟨pref.trans p.1,pref.length_le.trans_lt p.2⟩

theorem retained_origin (h : retained R d u y) (nt : ∀ i, u ≠ .b i) :
    Lift.Cycle.Numbering.left (outerOrders A) u .origin 0 := by
  refine ⟨Lift.Cycle.Numbering.order_pos _ _,?_⟩
  have hf := h.1
  cases u with
  | b i => exact (nt i rfl).elim
  | _ => simp [base,Lift.Cycle.Orders.keep,Lift.Cycle.Orders.block,
      Lift.Cycle.Orders.missing] at hf ⊢

theorem late_class {t : Node I (Graph.Copy A)} (ht : late u = some t) :
    LocalQ u.phase (dropCopy t).phase := by
  cases u with
  | m i =>
    obtain rfl := Option.some.inj ht
    exact .row (by simp [Lift.Cycle.Vertex.phase]) (by simp [dropCopy,Lift.Cycle.Vertex.phase])
  | b i =>
    obtain rfl := Option.some.inj ht
    exact .block
  | delta s =>
    obtain rfl := Option.some.inj ht
    cases s with
    | inl => exact .ordinary
    | inr => exact .control
  | _ => cases ht

variable [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]
    {E : Type*} {g : Tags A → E} {C : E → E → Prop} {P Q : Set (Word E)}
    (T : TransferTables d R hn hr g C P Q)

include T

theorem right_class (hx : (R.outer.numbering .outer).Runs u x .origin)
    (hy : (R.numbering (zone d)).Runs .origin y w)
    (mem : gateWord g x y ∈ Q) : LocalQ u.phase w.phase := by
  obtain ⟨k,rfl⟩ := hx.as_arc
  have hit := (T.lossQ _ _ _ _ hx hy).mp mem
  obtain ⟨_,t,hlate,rfl⟩ := (right_iff R d hn hr u k y).mp hit
  rw [hy.finish (after_run R d t)]
  exact late_class hlate

theorem left_class (S : SideAgreement d R hn hr g C P Q)
    (hx : (R.outer.numbering .outer).Runs u x .origin)
    (hy : (R.numbering (zone d)).Runs .origin y w)
    (mem : gateWord g x y ∈ P) (loss : (gateWord g x y).dropLast ∉ P) :
    LocalP u.phase w.phase := by
  obtain ⟨k,rfl⟩ := hx.as_arc
  have hit := (T.lossP _ _ _ _ hx hy).mp mem
  obtain ⟨rfl,keep⟩ := (left_iff R d hn hr u k y).mp hit
  by_cases twin : ∃ i, u = .b i
  · obtain ⟨i,rfl⟩ := twin
    have eq : y = q R d (.m i) := keep.2
    rw [eq] at hy
    have endRun : (R.numbering (zone d)).Runs .origin (q R d (.m i)) (.a i) :=
      (R.numbering _).run_arc ..
    rw [hy.finish endRun]
    exact .block (by simp [Lift.Cycle.Vertex.phase])
  · have nt : ∀ i, u ≠ .b i := fun i e => twin ⟨i,e⟩
    exfalso
    apply loss
    cases y using List.reverseRecOn with
    | nil =>
      simp only [gateWord,List.map_nil,List.dropLast_concat]
      exact (S.rim.left _ hx.chain).mpr ⟨u,.origin,0,retained_origin keep nt,rfl⟩
    | append_singleton z b =>
      obtain ⟨t,hz,_⟩ := hy.split
      have kz := retained_shorten keep (z := z) ⟨[b],rfl⟩ nt
      have kept := (left_iff R d hn hr u 0 z).mpr ⟨rfl,kz⟩
      have shorter : gateWord g ((R.outer.numbering .outer).arc u .origin 0) z ∈ P :=
        (T.lossP u t _ z hx hz).mpr kept
      simpa only [gateWord,List.map_append,List.map_singleton,← List.cons_append,
        ← List.append_assoc,List.dropLast_concat] using shorter

end CodeCompletion.GraphCode.Continuation
