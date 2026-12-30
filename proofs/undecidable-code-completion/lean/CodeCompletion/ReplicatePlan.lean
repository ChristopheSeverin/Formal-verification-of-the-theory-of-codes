module

public import CodeCompletion.Replicate
public import CodeCompletion.Compiler

/-!
# Numbered plans for separated axes

A prescribed graph word consists of whole original edges. In particular
taking the shortest arc between two spelled positions never creates a
partial edge. We prove that the entire finite set of prescriptions can be
represented by an Encoding.Plan before adjoining its three binary guards.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion.Grid.Replicate
open Reading Reading.Graph Encoding ThreeWordCodes

variable {q : ℕ} {u v w : Text}

/-- The binary spelling assigned to a path of original edges. -/
def path (p : List (Fin q)) := encode false true (p.map fun i => i.val+1)
def Spelled (q : ℕ) (u : Text) : Prop := ∃ p : List (Fin q), path p = u

namespace Spelled

theorem nil : Spelled q [] := ⟨[],rfl⟩

theorem singleton {d : ℕ} (h : 0 < d ∧ d ≤ q) :
    Spelled q (edge false true d) := by
  refine ⟨[⟨d-1,by omega⟩],?_⟩
  simp [path,encode,show d-1+1=d by omega]

theorem of_list (l : List ℕ) (hl : ∀ i ∈ l, 0 < i ∧ i ≤ q) :
    Spelled q (encode false true l) := by
  induction l with
  | nil => exact nil
  | cons i l ih =>
    have h := hl i List.mem_cons_self
    obtain ⟨p,hp⟩ := ih (fun j hj => hl _ (.tail _ hj))
    refine ⟨⟨i-1,by omega⟩ :: p,?_⟩
    change edge false true (i-1+1) ++ path p = edge false true i ++ encode false true l
    rw [hp,show i-1+1=i by omega]

theorem append (hu : Spelled q u) (hv : Spelled q v) : Spelled q (u ++ v) := by
  obtain ⟨p,rfl⟩ := hu
  obtain ⟨s,rfl⟩ := hv
  exact ⟨p ++ s,by rw [path,List.map_append,encode_append];rfl⟩

theorem reverse (hu : Spelled q u) : Spelled q u.reverse := by
  obtain ⟨p,rfl⟩ := hu
  exact ⟨p.reverse,by rw [path,List.map_reverse,encode_reverse];rfl⟩

theorem pow (hu : Spelled q u) (n : ℕ) : Spelled q (wordPow u n) := by
  induction n with
  | zero => exact nil
  | succ n ih => rw [wordPow_succ];exact ih.append hu

/-- Prefix cancellation at complete edges follows from the prefix property
of the reserved binary edge alphabet. -/
private theorem cancel (p s : List (Fin q)) (h : path p ++ v = path s) :
    Spelled q v := by
  induction p generalizing s with
  | nil => exact ⟨s,h.symm⟩
  | cons i p ih =>
    cases s with
    | nil =>
      change (edge false true (i.val+1) ++ path p) ++ v = [] at h
      simp [edge] at h
    | cons j s =>
      change (letter (original i) ++ path p) ++ v = letter (original j) ++ path s at h
      rw [List.append_assoc] at h
      have e : original i = original j := by
        rcases List.append_eq_append_iff.mp h with ⟨t,he,_⟩ | ⟨t,he,_⟩
        · exact eq_of_prefix ⟨t,he.symm⟩
        · exact (eq_of_prefix ⟨t,he.symm⟩).symm
      rw [e,List.append_cancel_left_eq] at h
      exact ih s h

theorem remove (hu : Spelled q u) (huv : Spelled q (u ++ v)) : Spelled q v := by
  obtain ⟨p,rfl⟩ := hu
  obtain ⟨s,hs⟩ := huv
  exact cancel p s hs.symm

theorem arc {P : Type} (T : Turn Bool P) (s r : P)
    (hs : Spelled q (T.first s)) (hr : Spelled q (T.first r))
    (ht : Spelled q (T.last s)) : Spelled q (Graph.arc T s r) := by
  unfold Graph.arc
  split
  next h =>
    apply hs.remove
    have e : (T.first r).take (T.first s).length = T.first s := by
      have e' : T.first s ++ T.last s = T.first r ++ T.last r :=
        (T.split s).symm.trans (T.split r)
      have := congrArg (List.take (T.first s).length) e'
      rw [List.take_append_length,List.take_append_of_le_length h] at this
      exact this.symm
    rw [← e,List.length_take,min_eq_left h,List.take_append_drop]
    exact hr
  next => exact ht.append hr

end Spelled

variable {I H J G V U : Type} {A : Axis I H} {B : Axis J G}

structure Numbered (C : Layout A) (q : ℕ) : Prop where
  inner : ∀ i ∈ C.inner.edges, 0 < i ∧ i ≤ q
  outer : ∀ i ∈ C.outer.edges, 0 < i ∧ i ≤ q
  transfer : 0 < C.transferEdge ∧ C.transferEdge ≤ q
  entry : ∀ k i, 0 < C.entryEdge k i ∧ C.entryEdge k i ≤ q
  probe : ∀ D, 0 < C.probeEdge D ∧ C.probeEdge D ≤ q
  outerProbe : ∀ D, 0 < C.outerProbeEdge D ∧ C.outerProbeEdge D ≤ q

namespace Numbered

variable {C : Layout A} {D : Layout B}

theorem first (T : Wheel I H) (h : ∀ i ∈ T.edges, 0 < i ∧ i ≤ q) (r : Phase I H) :
    Spelled q (T.spelled.first r) :=
  Spelled.of_list _ (fun i hi => h i (List.mem_of_mem_take hi))

theorem last (T : Wheel I H) (h : ∀ i ∈ T.edges, 0 < i ∧ i ≤ q) (r : Phase I H) :
    Spelled q (T.spelled.last r) :=
  Spelled.of_list _ (fun i hi => h i (List.mem_of_mem_drop hi))

theorem exit (T : Wheel I H) (h : ∀ i ∈ T.edges, 0 < i ∧ i ≤ q) (r : Phase I H) :
    Spelled q (exitArc T.spelled r) := by
  by_cases e : r = .origin
  · subst r
    exact Spelled.nil
  rw [exitArc_of_ne e]
  exact last T h r

theorem local_word (h : Numbered C q) (hw : C.labels.Local w) : Spelled q w := by
  cases hw with
  | outer_turn r => exact (last _ h.outer r).append (first _ h.outer r)
  | inner_turn r _ => exact (last _ h.inner r).append (first _ h.inner r)
  | signal_turn a _ => exact (last _ h.inner (.signal a)).append (first _ h.inner _)
  | enter k i r _ =>
    exact (Spelled.singleton (h.entry k i)).append
      (Spelled.arc _ _ r (first _ h.outer _) (first _ h.outer r) (last _ h.outer _))
  | exit_inner D r _ _ => exact (exit _ h.inner r).append (Spelled.singleton (h.probe D))
  | exit_outer D r _ _ => exact (exit _ h.outer r).append (Spelled.singleton (h.outerProbe D))
  | transfer r =>
    exact (((exit _ h.outer r).append (Spelled.singleton h.transfer)).append
      ((Spelled.of_list _ h.inner).pow _)).append (first _ h.inner _)

theorem required (hc : Numbered C q) (hd : Numbered D q)
    {x : Text} (hx : Spelled q x)
    {pins : H → G → Prop} (hw : Required C.labels D.labels x pins w) :
    Spelled q w := by
  cases hw with
  | left w h => exact hc.local_word h
  | right w h => exact (hd.local_word h).reverse
  | contact i j r d s h =>
    exact (((last _ hc.inner r).append ((Spelled.of_list _ hc.inner).pow d)).append hx).append
      (((last _ hd.inner s).append ((Spelled.of_list _ hd.inner).pow 0)).reverse)
  | pin h g _ => exact ((last _ hc.inner _).append hx).append (last _ hd.inner _).reverse

end Numbered


/-- The order of the finite list is irrelevant to the promise. There is one
path for each distinct spelled prescription. -/
theorem path_list (W : Set Text) (hf : W.Finite) (hs : ∀ w ∈ W, Spelled q w) :
    ∃ ps : List (List (Fin q)), ∀ w, w ∈ ps.map path ↔ w ∈ W := by
  classical
  have hw (w : ↥hf.toFinset) : Spelled q w.val := hs w.val (hf.mem_toFinset.mp w.property)
  choose f h using hw
  refine ⟨hf.toFinset.attach.toList.map f,fun w => ?_⟩
  rw [List.map_map]
  constructor
  · intro hm
    obtain ⟨a,_,he⟩ := List.mem_map.mp hm
    have e : a.val = w := (h a).symm.trans he
    exact e ▸ hf.mem_toFinset.mp a.property
  · intro hm
    let a : ↥hf.toFinset := ⟨w,hf.mem_toFinset.mpr hm⟩
    exact List.mem_map.mpr ⟨a,by simp,h a⟩

theorem plan_words (q : ℕ) (ps : List (List (Fin q))) (w : Text) :
    w ∈ (Plan.mk q ps).words ↔
      w = [true] ∨ w = [false,false] ∨ w = false :: List.replicate (q+1) true ∨
      w ∈ ps.map path := by
  rw [Plan.words]
  change w ∈ output (ps.map (List.map original)) ↔ _
  rw [← binary_eq]
  simp [binary,numbered,path,List.map_map,Function.comp_def]

/-- Finiteness of the two axes and bounded edge numbers suffice to
obtain a finite plan containing exactly the displayed graph words and
the three binary guards. This is a set-theoretic existence result. -/
theorem plan_exists [Finite I] [Finite H] [Finite J] [Finite G]
    {C : Layout A} {D : Layout B} (hc : Numbered C q) (hd : Numbered D q)
    {x : Text} (hx : Spelled q x) (pins : H → G → Prop) :
    ∃ P : Plan, P.size = q ∧ ∀ w, w ∈ P.words ↔
      w = [true] ∨ w = [false,false] ∨ w = false :: List.replicate (q+1) true ∨
      Required C.labels D.labels x pins w := by
  obtain ⟨ps,hps⟩ := path_list _ (required_finite C.labels D.labels x pins)
    (fun _ hw => hc.required hd hx hw)
  refine ⟨⟨q,ps⟩,rfl,fun w => ?_⟩
  rw [plan_words,hps]
  rfl

/-- Assemble a local layout on the two replicated signal alphabets.
Both separation conditions follow from the independent choice of copies. -/
def layout (A : Axis I H)
    (t : Wheel (I × (Live A → Bool)) (Live A × Bool))
    (p : Wheel (I × (Live A → Bool)) (Copy (normalized A)))
    (y : ℕ) (u : Kind → (I × (Live A → Bool)) → ℕ)
    (v : Set (Phase (I × (Live A → Bool)) (Live A × Bool)) → ℕ)
    (w : Set (Phase (I × (Live A → Bool)) (Copy (normalized A))) → ℕ)
    (delay : Bool) : Layout (normalized A) where
  inner := t
  outer := p
  used := normalized_used A
  separated := normalized_separated A
  transferEdge := y
  entryEdge := u
  probeEdge := v
  outerProbeEdge := w
  controlDelay := delay

local instance finiteLive [Finite I] : Finite (Live A) := by
  let f : ((i : I) × ↥(A.row i)) → Live A :=
    fun p => ⟨p.2.val,p.1,p.2.property⟩
  apply Finite.of_surjective f
  rintro ⟨h,i,hi⟩
  exact ⟨⟨i,⟨h,hi⟩⟩,rfl⟩

/-- The normalized grid has a binary plan whose every completion yields
a solution on the original sets of signals, including unused pinned ones. -/
theorem sound_plan [Finite I] [Finite J]
    (A : Axis I H) (B : Axis J G) (p : H → G → Prop)
    {C : Layout (normalized A)} {D : Layout (normalized B)}
    (hc : Numbered C q) (hd : Numbered D q) {x : Text} (hx : Spelled q x) :
    ∃ P : Plan, P.size = q ∧
      (∀ w, w ∈ P.words ↔
        w = [true] ∨ w = [false,false] ∨ w = false :: List.replicate (q+1) true ∨
        Required C.labels D.labels x (normalizedPins A B p) w) ∧
      (Completable P.words → ∃ values : Data A B, values.Solves p) := by
  obtain ⟨P,hq,hp⟩ := plan_exists hc hd hx (normalizedPins A B p)
  refine ⟨P,hq,hp,?_⟩
  rintro ⟨M,sub,hM⟩
  apply (normalized_solves A B p).mp
  have hg := P.guards_mem (M := ↑M) sub
  exact solves_of_required C.labels D.labels (x := x) hM (Finset.finite_toSet M)
    hg (fun w hw => sub _ ((hp w).mpr (.inr (.inr (.inr hw)))))


section Numbering

/-- Distinct labels for the two cycles, row entries, probe exits and side
connector. Unused probe labels do not have to occur in any prescribed path. -/
abbrev Tags {I H : Type} (A : Axis I H) :=
  Phase I H ⊕ Phase I (Copy A) ⊕ (Kind × I) ⊕
    Set (Phase I H) ⊕ Set (Phase I (Copy A)) ⊕ Unit

abbrev Alphabet (A : Axis I H) (B : Axis J G) := Tags A ⊕ Tags B ⊕ Unit

theorem finiteKind : Finite Kind := by
  let f : Kind → Fin 4 := fun k => match k with
    | .ordinary => 0
    | .triple => 1
    | .complement => 2
    | .auxiliary => 3
  exact Finite.of_injective f (by intro u v e; cases u <;> cases v <;> simp [f] at e ⊢)

theorem finitePhase [Finite I] [Finite H] : Finite (Phase I H) := by
  let f : Phase I H → Fin 10 × Option I × Option H := fun r => match r with
    | .origin => (0,none,none)
    | .signal h => (1,none,some h)
    | .delta h => (2,none,some h)
    | .m i => (3,some i,none)
    | .a i => (4,some i,none)
    | .beta i => (5,some i,none)
    | .f i => (6,some i,none)
    | .c i => (7,some i,none)
    | .z i => (8,some i,none)
    | .b i => (9,some i,none)
  exact Finite.of_injective f
    (by intro u v e; cases u <;> cases v <;> simp [f] at e ⊢ <;> assumption)

attribute [local instance] finiteKind finitePhase

local instance finiteSum {α β : Type} [Finite α] [Finite β] : Finite (α ⊕ β) := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  exact Finite.of_fintype _

/-- A permutation of the phases, with the origin first. The necessity
direction does not need any further restriction on the order. -/
structure Order (I H : Type) where
  size : ℕ
  index : Phase I H ≃ Fin size
  zero : (index .origin).val = 0

def someOrder (I H : Type) [Finite I] [Finite H] : Order I H := by
  classical
  letI : Finite (Phase I H) := finitePhase
  letI := Fintype.ofFinite (Phase I H)
  let e := Fintype.equivFin (Phase I H)
  let z : Fin (Fintype.card (Phase I H)) :=
    ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le _) (e .origin).isLt⟩
  exact ⟨_,e.trans (Equiv.swap (e .origin) z),by simp [z]⟩

def numberedWheel (o : Order I H) (tag : Phase I H → Fin q) : Wheel I H :=
  let f := fun i : Fin o.size => (tag (o.index.symm i)).val + 1
  { edges := List.ofFn f
    pos := o.index.trans (finCongr List.length_ofFn.symm)
    zero := o.zero }

theorem wheel_bounds (o : Order I H) (tag : Phase I H → Fin q) :
    ∀ i ∈ (numberedWheel o tag).edges, 0 < i ∧ i ≤ q := by
  intro i hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
  exact ⟨Nat.succ_pos _,(tag (o.index.symm j)).isLt⟩

/-- The vertex position of r really carries the label selected by tag. -/
theorem wheel_tag (o : Order I H) (tag : Phase I H → Fin q) (r : Phase I H) :
    (numberedWheel o tag).edges.get ((numberedWheel o tag).pos r) = (tag r).val + 1 := by
  simp [numberedWheel]
  change (tag (o.index.symm (o.index r))).val = _
  rw [o.index.symm_apply_apply]

variable [Finite I] [Finite J]

def makeLayout (A : Axis I H) (tag : Tags (normalized A) → Fin q)
    (delay : Bool) : Layout (normalized A) :=
  layout A
    (numberedWheel (someOrder _ _) (fun r => tag (.inl r)))
    (numberedWheel (someOrder _ _) (fun r => tag (.inr (.inl r))))
    ((tag (.inr (.inr (.inr (.inr (.inr ())))))).val + 1)
    (fun k i => (tag (.inr (.inr (.inl (k,i))))).val + 1)
    (fun D => (tag (.inr (.inr (.inr (.inl D))))).val + 1)
    (fun D => (tag (.inr (.inr (.inr (.inr (.inl D)))))).val + 1)
    delay

theorem make_numbered (A : Axis I H) (tag : Tags (normalized A) → Fin q) (delay : Bool) :
    Numbered (makeLayout A tag delay) q := by
  have bound (z : Tags (normalized A)) : 0 < (tag z).val + 1 ∧ (tag z).val + 1 ≤ q :=
    ⟨Nat.succ_pos _,(tag z).isLt⟩
  exact ⟨wheel_bounds _ _,wheel_bounds _ _,bound _,fun _ _ => bound _,
    fun _ => bound _,fun _ => bound _⟩


/-- The order-independent necessity compilation for arbitrary finite axes.
An arbitrary bijection to consecutive numbers reserves distinct names for
all edge labels. This statement establishes existence only. -/
theorem finite_plan (A : Axis I H) (B : Axis J G) (p : H → G → Prop) :
    ∃ (s : ℕ) (tag : Alphabet (normalized A) (normalized B) ≃ Fin s) (P : Plan),
      P.size = s ∧
      (∀ w, w ∈ P.words ↔
        w = [true] ∨ w = [false,false] ∨ w = false :: List.replicate (s+1) true ∨
        Required (makeLayout A (fun r => tag (.inl r)) true).labels
          (makeLayout B (fun r => tag (.inr (.inl r))) false).labels
          (edge false true ((tag (.inr (.inr ()))).val + 1)) (normalizedPins A B p) w) ∧
      (Completable P.words → ∃ values : Data A B, values.Solves p) := by
  have ht : Finite (Tags (normalized A)) := inferInstance
  have hu : Finite (Tags (normalized B)) := inferInstance
  have htu : Finite (Tags (normalized B) ⊕ Unit) := finiteSum
  have hall : Finite (Alphabet (normalized A) (normalized B)) := finiteSum
  let := Fintype.ofFinite (Alphabet (normalized A) (normalized B))
  let t := Fintype.equivFin (Alphabet (normalized A) (normalized B))
  refine ⟨_,t,?_⟩
  exact sound_plan A B p (make_numbered A (fun r => t (.inl r)) true)
    (make_numbered B (fun r => t (.inr (.inl r))) false)
    (Spelled.singleton ⟨Nat.succ_pos _,(t (.inr (.inr ()))).isLt⟩)

end Numbering
end CodeCompletion.Grid.Replicate
