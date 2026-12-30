module

public import CodeCompletion.ReadingGraphTests
public import Mathlib.Data.Set.Finite.Range

/-!
# The generator list for the necessity direction

Spelled words are used throughout. The graph prescriptions below are
independent of the code used to complete them. In particular neither
probe readings nor the orders at the non-rigid signals are parameters.
-/

@[expose] public section
namespace CodeCompletion.Reading.Graph
open SmallestNoncompletable InformationTheory ThreeWordCodes Phase Kind

variable {I H J G V U : Type} {A : Grid.Axis I H} {D : Grid.Axis J G}
variable {M : Set Text} {x y : Text} {B q : ℕ}

/-- The starting phase of an entry edge for this row. -/
def start (k : Kind) (i : I) : Phase I V :=
  match k with
  | ordinary => m i
  | triple => b i
  | complement => c i
  | auxiliary => beta i

/-- The shortest arc in local orientation. Equal endpoints cost no turn. -/
def arc {P : Type} (T : Turn Bool P) (s r : P) :=
  if (T.first s).length ≤ (T.first r).length then
    (T.first r).drop (T.first s).length
  else T.last s ++ T.first r

/-- At most one extra turn converts the entry prescription to the
first occurrence of r after reaching the origin. -/
theorem arc_split {P : Type} (T : Turn Bool P) (s r : P) :
    ∃ n ≤ 1, T.last s ++ T.first r = arc T s r ++ wordPow (T.atPhase r) n := by
  unfold arc
  split
  next h =>
    refine ⟨1, le_rfl, ?_⟩
    have e : T.first s ++ T.last s = T.first r ++ T.last r :=
      (T.split s).symm.trans (T.split r)
    have hd := congrArg (List.drop (T.first s).length) e
    rw [List.drop_left,List.drop_append_of_le_length h] at hd
    rw [hd,wordPow_one,Turn.atPhase,List.append_assoc]
  next => exact ⟨0,Nat.zero_le _,by simp⟩

/-- At the origin the shortest exit arc is empty. -/
def exitArc (T : Turn Bool (Phase I H)) : Phase I H → Text
  | origin => []
  | r => T.last r

theorem exitArc_of_ne {T : Turn Bool (Phase I H)} {r : Phase I H}
    (h : r ≠ origin) : exitArc T r = T.last r := by
  cases r <;> first | rfl | contradiction

/-- Spellings of the external edges. On the necessity side it is sufficient
to know they spell nonempty probe words, without any freshness assumption. -/
structure Labels (S : Side A V) where
  entry : Kind → I → Text
  innerProbe : Set (Phase I H) → Text
  outerProbe : Set (Phase I V) → Text
  inner_origin : S.T.first origin = []
  outer_origin : S.P.first origin = []
  inner_ne : ∀ D, Probe (inc A) D → innerProbe D ≠ []
  outer_ne : ∀ D, Probe S.outer D → outerProbe D ≠ []
  base : ∀ k i N, S.base k i N =
    List.replicate N true ++ entry k i ++ S.P.last (start k i)

namespace Labels

variable {S : Side A V} (L : Labels S)

/-- The local generators on one half of the graph. -/
inductive Local : Text → Prop where
  | outer_turn (r) : Local (S.P.atPhase r)
  | inner_turn (r) (h : Rigid r) : Local (S.T.atPhase r)
  | signal_turn (h) (rigid : A.rigid h) : Local (S.T.atPhase (signal h))
  | enter (k i r) (hr : On S.outer k i r) :
      Local (L.entry k i ++ arc S.P (start k i) r)
  | exit_inner (D r) (hD : Probe (inc A) D) (hr : r ∈ D) :
      Local (exitArc S.T r ++ L.innerProbe D)
  | exit_outer (D r) (hD : Probe S.outer D) (hr : r ∈ D) :
      Local (exitArc S.P r ++ L.outerProbe D)
  | transfer (r) :
      Local (S.T.enter (project S.π r) (S.delay r) (exitArc S.P r ++ S.connector))

theorem words (one : [true] ∈ M) (sub : ∀ w, L.Local w → w ∈ M) : S.Words M := by
  refine ⟨⟨L.inner_origin,fun r h => sub _ (.inner_turn r h),?_⟩,
    ⟨L.outer_origin,fun r _ => sub _ (.outer_turn r),?_⟩,
    fun r => sub _ (.outer_turn r),fun h hr => sub _ (.signal_turn h hr),?_,?_⟩
  · intro D hD
    refine ⟨L.innerProbe D,L.inner_ne D hD,?_,?_⟩
    · exact sub _ (.exit_inner _ origin hD hD.origin_mem)
    · intro r hr hn
      simpa only [exitArc_of_ne hn] using sub _ (.exit_inner _ r hD hr)
  · intro D hD
    refine ⟨L.outerProbe D,L.outer_ne D hD,?_,?_⟩
    · exact sub _ (.exit_outer _ origin hD hD.origin_mem)
    · intro r hr hn
      simpa only [exitArc_of_ne hn] using sub _ (.exit_outer _ r hD hr)
  · intro k i r hr N
    obtain ⟨n,_,he⟩ := arc_split S.P (start k i) r
    have hw := append_mem_star (replicate_letter_mem_star one N)
      (append_mem_star (mem_star_of_mem (sub _ (.enter k i r hr)))
        (pow_readable (sub _ (.outer_turn r)) n))
    simpa [Turn.enter,L.base,he] using hw
  · intro r hr
    simpa only [exitArc_of_ne hr] using sub _ (.transfer r)

end Labels

variable {S : Side A V} {T : Side D U}
variable (L : Labels S) (R : Labels T)

/-- Global graph words, before the three binary guards are added. -/
inductive Required (x : Text) (pins : H → G → Prop) : Text → Prop where
  | left (w : Text) (h : L.Local w) : Required x pins w
  | right (w : Text) (h : R.Local w) : Required x pins w.reverse
  | contact (i j r d s) (h : Contact i j r d s) :
      Required x pins (S.T.contact T.T r d s 0 x)
  | pin (h g) (p : pins h g) :
      Required x pins (S.T.last (signal h) ++ x ++ (T.T.last (signal g)).reverse)

/-- From the word inclusions alone, derive the entire set of grid tests. -/
theorem tests_of_required {pins : H → G → Prop} (hM : IsMaximalCode M)
    (hg : Guards M false true q) (hB : 0 < B) (bound : ∀ v ∈ M, v.length ≤ B)
    (sub : ∀ w, Required L R x pins w → w ∈ M) : Grid.Tests S.axis T.axis x pins M B := by
  exact tests S T (L.words hg.one (fun w h => sub _ (.left w h)))
    (R.words hg.one (fun w h => sub _ (.right w h))) hM hg hB bound
    (fun i j r d s h => sub _ (.contact i j r d s h))
    (fun h g p => sub _ (.pin h g p))

/-- The necessity implication, for the explicitly listed graph words. -/
theorem solves_of_required {pins : H → G → Prop}
    (hM : IsMaximalCode M) (fin : M.Finite) (hg : Guards M false true q)
    (sub : ∀ w, Required L R x pins w → w ∈ M) :
    ∃ values : Grid.Data A D, values.Solves pins := by
  obtain ⟨B,hB,_⟩ := uniform_padding hM fin (by decide : false ≠ true) hg.one
  have pos : 0 < B := hB [true] hg.one
  exact Grid.extract S.axis T.axis x hM hg.one pos hB
    (tests_of_required L R hM hg pos hB sub)


section Finite

private def kindCode : Kind → Fin 4
  | ordinary => 0
  | triple => 1
  | complement => 2
  | auxiliary => 3

private def phaseCode : Phase I H → Fin 10 × Option I × Option H
  | origin => (0,none,none)
  | signal h => (1,none,some h)
  | delta h => (2,none,some h)
  | m i => (3,some i,none)
  | a i => (4,some i,none)
  | beta i => (5,some i,none)
  | f i => (6,some i,none)
  | c i => (7,some i,none)
  | z i => (8,some i,none)
  | b i => (9,some i,none)

private theorem phase_injective : Function.Injective (@phaseCode I H) := by
  intro u v h
  cases u <;> cases v <;> simp [phaseCode] at h ⊢ <;> assumption

variable [Finite I] [Finite H] [Finite V] [Finite J] [Finite G] [Finite U]

local instance : Finite Kind :=
  Finite.of_injective kindCode (by intro u v h; cases u <;> cases v <;> simp [kindCode] at h ⊢)

local instance : Finite (Phase I H) :=
  Finite.of_injective phaseCode phase_injective

theorem Labels.finite : Set.Finite {w | L.Local w} := by
  let enter := fun t : Kind × I × Phase I V =>
    L.entry t.1 t.2.1 ++ arc S.P (start t.1 t.2.1) t.2.2
  let exitT := fun t : Set (Phase I H) × Phase I H => exitArc S.T t.2 ++ L.innerProbe t.1
  let exitP := fun t : Set (Phase I V) × Phase I V => exitArc S.P t.2 ++ L.outerProbe t.1
  let transfer := fun r : Phase I V =>
    S.T.enter (project S.π r) (S.delay r) (exitArc S.P r ++ S.connector)
  apply ((Set.finite_range S.P.atPhase).union ((Set.finite_range S.T.atPhase).union
    ((Set.finite_range enter).union ((Set.finite_range exitT).union
      ((Set.finite_range exitP).union (Set.finite_range transfer)))))).subset
  intro w hw
  change L.Local w at hw
  cases hw with
  | outer_turn r => exact .inl ⟨r,rfl⟩
  | inner_turn r _ => exact .inr (.inl ⟨r,rfl⟩)
  | signal_turn h _ => exact .inr (.inl ⟨signal h,rfl⟩)
  | enter k i r _ => exact .inr (.inr (.inl ⟨(k,i,r),rfl⟩))
  | exit_inner D r _ _ => exact .inr (.inr (.inr (.inl ⟨(D,r),rfl⟩)))
  | exit_outer D r _ _ => exact .inr (.inr (.inr (.inr (.inl ⟨(D,r),rfl⟩))))
  | transfer r => exact .inr (.inr (.inr (.inr (.inr ⟨r,rfl⟩))))

/-- Finiteness of the prescribed graph words includes all probes. -/
theorem required_finite (x : Text) (pins : H → G → Prop) :
    Set.Finite {w | Required L R x pins w} := by
  let joint := fun t : Phase I H × Fin 2 × Phase J G =>
    S.T.contact T.T t.1 t.2.1 t.2.2 0 x
  apply (L.finite.union ((R.finite.image List.reverse).union (Set.finite_range joint))).subset
  intro w hw
  change Required L R x pins w at hw
  cases hw with
  | left w h => exact .inl h
  | right w h => exact .inr (.inl ⟨w,h,rfl⟩)
  | contact i j r d s h =>
    exact .inr (.inr ⟨(r,⟨d,Nat.lt_succ_of_le h.delay⟩,s),rfl⟩)
  | pin h g _ =>
    exact .inr (.inr ⟨(signal h,0,signal g),by simp [joint,Turn.contact,Turn.tail]⟩)

end Finite


/-- A cyclic listing of the phases and the edge numbers. The proof of
necessity works for every ordering that places the origin first. -/
structure Wheel (I H : Type) where
  edges : List ℕ
  pos : Phase I H ≃ Fin edges.length
  zero : (pos origin).val = 0

namespace Wheel

variable (C : Wheel I H)

def raw : Turn ℕ (Phase I H) where
  word := C.edges
  first r := C.edges.take (C.pos r).val
  last r := C.edges.drop (C.pos r).val
  split r := (List.take_append_drop _ _).symm
  early r := by simp [List.length_take_of_le (C.pos r).isLt.le]
  distinct := by
    intro u v e
    dsimp only at e
    rw [List.length_take_of_le (C.pos u).isLt.le,
      List.length_take_of_le (C.pos v).isLt.le] at e
    exact C.pos.injective (Fin.ext e)

private theorem increasing {p : List ℕ} {a b : ℕ} (h : a < b) (hb : b ≤ p.length) :
    (encode false true (p.take a)).length < (encode false true (p.take b)).length := by
  induction p generalizing a b with
  | nil => simp at hb;omega
  | cons i p ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases a with
      | zero => simp [encode,edge]
      | succ a =>
        simp only [List.take_succ_cons,encode,List.flatMap_cons,List.length_append,
          Nat.add_lt_add_iff_left]
        exact ih (by omega) (by simp at hb;omega)

def spelled : Turn Bool (Phase I H) where
  word := encode false true C.edges
  first r := encode false true (C.edges.take (C.pos r).val)
  last r := encode false true (C.edges.drop (C.pos r).val)
  split r := by rw [← encode_append,List.take_append_drop]
  early r := by
    simpa using increasing (C.pos r).isLt (p := C.edges) le_rfl
  distinct := by
    intro u v e
    apply C.pos.injective
    rcases lt_trichotomy (C.pos u).val (C.pos v).val with h | h | h
    · exact ((increasing h (C.pos v).isLt.le).ne e).elim
    · exact Fin.ext h
    · exact ((increasing h (C.pos u).isLt.le).ne e.symm).elim

theorem origin_first : C.spelled.first origin = [] := by
  simp [spelled,C.zero,encode]

def cycle : Cycle C.spelled where
  raw := C.raw
  word := rfl
  first _ := rfl
  last _ := rfl
  names u v h hn := by
    have hu : u.length < C.edges.length := by
      change C.edges = _ at h
      rw [h,List.length_append]
      have := List.length_pos_iff.mpr hn
      omega
    obtain ⟨r,hr⟩ := C.pos.surjective ⟨u.length,hu⟩
    refine ⟨r,?_⟩
    change u = C.edges.take (C.pos r).val
    rw [hr]
    change C.edges = _ at h
    simp [h]

end Wheel

/-- Only variants occurring in an exposed row are placed on the outer cycle. -/
def Used (A : Grid.Axis I H) (h : H) (s : Bool) : Prop :=
  ∃ i, inc A i h ∧ A.variant i h = s

abbrev Copy (A : Grid.Axis I H) := {v : H × Bool // Used A v.1 v.2}

def exposed (A : Grid.Axis I H) (i : I) (v : Copy A) : Prop :=
  inc A i v.val.1 ∧ A.variant i v.val.1 = v.val.2

theorem variants (A : Grid.Axis I H) :
    Variants (inc A) (exposed A) (fun v => v.val.1) := by
  refine ⟨fun _ _ h => h.1,?_⟩
  intro i h hi
  refine ⟨⟨(h,A.variant i h),i,hi,rfl⟩,⟨⟨hi,rfl⟩,rfl⟩,?_⟩
  rintro ⟨⟨g,t⟩,hg⟩ ⟨⟨_,he⟩,hh⟩
  change g = h at hh
  change A.variant i g = t at he
  subst g t
  rfl

/-- All edge choices are explicit natural numbers. The use of a natural
number rather than a bounded index allows any common graph enumeration. -/
structure Layout (A : Grid.Axis I H) where
  inner : Wheel I H
  outer : Wheel I (Copy A)
  used : ∀ h, ∃ i, inc A i h
  separated : ∀ i h f, inc A i h → h ≠ f →
    ∃ j, inc A j h ∧ A.variant j h = A.variant i h ∧ ¬inc A j f
  transferEdge : ℕ
  entryEdge : Kind → I → ℕ
  probeEdge : Set (Phase I H) → ℕ
  outerProbeEdge : Set (Phase I (Copy A)) → ℕ
  controlDelay : Bool

namespace Layout

variable (C : Layout A)

def delay : Phase I (Copy A) → ℕ
  | signal v | delta v => if v.val.2 then 2 else 1
  | beta _ | f _ => C.controlDelay.toNat
  | _ => 0

open Classical in
noncomputable def source (h : H) (s : Bool) (d : ℕ) :=
  if used : Used A h s then
    C.outer.spelled.leave (signal ⟨(h,s),used⟩) d (edge false true C.transferEdge)
  else []

noncomputable def side : Side A (Copy A) where
  outer := exposed A
  π v := v.val.1
  copies := variants A
  separated := by
    rintro ⟨⟨h,s⟩,i,hi,hv⟩ f hn
    obtain ⟨j,hj,hj',hf⟩ := C.separated i h f hi hn
    exact ⟨j,⟨hj,hj'.trans hv⟩,hf⟩
  used := C.used
  T := C.inner.spelled
  P := C.outer.spelled
  t := C.inner.cycle
  p := C.outer.cycle
  connector := edge false true C.transferEdge
  nonempty := by simp [edge]
  delay := C.delay
  small := by
    intro r
    have := Bool.toNat_le C.controlDelay
    cases r <;> simp only [delay] <;> first | omega | split <;> omega
  base k i N := List.replicate N true ++ edge false true (C.entryEdge k i) ++
    C.outer.spelled.last (start k i)
  padded := fun i N => ⟨_,List.append_assoc ..⟩
  source := C.source
  source_eq := by
    rintro i ⟨⟨h,s⟩,hu⟩ ⟨_,hv⟩ d
    change A.variant i h = s at hv
    subst s
    simp [source,hu]

noncomputable def labels : Labels C.side where
  entry k i := edge false true (C.entryEdge k i)
  innerProbe D := edge false true (C.probeEdge D)
  outerProbe D := edge false true (C.outerProbeEdge D)
  inner_origin := C.inner.origin_first
  outer_origin := C.outer.origin_first
  inner_ne _ _ := by simp [edge]
  outer_ne _ _ := by simp [edge]
  base _ _ _ := rfl

end Layout
end CodeCompletion.Reading.Graph
