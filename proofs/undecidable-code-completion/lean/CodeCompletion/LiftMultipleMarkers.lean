module

public import CodeCompletion.LiftMultipleConcrete

/-!
# Reading the shape table on a fixed outer arc

The outer signal set maps into the copy labels of the shape. This allows
unused variants in the allocation table. Coefficients for their markers
are zero. The only required shape data are the lengths of the designated
paths from the inner origin.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Lift.Cycle.Numbering.Continuation

open ThreeWordCodes ThreeWordCodes.WordSeries Vertex Multiple Transfer
open scoped ThreeWordCodes.WordSeries Classical

variable {E I H S J U : Type*} {l : Layout I S} {r : Layout J U}
    {L : Numbering l} {R : Numbering r} {o : Orders I S} {p : Orders J U}
    [Fintype (Vertex I S)] (D : Continuation L R o p)

omit [Fintype (Vertex I S)] in
private theorem atom_zero (u : Vertex I S) (d : ℕ) (s : Column o)
    (h : u ≠ s.site ∨ d ≠ s.idx) :
    poly {L.arc s.site origin s.idx} (L.arc u origin d) = 0 := by
  have ne : L.arc u origin d ≠ L.arc s.site origin s.idx := by
    intro e
    have eq := L.terminal_inj (a₁ := (u,d)) (a₂ := (s.site,s.idx)) e
    exact h.elim (fun h => h (congrArg Prod.fst eq)) (fun h => h (congrArg Prod.snd eq))
  simp [poly,ne]

omit [Fintype (Vertex I S)] in
theorem column_zero (s : Column o) (rigid : ∀ v, o.order v = 1) : s.idx = 0 := by
  have h := s.lt
  rw [rigid] at h
  omega

variable [Fintype (Column o)]

theorem active (u : Vertex I S) (h : base u = u) (f : ℕ → ℤ) :
    D.response (L.arc u origin 0) f =
      D.contribution ⟨u,0,h,order_pos o u⟩ f := by
  let s : Column o := ⟨u,0,h,order_pos o u⟩
  rw [response_apply,Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · simp [s,poly]
  · intro t _ ht
    have ne : u ≠ t.site := fun e => ht (Column.eq_iff.mpr ⟨e.symm,column_zero t D.rigid⟩)
    rw [atom_zero u 0 t (.inl ne)]
    simp

theorem inactive (u : Vertex I S) (d : ℕ) (h : base u ≠ u ∨ d ≠ 0) (f : ℕ → ℤ) :
    D.response (L.arc u origin d) f = 0 := by
  rw [response_apply]
  apply Finset.sum_eq_zero
  intro t _
  have bad : u ≠ t.site ∨ d ≠ t.idx := by
    rcases h with h|h
    · exact .inl (by rintro rfl; exact h t.fixed)
    · exact .inr (by rw [column_zero t D.rigid]; exact h)
  rw [atom_zero _ _ _ bad]
  simp

/-- Name the copy of the marker without identifying unused variants. -/
def labelled (name : S ↪ Copy I H) : Vertex I S → Vertex I (Copy I H)
  | origin => origin
  | m i => m i
  | a i => a i
  | b i => b i
  | c i => c i
  | z i => z i
  | delta s => delta (name s)
  | signal s => signal (name s)

omit [Fintype (Vertex I S)] in
theorem labelled_inj (name : S ↪ Copy I H) : Function.Injective (labelled name) := by
  intro u v e
  cases u <;> cases v <;> simp [labelled,name.injective.eq_iff] at e ⊢ <;> assumption

def mark (name : S ↪ Copy I H) (u : Vertex I S) (d : ℕ) (v : Vertex I (Copy I H)) : ℕ :=
  if d = 0 ∧ labelled name u = v then 1 else 0

def marks (name : S ↪ Copy I H) (u : Vertex I S) (d : ℕ) : Shape.Markers I H where
  origin := mark name u d origin
  m i := mark name u d (m i)
  b i := mark name u d (b i)
  c i := mark name u d (c i)
  master s := mark name u d (delta s)
  signal s := mark name u d (signal s)

omit [Fintype (Vertex I S)] [Fintype (Column o)] in
theorem mark_arc (name : S ↪ Copy I H) (u : Vertex I S) (d : ℕ) (v : Vertex I S) :
    mark name u d (labelled name v) =
      poly {L.arc v origin 0} (L.arc u origin d) := by
  have eq : L.arc u origin d = L.arc v origin 0 ↔ u = v ∧ d = 0 := by
    constructor
    · intro h
      exact Prod.mk.inj (L.terminal_inj (a₁ := (u,d)) (a₂ := (v,0)) h)
    · rintro ⟨rfl,rfl⟩; rfl
  simp [mark,(labelled_inj name).eq_iff,poly,eq,and_comm]

structure Lengths (B : Shape I H) (name : S ↪ Copy I H) : Prop where
  period : R.N = B.n
  neutral : (D.q origin).length = 0
  ordinary : ∀ i, (D.q (m i)).length = (B.a i).val
  twin : ∀ i, (D.q (b i)).length = (B.z i).val
  rigid : ∀ i, (D.q (c i)).length = (B.c i).val
  privateRow : ∀ s, (D.q (delta s)).length = (B.sig (name s)).val + B.n*B.delay (name s)

variable [Fintype I] [Fintype H] {B : Shape I H} {name : S ↪ Copy I H}

theorem shape_eq (h : D.Lengths B name) (u : Vertex I S) (d : ℕ) :
    D.response (L.arc u origin d) = B.profile (marks name u d) := by
  apply AddMonoidHom.ext
  intro f
  by_cases hd : d = 0
  · subst d
    cases u with
    | a i | z i | signal i =>
      rw [D.inactive _ _ (.inl (by simp [base]))]
      simp [Shape.profile,Shape.V,marks,mark,labelled]
    | b i =>
      rw [D.active _ rfl]
      simp [Shape.profile,Shape.V,marks,mark,labelled,contribution,Column.parent,
        h.ordinary,h.twin,ite_mul]
      omega
    | origin | m _ | c _ | delta _ =>
      rw [D.active _ rfl]
      simp [Shape.profile,Shape.V,marks,mark,labelled,contribution,Column.parent,
        h.neutral,h.ordinary,h.rigid,h.privateRow,ite_mul]
  · rw [D.inactive _ _ (.inr hd)]
    simp [Shape.profile,Shape.V,marks,mark,hd]


/-- The complete shape hypotheses hold at every actual gap if the
ambient edge coefficients agree with the transfer on the given outer
arc and on all continuations up to the exit. -/
theorem attachment_shape (h : D.Lengths B name) (u : Vertex I S) (k : ℕ)
    (A C : Series E) (w : Word E) (y : E) (j : Vertex J U → E)
    (d : ℕ) (z : E) (v : Word E)
    (localP : A w = L.P o (L.arc u origin k))
    (crossP : ∀ i, i <+: R.arc origin origin d →
      A (w ++ y :: i.map j) = D.correctP (L.arc u origin k) i) :
    let t := (R.arc origin origin d).map j
    B.Attachment (marks name u k) A C w y t z v (suffixes C t z v)
      (signed A (fun i => C (i ++ y :: (t ++ z :: v))) w)
      (signed (fun i => A (w ++ y :: (t ++ z :: i))) C v) := by
  refine ⟨?_,?_,suffixes_eq C _ z v,rfl,rfl⟩
  · rw [localP,D.response_one,D.shape_eq h]
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := List.prefix_map_iff.mp hi
    obtain ⟨b,hb⟩ := (R.run_arc origin origin d).of_prefix ha
    rw [crossP a ha,D.response_gate _ hb,List.length_map,D.shape_eq h]

/-- Formula for the raw and corrected coefficients simultaneously. -/
theorem attachment_value (h : D.Lengths B name) (u : Vertex I S) (k : ℕ)
    (A C : Series E) (w : Word E) (y : E) (j : Vertex J U → E)
    (d : ℕ) (z : E) (v : Word E)
    (localP : A w = L.P o (L.arc u origin k))
    (crossP : ∀ i, i <+: R.arc origin origin d →
      A (w ++ y :: i.map j) = D.correctP (L.arc u origin k) i) :
    let t := (R.arc origin origin d).map j
    signed A C (w ++ y :: (t ++ z :: v)) =
      B.before (marks name u k) (suffixes C t z v) (C v) (B.n*d) +
      signed A (fun i => C (i ++ y :: (t ++ z :: v))) w +
      signed (fun i => A (w ++ y :: (t ++ z :: i))) C v := by
  have eq := (D.attachment_shape h u k A C w y j d z v localP crossP).value
  have len : ((R.arc origin origin d).map j).length = B.n*d := by
    rw [List.length_map,R.length_arc]
    simp [dist,Layout.cross,h.period]
  rw [len] at eq
  exact eq

end CodeCompletion.Lift.Cycle.Numbering.Continuation
