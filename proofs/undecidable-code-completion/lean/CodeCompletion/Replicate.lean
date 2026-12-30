module

public import CodeCompletion.Special
public import CodeCompletion.Rectangles
public import CodeCompletion.ReadingGraphWords

/-!
# Separating signal incidences

Every signal is duplicated. A replicated row consists of a row and an
independent Boolean choice of a copy for each signal. Choices on signals
outside that row have no effect on the equation. For each pinned pair we
pin all four pairs of copies. Preservation and reflection work for general
variable masks and also for the physical tables at any common period.
-/

@[expose] public section
noncomputable section

namespace CodeCompletion.Grid.Replicate

open Reading

variable {I H J G I' H' J' G' : Type} {n : ℕ}

/-- A change of row and signal names which is bijective on the signals
of each row. Neither the global map on rows nor the global map on signals
has to be injective. -/
structure Reindex (A : Axis I H) (C : Axis I' H') where
  row : I' → I
  signal : H' → H
  bij : ∀ i, ↥(C.row i) ≃ ↥(A.row (row i))
  map : ∀ i h, (bij i h).val = signal h.val
  rigid : ∀ h, C.rigid h ↔ A.rigid (signal h)
  variant : ∀ i h, C.variant i h = A.variant (row i) (signal h)

variable {A : Axis I H} {B : Axis J G} {C : Axis I' H'} {D : Axis J' G'}

theorem term_sum (P : Data A B) (i : I) (j : J) (k l : ℤ) :
    (∑ t, indicator (P.term i j k l t)) =
      ∑ h : ↥(A.row i), ∑ g : ↥(B.row j),
        P.weight h g (A.variant i h) (B.variant j g) k l := by
  unfold Values.Index
  simp only [Fintype.sum_prod_type, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_comm]
  rfl

namespace Reindex

variable (R : Reindex A C) (S : Reindex B D)

def values (U : Values A) : Values C where
  n h := U.n (R.signal h)
  pos h := U.pos _
  fixed h hr := U.fixed _ ((R.rigid h).mp hr)
  mask h := U.mask (R.signal h)
  used i h hh := by
    have hu := U.used _ _ (R.bij i ⟨h,hh⟩).property
    rw [R.map] at hu
    rw [R.variant]
    exact hu

def data (P : Data A B) : Data C D where
  U := R.values P.U
  V := S.values P.V
  F h g := P.F (R.signal h) (S.signal g)
  periodic _ _ := P.periodic _ _

theorem period (h : H') : C.period n h = A.period n (R.signal h) := by
  by_cases hh : C.rigid h
  · simp [Axis.period,hh,(R.rigid h).mp hh]
  · simp [Axis.period,hh,mt (R.rigid h).mpr hh]

def physical (P : Physical A B n) : Physical C D n where
  bit h g := P.bit (R.signal h) (S.signal g)
  congr h g k l k' l' hk hl := by
    apply P.congr
    · rwa [R.period] at hk
    · rwa [S.period] at hl

/-- Sums can be transported without matching enumerations. -/
theorem sum (f : H → G → ℕ) (i : I') (j : J') :
    (∑ h : ↥(C.row i), ∑ g : ↥(D.row j), f (R.signal h) (S.signal g)) =
    ∑ h : ↥(A.row (R.row i)), ∑ g : ↥(B.row (S.row j)), f h g := by
  apply Fintype.sum_equiv (R.bij i)
  intro h
  apply Fintype.sum_equiv (S.bij j)
  intro g
  rw [R.map, S.map]

theorem solves {P : Data A B} {p : H → G → Prop} (hp : P.Solves p) :
    (R.data S P).Solves (fun h g => p (R.signal h) (S.signal g)) := by
  refine ⟨fun h g => hp.1 _ _,?_⟩
  intro i j k l
  have he := hp.2 (R.row i) (S.row j) k l
  rw [term_sum] at he ⊢
  simp only [R.variant, S.variant]
  exact (R.sum S (fun h g =>
    P.weight h g (A.variant (R.row i) h) (B.variant (S.row j) g) k l) i j).trans he

theorem exact_table {P : Physical A B n} {p : H → G → Prop} (hp : P.Exact p) :
    (R.physical S P).Exact (fun h g => p (R.signal h) (S.signal g)) := by
  refine ⟨fun h g => hp.1 _ _,?_⟩
  intro i j k l
  simp only [R.variant,S.variant]
  exact (R.sum S (fun h g => indicator (P.bit h g
    (k - if A.variant (R.row i) h then 1 else 0)
    (l - if B.variant (S.row j) g then 1 else 0))) i j).trans (hp.2 _ _ k l)

end Reindex

/-- Choose a copy of each signal. -/
def chooseCopy (b : H → Bool) : H ↪ H × Bool where
  toFun h := (h,b h)
  inj' _ _ e := congrArg Prod.fst e

/-- The extra row coordinate chooses signal copies independently. -/
def axis (A : Axis I H) : Axis (I × (H → Bool)) (H × Bool) where
  row i := (A.row i.1).map (chooseCopy i.2)
  rigid h := A.rigid h.1
  variant i h := A.variant i.1 h.1

def pins (p : H → G → Prop) (h : H × Bool) (g : G × Bool) := p h.1 g.1

theorem mem (A : Axis I H) (i : I × (H → Bool)) (h : H × Bool) :
    h ∈ (axis A).row i ↔ h.1 ∈ A.row i.1 ∧ i.2 h.1 = h.2 := by
  constructor
  · intro hm
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hm
    exact ⟨hu,rfl⟩
  · rintro ⟨hu,he⟩
    exact Finset.mem_map.mpr ⟨_,hu,Prod.ext rfl he⟩

/-- Inside any single exposure the projection onto original signals
is a bijection. -/
def forget (A : Axis I H) : Reindex A (axis A) where
  row := Prod.fst
  signal := Prod.fst
  bij i :=
    { toFun := fun h => ⟨h.val.1,((mem A i _).mp h.property).1⟩
      invFun := fun h => ⟨(h.val,i.2 h.val),(mem A i _).mpr ⟨h.property,rfl⟩⟩
      left_inv := fun h => Subtype.ext (Prod.ext rfl ((mem A i _).mp h.property).2)
      right_inv := fun _ => rfl }
  map _ _ := rfl
  rigid _ := Iff.rfl
  variant _ _ := rfl

/-- Restricting to any consistent choice of one copy per signal
recovers a row-by-row copy of the original system. -/
def select (A : Axis I H) (b : H → Bool) : Reindex (axis A) A where
  row i := (i,b)
  signal h := (h,b h)
  bij i := ((forget A).bij (i,b)).symm
  map _ _ := rfl
  rigid _ := Iff.rfl
  variant _ _ := rfl


theorem used (A : Axis I H) (hused : ∀ h, ∃ i, h ∈ A.row i) :
    ∀ h, ∃ i, Graph.inc (axis A) i h := by
  intro h
  obtain ⟨i,hi⟩ := hused h.1
  exact ⟨(i,fun _ => h.2),(mem A _ _).mpr ⟨hi,rfl⟩⟩

/-- An occurrence with a specified variant survives while any one different
signal is omitted. This includes the case of two copies of the same signal. -/
theorem separated (A : Axis I H) :
    ∀ i h f, Graph.inc (axis A) i h → h ≠ f →
      ∃ j, Graph.inc (axis A) j h ∧ (axis A).variant j h = (axis A).variant i h ∧
        ¬Graph.inc (axis A) j f := by
  intro i h f hi hn
  obtain ⟨b,hb,hf⟩ := Rectangles.separate (Graph.inc A) i.1 h f
    ((mem A i h).mp hi).1 hn.symm
  exact ⟨(i.1,b),(mem A _ h).mpr hb,rfl,mt (mem A _ f).mp hf⟩

/-- The same separation in the coordinates of the used outer phases. -/
theorem separated_copy (A : Axis I H) :
    ∀ v : Graph.Copy (axis A), ∀ h, v.val.1 ≠ h →
      ∃ j, Graph.exposed (axis A) j v ∧ ¬Graph.inc (axis A) j h := by
  intro v h hn
  obtain ⟨i,hi,hv⟩ := v.property
  obtain ⟨j,hj,hj',hh⟩ := separated A i v.val.1 h hi hn
  exact ⟨j,⟨hj,hj'.trans hv⟩,hh⟩

variable {p : H → G → Prop}

theorem lift_solves {P : Data A B} (hp : P.Solves p) :
    ((forget A).data (forget B) P).Solves (pins p) :=
  (forget A).solves (forget B) hp

theorem restrict_solves {P : Data (axis A) (axis B)} (hp : P.Solves (pins p))
    (b : H → Bool := fun _ => false) (c : G → Bool := fun _ => false) :
    ((select A b).data (select B c) P).Solves p :=
  (select A b).solves (select B c) hp

theorem lift_exact {P : Physical A B n} (hp : P.Exact p) :
    ((forget A).physical (forget B) P).Exact (pins p) :=
  (forget A).exact_table (forget B) hp

theorem restrict_exact {P : Physical (axis A) (axis B) n} (hp : P.Exact (pins p))
    (b : H → Bool := fun _ => false) (c : G → Bool := fun _ => false) :
    ((select A b).physical (select B c) P).Exact p :=
  (select A b).exact_table (select B c) hp

theorem solves_iff (A : Axis I H) (B : Axis J G) (p : H → G → Prop) :
    (∃ P : Data (axis A) (axis B), P.Solves (pins p)) ↔ ∃ P : Data A B, P.Solves p := by
  constructor
  · rintro ⟨P,hp⟩
    exact ⟨_,restrict_solves hp⟩
  · rintro ⟨P,hp⟩
    exact ⟨_,lift_solves hp⟩

theorem exact_iff (A : Axis I H) (B : Axis J G) (p : H → G → Prop) (n : ℕ) :
    (∃ P : Physical (axis A) (axis B) n, P.Exact (pins p)) ↔
      ∃ P : Physical A B n, P.Exact p := by
  constructor
  · rintro ⟨P,hp⟩
    exact ⟨_,restrict_exact hp⟩
  · rintro ⟨P,hp⟩
    exact ⟨_,lift_exact hp⟩


/-! ## Removing signals with no incidence

A pin involving such a signal remains satisfiable by setting the entire
unobserved matrix to one. This includes the case in which an axis has no
signals left at all.
-/

def Active (A : Axis I H) (h : H) := ∃ i, h ∈ A.row i

abbrev Live (A : Axis I H) := {h // Active A h}

def includeSignal (A : Axis I H) (i : I) : ↥(A.row i) ↪ Live A where
  toFun h := ⟨h.val,i,h.property⟩
  inj' _ _ he := Subtype.ext (congrArg (fun v : Live A => v.val) he)

def prune (A : Axis I H) : Axis I (Live A) where
  row i := (A.row i).attach.map (includeSignal A i)
  rigid h := A.rigid h.val
  variant i h := A.variant i h.val

theorem mem_prune (A : Axis I H) (i : I) (h : Live A) :
    h ∈ (prune A).row i ↔ h.val ∈ A.row i := by
  constructor
  · intro hm
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hm
    exact u.property
  · intro hh
    exact Finset.mem_map.mpr ⟨⟨h.val,hh⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

theorem prune_used (A : Axis I H) : ∀ h, ∃ i, h ∈ (prune A).row i := by
  intro h
  obtain ⟨i,hi⟩ := h.property
  exact ⟨i,(mem_prune A i h).mpr hi⟩

def keep (A : Axis I H) : Reindex A (prune A) where
  row := id
  signal := Subtype.val
  bij i :=
    { toFun := fun h => ⟨h.val.val,(mem_prune A i h.val).mp h.property⟩
      invFun := fun h => ⟨includeSignal A i h,(mem_prune A i _).mpr h.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map _ _ := rfl
  rigid _ := Iff.rfl
  variant _ _ := rfl

def activePins (A : Axis I H) (B : Axis J G) (p : H → G → Prop)
    (h : Live A) (g : Live B) := p h.val g.val

open Classical in
def extendValues (A : Axis I H) (U : Values (prune A)) : Values A where
  n h := if hh : Active A h then U.n ⟨h,hh⟩ else 1
  pos h := by split <;> first | exact U.pos _ | exact Nat.one_pos
  fixed h hr := by
    split
    · exact U.fixed _ hr
    · rfl
  mask h := if hh : Active A h then U.mask ⟨h,hh⟩ else fun _ c => c = 0
  used i h hi := by
    have hh : Active A h := ⟨i,hi⟩
    simp only [dite_eq_left hh]
    exact U.used i ⟨h,hh⟩ ((mem_prune A i _).mpr hi)

theorem restore_values (A : Axis I H) (U : Values (prune A)) :
    (keep A).values (extendValues A U) = U := by
  cases U
  simp only [Reindex.values, keep, extendValues, dite_eq_left (Subtype.property _)]

open Classical in
def extend (P : Data (prune A) (prune B)) : Data A B where
  U := extendValues A P.U
  V := extendValues B P.V
  F h g := if hh : Active A h then
    if hg : Active B g then P.F ⟨h,hh⟩ ⟨g,hg⟩ else fun _ _ => True
    else fun _ _ => True
  periodic h g s t := by
    by_cases hh : Active A h
    · by_cases hg : Active B g
      · simp only [dite_eq_left hh,dite_eq_left hg,extendValues]
        exact P.periodic _ _ _ _
      · simp [hg]
    · simp [hh]

theorem restore (P : Data (prune A) (prune B)) :
    (keep A).data (keep B) (extend P) = P := by
  have he : ((keep A).data (keep B) (extend P)).F = P.F := by
    funext h g
    simp [Reindex.data, keep, extend,h.property,g.property]
  have hu : ((keep A).data (keep B) (extend P)).U = P.U := restore_values A P.U
  have hv : ((keep A).data (keep B) (extend P)).V = P.V := restore_values B P.V
  generalize (keep A).data (keep B) (extend P) = Q at hu hv he ⊢
  cases P
  cases Q
  simp only at hu hv he
  subst_vars
  rfl

/-- Deleting unused signals from a table preserves all row totals. -/
theorem prune_sum (P : Data A B) (i : I) (j : J) (k l : ℤ) :
    (∑ t, indicator (((keep A).data (keep B) P).term i j k l t)) =
      ∑ t, indicator (P.term i j k l t) := by
  rw [term_sum,term_sum]
  exact (keep A).sum (keep B) (fun h g =>
    P.weight h g (A.variant i h) (B.variant j g) k l) i j

theorem extend_solves {P : Data (prune A) (prune B)}
    (hp : P.Solves (activePins A B p)) : (extend P).Solves p := by
  refine ⟨?_,fun i j k l => ?_⟩
  · intro h g pin
    by_cases hh : Active A h
    · by_cases hg : Active B g
      · simp only [extend,dite_eq_left hh,dite_eq_left hg]
        exact hp.1 _ _ pin
      · simp [extend,hg]
    · simp [extend,hh]
  · rw [← prune_sum,restore]
    exact hp.2 i j k l


open Classical in
def extendPhysical (P : Physical (prune A) (prune B) n) : Physical A B n where
  bit h g := if hh : Active A h then
    if hg : Active B g then P.bit ⟨h,hh⟩ ⟨g,hg⟩ else fun _ _ => True
    else fun _ _ => True
  congr h g k l k' l' hk hl := by
    by_cases hh : Active A h
    · by_cases hg : Active B g
      · simp only [dite_eq_left hh,dite_eq_left hg]
        exact P.congr _ _ _ _ _ _ hk hl
      · simp [hg]
    · simp [hh]

theorem restore_physical (P : Physical (prune A) (prune B) n) :
    (keep A).physical (keep B) (extendPhysical P) = P := by
  have he : ((keep A).physical (keep B) (extendPhysical P)).bit = P.bit := by
    funext h g
    simp [Reindex.physical, keep, extendPhysical,h.property,g.property]
  generalize (keep A).physical (keep B) (extendPhysical P) = Q at he ⊢
  cases P
  cases Q
  simp only at he
  subst_vars
  rfl

theorem extend_exact {P : Physical (prune A) (prune B) n}
    (hp : P.Exact (activePins A B p)) : (extendPhysical P).Exact p := by
  refine ⟨?_,fun i j k l => ?_⟩
  · intro h g pin
    by_cases hh : Active A h
    · by_cases hg : Active B g
      · simp only [extendPhysical,dite_eq_left hh,dite_eq_left hg]
        exact hp.1 _ _ pin
      · simp [extendPhysical,hg]
    · simp [extendPhysical,hh]
  · have he := hp.2 i j k l
    rw [← restore_physical P] at he
    exact ((keep A).sum (keep B) (fun h g => indicator ((extendPhysical P).bit h g
      (k - if A.variant i h then 1 else 0)
      (l - if B.variant j g then 1 else 0))) i j).symm.trans he

/-- Deletion followed by duplication. It leaves no unused signal on
either side, even when the initial problem did contain such signals. -/
def normalized (A : Axis I H) := axis (prune A)

def normalizedPins (A : Axis I H) (B : Axis J G) (p : H → G → Prop) :=
  pins (activePins A B p)

theorem normalized_used (A : Axis I H) :
    ∀ h, ∃ i, Graph.inc (normalized A) i h :=
  used _ (prune_used A)

theorem normalized_separated (A : Axis I H) :
    ∀ i h f, Graph.inc (normalized A) i h → h ≠ f →
      ∃ j, Graph.inc (normalized A) j h ∧
        (normalized A).variant j h = (normalized A).variant i h ∧
        ¬Graph.inc (normalized A) j f :=
  separated (prune A)

theorem normalized_solves (A : Axis I H) (B : Axis J G) (p : H → G → Prop) :
    (∃ P : Data (normalized A) (normalized B), P.Solves (normalizedPins A B p)) ↔
      ∃ P : Data A B, P.Solves p := by
  rw [normalized, normalized, normalizedPins, solves_iff]
  constructor
  · rintro ⟨P,hp⟩
    exact ⟨_,extend_solves hp⟩
  · rintro ⟨P,hp⟩
    exact ⟨_,(keep A).solves (keep B) hp⟩

theorem normalized_exact (A : Axis I H) (B : Axis J G) (p : H → G → Prop) (n : ℕ) :
    (∃ P : Physical (normalized A) (normalized B) n, P.Exact (normalizedPins A B p)) ↔
      ∃ P : Physical A B n, P.Exact p := by
  rw [normalized, normalized, normalizedPins, exact_iff]
  constructor
  · rintro ⟨P,hp⟩
    exact ⟨_,extend_exact hp⟩
  · rintro ⟨P,hp⟩
    exact ⟨_,(keep A).exact_table (keep B) hp⟩


namespace Reindex
open Clock.Post

variable {K : Type} {T : Finset (Wire K → Bool)} {m : ℕ} [NeZero n] [NeZero m]
variable (R : Reindex A C) (S : Reindex B D) (P : Data A B)

omit [NeZero m] in
theorem row_link {h : H'} {d : (R.data S P).U.n h ∣ n} {y : Fin m}
    {a b : Fin n → Bool} (hl : ((R.data S P).rowChannel h d y).Link a b) :
    (P.rowChannel (R.signal h) d y).Link a b := by
  obtain ⟨g,f,t⟩ := hl
  exact ⟨S.signal g,f,t⟩

omit [NeZero n] in
theorem col_link {g : G'} {d : (R.data S P).V.n g ∣ m} {x : Fin n}
    {a b : Fin m → Bool} (hl : ((R.data S P).colChannel g d x).Link a b) :
    (P.colChannel (S.signal g) d x).Link a b := by
  obtain ⟨h,f,t⟩ := hl
  exact ⟨R.signal h,f,t⟩

/-- A readout witnessed on selected copies is already a readout on the
larger grid. The distinguished pair and all witnesses for the intermediate
links are transported by the same two maps. -/
def readout (W : Readout (R.data S P) T n m) : Readout P T n m where
  h := R.signal W.h
  g := S.signal W.g
  horizontal := W.horizontal
  vertical := W.vertical
  oneX := R.row_link S P W.oneX
  oneY := R.col_link S P W.oneY
  bits := W.bits
  u := W.u
  v := W.v
  hu := W.hu
  hv := W.hv
  markU := W.markU
  markV := W.markV
  select := W.select
  rows w z e j := by
    obtain ⟨h,c,hc⟩ := W.rows w z e j
    exact ⟨R.row_link S P h,c,R.row_link S P hc⟩
  cols w z e i := by
    obtain ⟨h,c,hc⟩ := W.cols w z e i
    exact ⟨R.col_link S P h,c,R.col_link S P hc⟩

end Reindex

/-- Transport the entire decoding obligation to the replicated axes. -/
theorem decode {K : Type} {T : Finset (Clock.Post.Wire K → Bool)}
    (hd : ∀ P : Data A B, P.Solves p →
      ∃ (n m : ℕ) (_ : NeZero n) (_ : NeZero m), Nonempty (Readout P T n m))
    (Q : Data (axis A) (axis B)) (hq : Q.Solves (pins p)) :
    ∃ (n m : ℕ) (_ : NeZero n) (_ : NeZero m), Nonempty (Readout Q T n m) := by
  obtain ⟨n,m,hn,hm,⟨W⟩⟩ := hd _ (restrict_solves hq)
  exact ⟨n,m,hn,hm,⟨(select A _).readout (select B _) Q W⟩⟩

end CodeCompletion.Grid.Replicate
