module

public import CodeCompletion.LiftConcreteVisibilityBridge

/-!
# Residue indices for central markers

The index of a natural marker is its literal delay. A late copy of
that index stores the first congruent delay at or above the specified
threshold. This permits evaluation of stable sums without reducing the
delays used for the actual word series.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Lift.Cycle.Numbering

open scoped Classical

variable {I S M : Type*}

abbrev NaturalIndex (o : Orders I S) := Σ v, Fin (o.order v)

abbrev LateIndex (o : Orders I S) := NaturalIndex o × Bool

/-- The selected residue is computed using signed subtraction. -/
def residue (o : Orders I S) (l : Layout I S) (u : Vertex I S) (d : ℕ) (v : Vertex I S) :
    Fin (o.order v) :=
  ⟨(((d : ℤ) - charge o l u v) % (o.order v : ℤ)).toNat,by
    have pos : 0 < (o.order v : ℤ) := by exact_mod_cast order_pos o v
    exact (Int.toNat_lt (Int.emod_nonneg _ pos.ne')).mpr (Int.emod_lt_of_pos _ pos)⟩

/-- The late copy has the indicated residue, with a literal delay at
least the extra cost required at this vertex. -/
def stored (o : Orders I S) (extra : Vertex I S → ℕ) (m : LateIndex o) : ℕ :=
  if m.2 then
    extra m.1.1 + (((m.1.2.val : ℤ) - extra m.1.1) % (o.order m.1.1 : ℤ)).toNat
  else m.1.2.val

private theorem residue_eq {n : ℕ} (p : Fin n) (c d : ℕ) :
    Nat.ModEq n (c + p.val) d ↔ p.val = (((d : ℤ) - c) % (n : ℤ)).toNat := by
  have hn : 0 < (n : ℤ) := by have := p.isLt; omega
  unfold Nat.ModEq
  rw [← Int.natCast_inj, Int.natCast_emod, Int.natCast_emod, Int.natCast_add,
    ← Int.emod_sub_cancel_right (m := (c:ℤ) + p.val) (c : ℤ),add_sub_cancel_left,
    Int.emod_eq_of_lt (by omega) (by omega),← Int.natCast_inj (m := p.val),
    Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')]

variable (o : Orders I S) (l : Layout I S)

theorem residue_iff (u : Vertex I S) (d : ℕ) (v : Vertex I S) (e : Fin (o.order v)) :
    Nat.ModEq (o.order v) (charge o l u v + e.val) d ↔ e = residue o l u d v := by
  rw [residue_eq,Fin.ext_iff]
  rfl

theorem residue_cast (u : Vertex I S) (d : ℕ) (v : Vertex I S) :
    ((residue o l u d v).val : ℤ) = ((d : ℤ) - charge o l u v) % (o.order v : ℤ) := by
  have pos : 0 < (o.order v : ℤ) := by exact_mod_cast order_pos o v
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')

theorem stored_range (extra : Vertex I S → ℕ) (m : LateIndex o) :
    let a := if m.2 then extra m.1.1 else 0
    ∃ k < o.order m.1.1, stored o extra m = a + k := by
  rcases m with ⟨⟨v,e⟩,b⟩
  cases b with
  | false => exact ⟨e.val,e.isLt,(Nat.zero_add _).symm⟩
  | true =>
    have pos : 0 < (o.order v : ℤ) := by exact_mod_cast order_pos o v
    exact ⟨_,(Int.toNat_lt (Int.emod_nonneg _ pos.ne')).mpr (Int.emod_lt_of_pos _ pos),rfl⟩

theorem stored_mod (extra : Vertex I S → ℕ) (m : LateIndex o) :
    Nat.ModEq (o.order m.1.1) (stored o extra m) m.1.2.val := by
  rcases m with ⟨⟨v,e⟩,b⟩
  cases b with
  | false => exact Nat.ModEq.refl _
  | true =>
    have pos : 0 < (o.order v : ℤ) := by exact_mod_cast order_pos o v
    let k : Fin (o.order v) :=
      ⟨(((e.val : ℤ) - extra v) % (o.order v : ℤ)).toNat,
        (Int.toNat_lt (Int.emod_nonneg _ pos.ne')).mpr (Int.emod_lt_of_pos _ pos)⟩
    exact (residue_eq k (extra v) e.val).mpr rfl

theorem stored_iff (extra : Vertex I S → ℕ) (u : Vertex I S) (d : ℕ) (m : LateIndex o) :
    Nat.ModEq (o.order m.1.1) (charge o l u m.1.1 + stored o extra m) d ↔
      m.1.2 = residue o l u d m.1.1 := by
  rw [← residue_iff]
  have e := (stored_mod o extra m).add_left (charge o l u m.1.1)
  exact ⟨e.symm.trans,e.trans⟩


variable {l} (B : Numbering l)

/-- Evaluation of a stable row without replacing its initial vertex by
the representative of its class. -/
theorem columns_stable [Finite M] (site : M → Vertex I S) (delay : M → ℕ)
    (u : Vertex I S) (d : ℕ) (i : M) :
    (B.columns o site delay).stable (classify o (u,d)) i =
      (timing o l site delay).limit (u,d) i :=
  congrFun (limit_class l o site delay u d).symm i

variable [Fintype (Vertex I S)]

abbrev naturalColumns :=
  B.columns o (fun m : NaturalIndex o => m.1) (fun m => m.2.val)

abbrev lateColumns (extra : Vertex I S → ℕ) :=
  B.columns o (fun m : LateIndex o => m.1.1) (stored o extra)

theorem natural_stable (u : Vertex I S) (d : ℕ) (m : NaturalIndex o) :
    (B.naturalColumns o).stable (classify o (u,d)) m =
      if allowed o u m.1 ∧ m.2 = residue o l u d m.1 then 1 else 0 := by
  rw [naturalColumns,columns_stable]
  simp only [Central.Timing.limit,timing,residue_iff]

theorem late_stable (extra : Vertex I S → ℕ) (u : Vertex I S) (d : ℕ) (m : LateIndex o) :
    (B.lateColumns o extra).stable (classify o (u,d)) m =
      if allowed o u m.1.1 ∧ m.1.2 = residue o l u d m.1.1 then 1 else 0 := by
  rw [lateColumns,columns_stable]
  simp only [Central.Timing.limit,timing,stored_iff]

/-- At a late marker the transient interval ends at contact cost plus
the extra threshold. The indexing residue itself does not move the
onset of the congruence test. -/
theorem late_actual (extra : Vertex I S → ℕ) (u : Vertex I S) (d : ℕ) (m : LateIndex o) :
    (B.lateColumns o extra).actual (u,d) m =
      (B.lateColumns o extra).stable (classify o (u,d)) m *
        (1 - Central.early d (charge o l u m.1.1 + (if m.2 then extra m.1.1 else 0))) := by
  obtain ⟨k,hk,eq⟩ := stored_range o extra m
  rw [lateColumns,columns_stable]
  exact (timing o l (fun m : LateIndex o => m.1.1) (stored o extra)).first_contact
    (u,d) m (k := k) (p := if m.2 then extra m.1.1 else 0) eq hk

theorem natural_actual (u : Vertex I S) (d : ℕ) (m : NaturalIndex o) :
    (B.naturalColumns o).actual (u,d) m =
      (B.naturalColumns o).stable (classify o (u,d)) m *
        (1 - Central.early d (charge o l u m.1)) := by
  rw [naturalColumns,columns_stable]
  exact (timing o l (fun m : NaturalIndex o => m.1) (fun m => m.2.val)).first_contact
    (u,d) m (k := m.2.val) (p := 0) (Nat.zero_add _).symm m.2.isLt

/-- Eliminate the unique natural marker index at each allowed vertex. -/
theorem natural_sum (u : Vertex I S) (d : ℕ) (f : NaturalIndex o → ℕ) :
    (∑ i, (B.naturalColumns o).stable (classify o (u,d)) i * f i) =
      ∑ v with allowed o u v, f ⟨v,residue o l u d v⟩ := by
  rw [Fintype.sum_sigma,Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : allowed o u v <;> simp [natural_stable,h]

/-- Both delay flags use the same selected residue. They can have
different actual coefficients until the late marker is visible. -/
theorem late_sum (extra : Vertex I S → ℕ) (u : Vertex I S) (d : ℕ) (f : LateIndex o → ℕ) :
    (∑ i, (B.lateColumns o extra).stable (classify o (u,d)) i * f i) =
      ∑ v with allowed o u v, ∑ b : Bool, f (⟨v,residue o l u d v⟩,b) := by
  rw [Fintype.sum_prod_type,Fintype.sum_sigma,Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  by_cases h : allowed o u v <;> simp [late_stable,h]


/-- The order of factors appearing in the right-hand sum of an
evaluation. -/
theorem natural_weight (s : Column o) (f g : NaturalIndex o → ℕ) :
    (∑ i, f i * (B.naturalColumns o).stable s i * g i) =
      ∑ v with allowed o s.site v,
        f ⟨v,residue o l s.site s.idx v⟩ * g ⟨v,residue o l s.site s.idx v⟩ := by
  rw [← B.natural_sum o s.site s.idx (fun i => f i * g i),classify_section]
  exact Finset.sum_congr rfl fun i _ => by ac_rfl

variable {J T : Type*} {r : Layout J T} (R : Numbering r) (p : Orders J T)
    [Fintype (Vertex J T)]

/-- Both vertex sums obtained from the matrix of prescribed pairs.
The arbitrary weight may retain every index, including the late flag. -/
theorem collect_stable (extra : Vertex I S → ℕ) (u : Vertex I S) (d : ℕ) (s : Column p)
    (tx f : LateIndex o → NaturalIndex p → ℕ) :
    (∑ i, (B.lateColumns o extra).stable (classify o (u,d)) i *
      ∑ j, tx i j * (R.naturalColumns p).stable s j * f i j) =
    ∑ v with allowed o u v, ∑ b : Bool, ∑ w with allowed p s.site w,
      let i : LateIndex o := (⟨v,residue o l u d v⟩,b)
      let j : NaturalIndex p := ⟨w,residue p r s.site s.idx w⟩
      tx i j * f i j := by
  simp only [B.late_sum o extra u d,R.natural_weight p s]

end CodeCompletion.Lift.Cycle.Numbering
