module

public import CodeCompletion.LiftConcreteVisibility

/-!
# Natural columns of an actual numbered cycle

Identifying starting vertices by their Q supports gives the natural
master rows together with the twin row at each b vertex. Each row
carries only the residue required by the order of its representative.
The construction admits arbitrary private master orders satisfying
the divisibility conditions in Orders, including rigid controls.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Lift.Cycle.Numbering

open ThreeWordCodes ThreeWordCodes.WordSeries Vertex
open scoped ThreeWordCodes.WordSeries Classical

variable {I S M : Type*} {l : Layout I S}

def base : Vertex I S → Vertex I S
  | a i => m i
  | z i => b i
  | signal s => delta s
  | u => u

theorem base_idem (u : Vertex I S) : base (base u) = base u := by cases u <;> rfl

structure Column (o : Orders I S) where
  site : Vertex I S
  idx : ℕ
  fixed : base site = site
  lt : idx < o.order site

variable {o : Orders I S}

theorem Column.eq_iff {s t : Column o} :
    s = t ↔ s.site = t.site ∧ s.idx = t.idx := by
  cases s
  cases t
  simp

instance [Finite (Vertex I S)] : Finite (Column o) :=
  Finite.of_injective
    (fun s : Column o => (s.site, (⟨s.idx,s.lt.trans_le (order_le o s.site)⟩ : Fin o.n)))
    (fun _ _ h => Column.eq_iff.mpr ⟨congrArg Prod.fst h,
      congrArg (fun x : Vertex I S × Fin o.n => x.2.val) h⟩)

def Column.parent : Column o → Option (Column o)
  | ⟨b i,e,_,lt⟩ => some ⟨m i,e,rfl,lt⟩
  | _ => none

theorem Column.parent_iff (s t : Column o) :
    s.parent = some t ↔ (∃ i, s.site = b i ∧ t.site = m i) ∧ s.idx = t.idx := by
  obtain ⟨u,d,hu,hd⟩ := s
  cases u <;> simp [Column.parent,Column.eq_iff,eq_comm]

variable (o)

def virtual : Central.Virtual (Column o) where
  parent := Column.parent
  short s t e := by
    obtain ⟨⟨i,_,ht⟩,_⟩ := (Column.parent_iff s t).mp e
    obtain ⟨v,k,hv,hk⟩ := t
    change v = m i at ht
    subst v
    rfl

def classify (r : Vertex I S × ℕ) : Column o :=
  ⟨base r.1,r.2 % o.order (base r.1),base_idem _,Nat.mod_lt _ (order_pos o _)⟩

theorem classify_section (t : Column o) : classify o (t.site,t.idx) = t := by
  apply Column.eq_iff.mpr
  simp [classify,t.fixed,Nat.mod_eq_of_lt t.lt]

theorem classify_onto : Function.Surjective (classify o) :=
  fun t => ⟨_,classify_section o t⟩

theorem allowed_base (u v : Vertex I S) : allowed o u v ↔ allowed o (base u) v := by
  cases u <;> simp only [base,allowed,right,choices]
  grind

theorem order_divides {u v : Vertex I S} (ha : allowed o u v) :
    o.order v ∣ o.order (base u) := by
  obtain ⟨j,h⟩ := ha
  cases u with
  | origin | m _ | a _ | b _ | z _ => exact order_dvd o _
  | c _ =>
    simp only [right,choices] at h
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact dvd_refl _
  | signal t | delta t =>
    simp only [right,choices] at h
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact dvd_refl _
    · exact o.dvd_master t

/-- Among the representatives, each row sees its own representative and
the twins also see the corresponding ordinary representative. -/
theorem allowed_fixed (u v : Vertex I S) (hv : base v = v) :
    allowed o u v ↔ base u = v ∨ ∃ i, base u = b i ∧ v = m i := by
  cases u <;> cases v <;> simp [base,right,choices,allowed,eq_comm] at hv ⊢

variable (l)

private theorem adjacent {u v : Vertex I S} (hu : u ≠ origin)
    (e : l.pos v = l.pos u + 1) : l.extra u v origin = 0 := by
  have ne : l.pos u ≠ l.pos origin := fun f => hu (l.inj f)
  unfold Layout.extra Layout.cross
  split_ifs <;> omega

private theorem to_m (i : I) (u : Vertex I S) (h : Orders.block i u) :
    l.extra u (m i) origin = 0 := by
  have ha : l.pos origin ≠ l.pos (a i) := fun e => by cases l.inj e
  have hb : l.pos origin ≠ l.pos (b i) := fun e => by cases l.inj e
  have hz : l.pos origin ≠ l.pos (z i) := fun e => by cases l.inj e
  have := l.az i
  have := l.zb i
  have := l.bm i
  unfold Layout.extra Layout.cross
  rcases h with rfl|rfl|rfl <;> split_ifs <;> omega

theorem charge_self (u : Vertex I S) : charge o l u u = 0 := by
  cases u <;> simp [charge,fee,Layout.extra,Layout.cross]

theorem fixed_zero (u v : Vertex I S) (hv : base v = v) (ha : allowed o u v) :
    charge o l u v = 0 := by
  rcases (allowed_fixed o u v hv).mp ha with rfl | ⟨i,h,rfl⟩
  · cases u with
    | a i => exact Nat.zero_add _ |>.trans (to_m l i (a i) (.inl rfl))
    | z i => exact Nat.zero_add _ |>.trans (adjacent l (by simp) (l.zb i))
    | signal t => exact Nat.zero_add _ |>.trans (adjacent l (by simp) (l.sd t))
    | _ => exact charge_self l o _
  · cases u <;> simp [base] at h
    · subst i
      exact Nat.zero_add _ |>.trans (to_m l _ _ (.inr (.inl rfl)))
    · subst i
      exact Nat.zero_add _ |>.trans (to_m l _ _ (.inr (.inr rfl)))


private theorem interval_cross (i : I) (v : Vertex I S)
    (h : ¬Orders.block i v) : l.cross (a i) v = l.cross (m i) v := by
  have ha : l.pos v ≠ l.pos (a i) := fun e => h (.inl (l.inj e))
  have hz : l.pos v ≠ l.pos (z i) := fun e => h (.inr (.inr (l.inj e)))
  have hb : l.pos v ≠ l.pos (b i) := fun e => h (.inr (.inl (l.inj e)))
  have := l.az i
  have := l.zb i
  have := l.bm i
  unfold Layout.cross
  split_ifs <;> omega

theorem signal_charge (i : I) (s : S) :
    charge o l (a i) (signal s) = charge o l (m i) (signal s) := by
  unfold charge Layout.extra
  rw [interval_cross l i (signal s) (by simp [Orders.block]),
    interval_cross l i origin (by simp [Orders.block])]
  rfl

theorem return_charge (s : S) :
    charge o l (delta s) (signal s) = o.period s := by
  have before : l.pos origin ≠ l.pos (signal s) := fun e => by cases l.inj e
  have after : l.pos origin ≠ l.pos (delta s) := fun e => by cases l.inj e
  have := l.sd s
  have := o.pos s
  simp only [charge,fee,Layout.extra,Layout.cross]
  split_ifs <;> omega

theorem charge_base (u v : Vertex I S) (ha : allowed o u v) :
    Nat.ModEq (o.order v) (charge o l u v) (charge o l (base u) v) := by
  by_cases hv : base v = v
  · rw [fixed_zero l o u v hv ha,fixed_zero l o _ v hv ((allowed_base o u v).mp ha)]
  cases v with
  | a _ | z _ => simp [Nat.ModEq,Orders.order,Nat.mod_one]
  | signal t =>
    cases u with
    | a i => rw [signal_charge,base]
    | z i => simp [allowed,right,choices] at ha
    | signal s =>
      have e : s = t := by simpa [allowed,right,choices] using ha
      subst t
      simp [base,charge_self,return_charge,Nat.ModEq,Orders.order]
    | _ => exact Nat.ModEq.refl _
  | _ => exact (hv rfl).elim

/-- All stable marker coefficients factor through this classification. -/
theorem limit_class (site : M → Vertex I S) (delay : M → ℕ) (u : Vertex I S) (d : ℕ) :
    (timing o l site delay).limit (u,d) =
      (timing o l site delay).limit ((classify o (u,d)).site,(classify o (u,d)).idx) := by
  funext i
  let v := site i
  by_cases ha : allowed o u v
  · have hb := (allowed_base o u v).mp ha
    have e : Nat.ModEq (o.order v) (charge o l u v + delay i) d ↔
        Nat.ModEq (o.order v) (charge o l (base u) v + delay i) (d % o.order (base u)) := by
      have h := (charge_base l o u v ha).add_right (delay i)
      unfold Nat.ModEq at h ⊢
      rw [h,Nat.mod_mod_of_dvd _ (order_divides o ha)]
    simp only [Central.Timing.limit,timing,classify]
    unfold v at e
    simp [e,show allowed o u (site i) from ha,show allowed o (base u) (site i) from hb]
  · have hb := mt (allowed_base o u v).mpr ha
    simp [Central.Timing.limit,timing,classify,show ¬allowed o u (site i) from ha,
      show ¬allowed o (base u) (site i) from hb]

variable {l} (B : Numbering l)

/-- Compression by natural rows gives the actual finite stable table. -/
def columns [Finite M] (site : M → Vertex I S) (delay : M → ℕ) :
    Central.Visibility (Vertex I S × ℕ) (Column o) M := by
  letI : Finite (Vertex I S) := B.vertex_finite
  exact (timing o l site delay).compress (classify o)
    (fun t => (timing o l site delay).limit (t.site,t.idx))
    (fun r => limit_class l o site delay r.1 r.2)

theorem columns_actual [Fintype M] (site : M → Vertex I S) (delay weight : M → ℕ)
    (u : Vertex I S) (d : ℕ) :
    (B.W o ⋆ B.weighted site delay weight) (B.arc u origin d) =
      ∑ i, (B.columns o site delay).actual (u,d) i * weight i :=
  B.weighted_coefficient o site delay weight u d


theorem column_seen (u : Vertex I S) (d : ℕ) (s : Column o) :
    (allowed o u s.site ∧ Visible (o.order s.site) (charge o l u s.site) s.idx d) ↔
      s = classify o (u,d) ∨ (classify o (u,d)).parent = some s := by
  rw [Column.eq_iff,Column.parent_iff]
  simp only [classify]
  by_cases ha : allowed o u s.site
  · have eq : o.order s.site = o.order (base u) := by
      rcases (allowed_fixed o _ _ s.fixed).mp ha with e|⟨i,e,f⟩
      · rw [e]
      · rw [e,f];rfl
    rw [fixed_zero l o _ _ s.fixed ha,Visible.natural s.lt,eq]
    have h := (allowed_fixed o _ _ s.fixed).mp ha
    simp only [ha,true_and,Nat.zero_le,Nat.sub_zero]
    grind
  · have h := mt (allowed_fixed o _ _ s.fixed).mpr ha
    grind

/-- The nonnegative marker of a column is visible on the corresponding
class and, for an ordinary column, on its twin. This is exact at every
delay, including the transient range. -/
theorem column_weight (u : Vertex I S) (d : ℕ) (s : Column o) :
    (B.W o ⋆ poly {B.arc s.site origin s.idx}) (B.arc u origin d) =
      (virtual o).weight s (classify o (u,d)) := by
  rw [B.atom_coefficient]
  simp only [Central.Virtual.weight,virtual,column_seen o]
  have no (t : Column o) : t.parent ≠ some t := by
    intro h
    obtain ⟨⟨i,hb,hm⟩,_⟩ := (t.parent_iff t).mp h
    cases hb.symm.trans hm
  by_cases e : s = classify o (u,d)
  · subst s
    simp [no]
  · by_cases ep : (classify o (u,d)).parent = some s <;> simp [e,ep]

theorem column_sum [Fintype (Column o)] (weight : Column o → ℕ) (u : Vertex I S) (d : ℕ) :
    (B.W o ⋆ B.weighted Column.site Column.idx weight) (B.arc u origin d) =
      ∑ i, weight i * (virtual o).weight i (classify o (u,d)) := by
  unfold weighted
  rw [finite_conv _ (fun i : Column o => poly {B.arc i.site origin i.idx})]
  exact Finset.sum_congr rfl fun i _ => by rw [B.column_weight,Nat.mul_comm]

end CodeCompletion.Lift.Cycle.Numbering
