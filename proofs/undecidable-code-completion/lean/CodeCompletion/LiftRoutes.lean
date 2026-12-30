module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Basic

/-! # The four cycle route calculations

For fixed endpoints, an arc is indexed by the number of turns beyond the first
arrival. Decompositions record the intermediate vertex, the number of full
blocks at that vertex and the final delay. In a route via `u`, the offset is
the delay of the initial contact plus the turn (if any) contributed by the
detour. Ordinary signals and controls use the same calculation. The outer
cycle is the special case in which every period is one.
-/

@[expose] public section
namespace CodeCompletion.Lift.Cycle

variable {V : Type*}

/-- Pivot vertex, number of blocks of turns, final delay. -/
abbrev Split (V : Type*) := V × ℕ × ℕ

/-- Decompositions passing through a fixed pivot. -/
def via (v : V) (n offset : ℕ) (keep : ℕ → Prop) (d : ℕ) (x : Split V) : Prop :=
  x.1 = v ∧ x.2.2 < n ∧ keep x.2.2 ∧ d = offset + (x.2.2 + n * x.2.1)

/-- The possible split at a given pivot is forced by Euclidean division. -/
theorem via_iff (v : V) {n : ℕ} (hn : 0 < n) (offset : ℕ)
    (keep : ℕ → Prop) (d : ℕ) (x : Split V) :
    via v n offset keep d x ↔ offset ≤ d ∧ keep ((d-offset) % n) ∧
      x = (v, (d-offset) / n, (d-offset) % n) := by
  rcases x with ⟨w,q,k⟩
  constructor
  · rintro ⟨rfl,hk,hkeep,rfl⟩
    change k < n at hk
    simp only [Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk,
      Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hk, Nat.zero_add]
    exact ⟨Nat.le_add_right _ _,hkeep,trivial⟩
  · rintro ⟨ho,hkeep,he⟩
    rw [he]
    exact ⟨rfl,Nat.mod_lt _ hn,hkeep,by rw [Nat.mod_add_div]; omega⟩

private theorem full (v : V) {n : ℕ} (hn : 0 < n) (d : ℕ) :
    ∃! x, via v n 0 (fun _ => True) d x := by
  simp only [via_iff v hn, Nat.zero_le,true_and]
  exact ⟨_,rfl,fun _ e => e⟩

private theorem via_direct (v : V) {s j : ℕ} (hs : 0 < s) (hj : j < s)
    (d : ℕ) (x : Split V) :
    via v s j (fun k => k = 0) d x ↔
      d % s = j ∧ x = (v,(d-j)/s,0) := by
  rw [via_iff _ hs]
  constructor
  · rintro ⟨h,hk,rfl⟩
    have e : d = j + s * ((d-j)/s) := by
      have := Nat.mod_add_div (d-j) s
      omega
    exact ⟨by conv => lhs; rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
      , by rw [hk]⟩
  · rintro ⟨eq,rfl⟩
    have hd := Nat.mod_add_div d s
    have je : j ≤ d := by omega
    have he : d - j = s * (d / s) := by omega
    have hk : (d-j)%s = 0 := by rw [he,Nat.mul_mod_right]
    exact ⟨je,hk,by rw [hk]⟩

/-- A direct contact supplies the residue suppressed at a master. -/
theorem omitted (u v : V) {n s j : ℕ} (hn : 0 < n) (hs : 0 < s)
    (dvd : s ∣ n) (hj : j < s) (d : ℕ) :
    ∃! x, via u n 0 (fun k => k % s ≠ j) d x ∨
      via v s j (fun k => k = 0) d x := by
  simp only [via_iff u hn,Nat.zero_le,Nat.sub_zero,Nat.mod_mod_of_dvd _ dvd,
    via_direct v hs hj, true_and]
  by_cases h : d % s = j <;> simp only [h,ne_eq,not_true_eq_false,false_and,
    or_false,true_and,false_or,not_false_eq_true] <;> exact ⟨_,rfl,fun _ e => e⟩

/-- At the private master, passing to the immediate successor and
returning adds a turn. Multiples of the signal order are exactly the
delays no longer supplied by that detour, including delay zero. -/
theorem private_return (u v : V) {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (dvd : s ∣ n) (d : ℕ) :
    ∃! x, via u n 1 (fun k => k % s ≠ s - 1) d x ∨
      via v s 0 (fun k => k = 0) d x := by
  simp only [via_iff u hn,Nat.mod_mod_of_dvd _ dvd,via_direct v hs hs]
  have step : 1 ≤ d ∧ (d-1)%s ≠ s-1 ↔ d%s ≠ 0 := by
    cases d with
    | zero => simp
    | succ d =>
      have eq : d.succ % s = (d % s + 1) % s := by
        have h : d.succ = (d%s+1) + s * (d/s) := by
          have := Nat.mod_add_div d s
          omega
        rw [h,Nat.add_mul_mod_self_left]
      rw [eq,Nat.succ_sub_one]
      have := Nat.mod_lt d hs
      by_cases last : d%s + 1 = s
      · rw [last,Nat.mod_self]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : d%s+1 < s)]
        omega
  simp only [← and_assoc,step]
  by_cases h : d%s = 0 <;> simp only [h,ne_eq,not_true_eq_false,false_and,
    or_false,true_and,false_or,not_false_eq_true] <;> exact ⟨_,rfl,fun _ e => e⟩


/-- The order table. An absent incidence has no delay. -/
structure Orders (I S : Type*) where
  n : ℕ
  positive : 0 < n
  period : S → ℕ
  pos : ∀ s, 0 < period s
  divides : ∀ s, period s ∣ n
  /-- Ordinary signals have private masters of order n. The private
  master of a control is itself rigid, with order one. -/
  master : S → ℕ
  master_pos : ∀ s, 0 < master s
  master_dvd : ∀ s, master s ∣ n
  dvd_master : ∀ s, period s ∣ master s
  delay : I → S → Option ℕ
  lt : ∀ i s j, delay i s = some j → j < period s

inductive Vertex (I S : Type*)
  | origin
  | m (i : I)
  | c (i : I)
  | a (i : I)
  | b (i : I)
  | z (i : I)
  | signal (s : S)
  | delta (s : S)

namespace Orders
variable {I S : Type*} (o : Orders I S)

open Vertex

def block (i : I) (v : Vertex I S) : Prop := v = a i ∨ v = b i ∨ v = z i

/-- Precisely the delay classes omitted from m and retained at b. -/
def missing (i : I) (v : Vertex I S) (k : ℕ) : Prop :=
  ∃ s j, v = signal s ∧ o.delay i s = some j ∧ k % o.period s = j

def order : Vertex I S → ℕ
  | origin | m _ | b _ => o.n
  | delta s => o.master s
  | signal s => o.period s
  | _ => 1

/-- The P table. The bound by the pivot order is part of `via`. -/
def keep : Vertex I S → Vertex I S → ℕ → Prop
  | origin, _, _ => True
  | m i, v, k => ¬block i v ∧ ¬o.missing i v k
  | c i, v, _ => ¬block i v
  | a i, v, _ => block i v
  | b i, v, k => v = a i ∨ v = b i ∨ o.missing i v k
  | z i, v, _ => v = z i
  | signal s, v, k => v = signal s ∧ k = 0
  | delta s, v, k => v = signal s → k % o.period s ≠ o.period s - 1

/-- A Q contact to a pivot followed by turns, then a P arc. -/
def contact (u v : Vertex I S) (offset d : ℕ) : Split (Vertex I S) → Prop :=
  via u (o.order u) offset (fun k => o.keep u v k) d

open scoped Classical

/-- The Q table with offsets for the active routes. For a route to
the initial signal through its own private master, the first return
is reached one turn later than the identity. -/
def routes (u v : Vertex I S) (d : ℕ) (x : Split (Vertex I S)) : Prop :=
  match u with
  | origin => o.contact origin v 0 d x
  | m i | a i =>
    o.contact (m i) v 0 d x ∨ o.contact (a i) v 0 d x ∨
      ∃ s j, o.delay i s = some j ∧ o.contact (signal s) v j d x
  | c i => o.contact (c i) v 0 d x ∨ o.contact (a i) v 0 d x
  | b i | z i =>
    o.contact (m i) v 0 d x ∨ o.contact (b i) v 0 d x ∨ o.contact (z i) v 0 d x
  | delta s => o.contact (delta s) v 0 d x ∨ o.contact (signal s) v (o.period s-1) d x
  | signal s =>
    o.contact (delta s) v (if v = signal s then 1 else 0) d x ∨
      o.contact (signal s) v 0 d x


private theorem via_false (u : V) (n j d : ℕ) (x : Split V) :
    ¬via u n j (fun _ => False) d x := fun h => h.2.2.1

private theorem signal_contact (s : S) (v : Vertex I S) (j d : ℕ)
    (x : Split (Vertex I S)) :
    o.contact (signal s) v j d x ↔ v = signal s ∧
      via (signal s) (o.period s) j (fun k => k = 0) d x := by
  simp only [contact,keep,order,via]
  tauto

private theorem ordinary (i : I) (v : Vertex I S) (d : ℕ) :
    ∃! x, o.contact (m i) v 0 d x ∨ o.contact (a i) v 0 d x ∨
      ∃ s j, o.delay i s = some j ∧ o.contact (signal s) v j d x := by
  by_cases h : ∃ s j, v = signal s ∧ o.delay i s = some j
  · obtain ⟨s,j,rfl,hj⟩ := h
    have acts (x : Split (Vertex I S)) :
        (∃ t k, o.delay i t = some k ∧ o.contact (signal t) (signal s) k d x) ↔
          via (signal s) (o.period s) j (fun k => k = 0) d x := by
      simp only [signal_contact,Vertex.signal.injEq]
      constructor
      · rintro ⟨t,k,hk,rfl,hx⟩
        obtain rfl := Option.some.inj (hj.symm.trans hk)
        exact hx
      · exact fun hx => ⟨s,j,hj,rfl,hx⟩
    have gap (k : ℕ) : o.missing i (signal s) k ↔ k % o.period s = j := by
      simp [missing,hj]
      exact eq_comm
    simp only [acts]
    simp [contact,order,keep,block,gap,via_false]
    exact omitted _ _ o.positive (o.pos s) (o.divides s) (o.lt _ _ _ hj) d
  · have no (x : Split (Vertex I S)) :
        ¬(∃ s j, o.delay i s = some j ∧ o.contact (signal s) v j d x) := by
      rintro ⟨s,j,hj,hs⟩
      exact h ⟨s,j,(o.signal_contact _ _ _ _ _ |>.mp hs).1,hj⟩
    have gap (k : ℕ) : ¬o.missing i v k := by
      rintro ⟨s,j,hs,hj,_⟩
      exact h ⟨s,j,hs,hj⟩
    simp only [no,or_false]
    by_cases b : block i v
    · simp [contact,order,keep,b,via_false]
      exact full _ (by decide : 0 < 1) d
    · simp [contact,order,keep,b,gap,via_false]
      exact full _ o.positive d


private theorem twins (i : I) (v : Vertex I S) (d : ℕ) :
    ∃! x, o.contact (m i) v 0 d x ∨ o.contact (b i) v 0 d x ∨
      o.contact (z i) v 0 d x := by
  by_cases h : block i v
  · rcases h with rfl | rfl | rfl
    · simp [contact,order,keep,block,via_false]
      exact full _ o.positive d
    · simp [contact,order,keep,block,via_false]
      exact full _ o.positive d
    · simp [contact,order,keep,block,missing,via_false]
      exact full _ (by decide : 0 < 1) d
  · have ha : v ≠ a i := fun e => h (Or.inl e)
    have hb : v ≠ b i := fun e => h (Or.inr (Or.inl e))
    have hz : v ≠ z i := fun e => h (Or.inr (Or.inr e))
    simp [contact,order,keep,h,ha,hb,hz,via_false]
    simp only [via_iff _ o.positive,Nat.sub_zero,Nat.zero_le,true_and]
    by_cases hm : o.missing i v (d % o.n) <;> simp only [hm,not_true_eq_false,
      not_false_eq_true,false_and,true_and,or_false,false_or] <;> exact ⟨_,rfl,fun _ e => e⟩

private theorem controls (i : I) (v : Vertex I S) (d : ℕ) :
    ∃! x, o.contact (c i) v 0 d x ∨ o.contact (a i) v 0 d x := by
  by_cases h : block i v <;> simp [contact,order,keep,h,via_false] <;>
    exact full _ (by decide : 0 < 1) d

private theorem private_master (s : S) (v : Vertex I S) (d : ℕ) :
    ∃! x, o.contact (delta s) v 0 d x ∨ o.contact (signal s) v (o.period s-1) d x := by
  by_cases h : v = signal s
  · subst v
    simp [contact,order,keep]
    have := o.pos s
    exact omitted _ _ (o.master_pos s) (o.pos s) (o.dvd_master s) (by omega) d
  · simp [contact,order,keep,h,via_false]
    exact full _ (o.master_pos s) d

private theorem ordinary_signal (s : S) (v : Vertex I S) (d : ℕ) :
    ∃! x, o.contact (delta s) v (if v = signal s then 1 else 0) d x ∨
      o.contact (signal s) v 0 d x := by
  by_cases h : v = signal s
  · subst v
    simp [contact,order,keep]
    exact private_return _ _ (o.master_pos s) (o.pos s) (o.dvd_master s) d
  · simp [contact,order,keep,h,via_false]
    exact full _ (o.master_pos s) d

/-- All route tables give one and only one split at each delay,
for arbitrary incidences subject to the delay and divisibility bounds. -/
theorem unique (u v : Vertex I S) (d : ℕ) : ∃! x, o.routes u v d x := by
  cases u with
  | origin => exact full _ o.positive d
  | m i | a i => exact o.ordinary i v d
  | c i => exact o.controls i v d
  | b i | z i => exact o.twins i v d
  | signal s => exact o.ordinary_signal s v d
  | delta s => exact o.private_master s v d


end Orders

open Vertex

variable {I S : Type*}

/-- Consecutive columns in a cyclic layout. Their absolute starting
positions and the ordering of whole blocks are unrestricted. -/
structure Layout (I S : Type*) where
  pos : Vertex I S → ℕ
  inj : Function.Injective pos
  ca : ∀ i, pos (a i) = pos (c i) + 1
  az : ∀ i, pos (z i) = pos (a i) + 1
  zb : ∀ i, pos (b i) = pos (z i) + 1
  bm : ∀ i, pos (m i) = pos (b i) + 1
  sd : ∀ s, pos (delta s) = pos (signal s) + 1

namespace Layout
open scoped Classical
variable (l : Layout I S)

/-- An origin crossing on the shortest arc. -/
def cross (u v : Vertex I S) : ℕ := if l.pos v < l.pos u then 1 else 0

/-- The extra turn in the concatenation of two shortest arcs. -/
def extra (u w v : Vertex I S) : ℕ :=
  l.cross u w + l.cross w v - l.cross u v

theorem crossing (u w v : Vertex I S) :
    l.cross u w + l.cross w v = l.cross u v + l.extra u w v := by
  unfold extra cross
  split_ifs <;> omega

private theorem initial (u v : Vertex I S) : l.extra u u v = 0 := by
  simp [extra,cross]

private theorem final (u v : Vertex I S) : l.extra u v v = 0 := by
  simp [extra,cross]

private theorem successor {u w : Vertex I S} (adj : l.pos w = l.pos u + 1)
    (v : Vertex I S) : l.extra u w v = if v = u then 1 else 0 := by
  have e : v = u ↔ l.pos v = l.pos u := l.inj.eq_iff.symm
  simp only [e]
  unfold extra cross
  split_ifs <;> omega

private theorem through_m {i : I} {u v : Vertex I S}
    (hu : Orders.block i u) (hv : ¬Orders.block i v) :
    l.extra u (m i) v = 0 := by
  have ha : l.pos v ≠ l.pos (a i) := fun h => hv (Or.inl (l.inj h))
  have hb : l.pos v ≠ l.pos (b i) := fun h => hv (Or.inr (Or.inl (l.inj h)))
  have hz : l.pos v ≠ l.pos (z i) := fun h => hv (Or.inr (Or.inr (l.inj h)))
  have := l.az i
  have := l.zb i
  have := l.bm i
  unfold extra cross
  rcases hu with rfl | rfl | rfl <;> split_ifs <;> omega

private theorem through_a {i : I} {v : Vertex I S} (hv : Orders.block i v) :
    l.extra (m i) (a i) v = 0 := by
  have := l.az i
  have := l.zb i
  have := l.bm i
  unfold extra cross
  rcases hv with rfl | rfl | rfl <;> split_ifs <;> omega

end Layout

namespace Orders
variable (o : Orders I S) (l : Layout I S)

/-- A split with a Q contact at delay j and a P arc, calculating the
turns in the concatenation directly from the cyclic positions. -/
def pathVia (u w v : Vertex I S) (j d : ℕ) (x : Split (Vertex I S)) : Prop :=
  o.contact w v (j + l.extra u w v) d x

/-- All choices of the Q contact (the identity included). -/
def pathSplit (u v : Vertex I S) (d : ℕ) (x : Split (Vertex I S)) : Prop :=
  match u with
  | origin => o.pathVia l u origin v 0 d x
  | m i | a i =>
    o.pathVia l u (m i) v 0 d x ∨ o.pathVia l u (a i) v 0 d x ∨
      ∃ s j, o.delay i s = some j ∧ o.pathVia l u (signal s) v j d x
  | c i => o.pathVia l u (c i) v 0 d x ∨ o.pathVia l u (a i) v 0 d x
  | b i | z i =>
    o.pathVia l u (m i) v 0 d x ∨ o.pathVia l u (b i) v 0 d x ∨
      o.pathVia l u (z i) v 0 d x
  | delta s => o.pathVia l u (delta s) v 0 d x ∨
      o.pathVia l u (signal s) v (o.period s-1) d x
  | signal s => o.pathVia l u (delta s) v 0 d x ∨ o.pathVia l u (signal s) v 0 d x

private theorem offset (u w v : Vertex I S) (j d : ℕ) (x : Split (Vertex I S))
    (h : o.keep w v x.2.2 → l.extra u w v = 0) :
    o.pathVia l u w v j d x ↔ o.contact w v j d x := by
  by_cases hk : o.keep w v x.2.2
  · rw [pathVia,h hk,Nat.add_zero]
  · simp [pathVia,contact,via,hk]

private theorem signal_offset (u v : Vertex I S) (s : S) (j d : ℕ)
    (x : Split (Vertex I S)) :
    o.pathVia l u (signal s) v j d x ↔ o.contact (signal s) v j d x := by
  apply o.offset
  intro h
  have he : v = signal s := h.1
  rw [he]
  exact l.final _ _


private theorem master_offset (i : I) (u v : Vertex I S) (d : ℕ)
    (x : Split (Vertex I S)) (hu : block i u) :
    o.pathVia l u (m i) v 0 d x ↔ o.contact (m i) v 0 d x :=
  o.offset l _ _ _ _ _ _ fun hk => l.through_m hu hk.1

/-- Only the return from a signal through its own private master
can add a turn on an active route. -/
theorem normalize (u v : Vertex I S) (d : ℕ) (x : Split (Vertex I S)) :
    o.pathSplit l u v d x ↔ o.routes u v d x := by
  have self (w : Vertex I S) :
      o.pathVia l w w v 0 d x ↔ o.contact w v 0 d x :=
    o.offset l _ _ _ _ _ _ (fun _ => l.initial _ _)
  cases u with
  | origin => exact self _
  | m i =>
    have ha : o.pathVia l (m i) (a i) v 0 d x ↔ o.contact (a i) v 0 d x :=
      o.offset l _ _ _ _ _ _ (fun h => l.through_a h)
    simp only [pathSplit,routes,self,ha,signal_offset]
  | a i =>
    have hm := o.master_offset l i (a i) v d x (Or.inl rfl)
    simp only [pathSplit,routes,self,hm,signal_offset]
  | c i =>
    have ha : o.pathVia l (c i) (a i) v 0 d x ↔ o.contact (a i) v 0 d x := by
      apply o.offset
      intro hk
      rw [l.successor (l.ca i)]
      have ne : v ≠ c i := by
        change block i v at hk
        rcases hk with rfl | rfl | rfl <;> simp
      simp [ne]
    simp only [pathSplit,routes,self,ha]
  | b i =>
    have hm := o.master_offset l i (b i) v d x (Or.inr (Or.inl rfl))
    have hz : o.pathVia l (b i) (z i) v 0 d x ↔ o.contact (z i) v 0 d x := by
      apply o.offset
      intro h
      rw [show v = z i from h]
      exact l.final _ _
    simp only [pathSplit,routes,self,hm,hz]
  | z i =>
    have hm := o.master_offset l i (z i) v d x (Or.inr (Or.inr rfl))
    have hb : o.pathVia l (z i) (b i) v 0 d x ↔ o.contact (b i) v 0 d x := by
      apply o.offset
      intro hk
      rw [l.successor (l.zb i)]
      have ne : v ≠ z i := by
        rintro rfl
        simp [keep,missing] at hk
      simp [ne]
    simp only [pathSplit,routes,self,hm,hb]
  | delta s => simp only [pathSplit,routes,self,signal_offset]
  | signal s =>
    simp only [pathSplit,routes,pathVia,l.successor (l.sd s),Nat.zero_add,l.initial]

/-- Every cycle arc admits exactly one Q, full-turn blocks, P split.
Both the intermediate phase and the two turn counts are unique. -/
theorem path_unique (u v : Vertex I S) (d : ℕ) : ∃! x, o.pathSplit l u v d x := by
  simp only [normalize]
  exact o.unique u v d

end Orders

/-- Visibility of a marker at delay k through a contact of total cost
`cost` (contact delay plus possible turn), with blocks of order n. The
marker itself need not have natural delay. -/
def Visible (n cost k d : ℕ) : Prop :=
  ∃ q, d = cost + (k + n*q)

namespace Visible

variable {n cost k d period : ℕ}

theorem criterion : Visible n cost k d ↔
    cost + k ≤ d ∧ Nat.ModEq n (cost+k) d := by
  constructor
  · rintro ⟨q,rfl⟩
    have le : cost + k ≤ cost + (k + n*q) := by omega
    exact ⟨le,(Nat.modEq_iff_dvd' le).mpr ⟨q,by omega⟩⟩
  · rintro ⟨le,h⟩
    obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' le).mp h
    exact ⟨q,by omega⟩

theorem monotone (h : Visible n cost k d) (dvd : n ∣ period) :
    Visible n cost k (d+period) := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨r,rfl⟩ := dvd
  exact ⟨q+r,by rw [Nat.mul_add]; omega⟩

/-- Among natural markers there is one visible delay as soon as the
contact is available, and none before then. -/
theorem natural (hk : k < n) :
    Visible n cost k d ↔ cost ≤ d ∧ (d-cost)%n = k := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨by omega,by rw [Nat.add_sub_cancel_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hk]⟩
  · rintro ⟨le,rfl⟩
    exact ⟨(d-cost)/n,by rw [Nat.mod_add_div]; omega⟩

theorem unique_natural (hn : 0 < n) (le : cost ≤ d) :
    ∃! k, k < n ∧ Visible n cost k d := by
  have bound := Nat.mod_lt (d-cost) hn
  exact ⟨_,⟨bound,(natural bound).mpr ⟨le,rfl⟩⟩,fun k h =>
    ((natural h.1).mp h.2).2.symm⟩

/-- Once a finite list has stabilized, congruence modulo any common
period determines every entry of its visibility list. -/
theorem stable_list {J : Type*} (L : List J) (order fee delay : J → ℕ)
    (divides : ∀ i ∈ L, order i ∣ period) :
    ∃ b : ℕ, ∀ d e : ℕ, b ≤ d → b ≤ e → Nat.ModEq period d e →
      ∀ i ∈ L, Visible (order i) (fee i) (delay i) d ↔
        Visible (order i) (fee i) (delay i) e := by
  induction L with
  | nil => exact ⟨0,fun _ _ _ _ _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons i L ih =>
    obtain ⟨b,hb⟩ := ih (fun j hj => divides j (List.mem_cons_of_mem _ hj))
    refine ⟨max b (fee i + delay i),?_⟩
    intro d e hd he h j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · have eq := h.of_dvd (divides j (.head _))
      rw [criterion,criterion]
      exact ⟨fun a => ⟨by omega,a.2.trans eq⟩,fun a => ⟨by omega,a.2.trans eq.symm⟩⟩
    · exact hb d e (by omega) (by omega) h j hj

end Visible
end CodeCompletion.Lift.Cycle
