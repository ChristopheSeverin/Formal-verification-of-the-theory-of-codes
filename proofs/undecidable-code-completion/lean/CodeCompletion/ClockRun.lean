module

public import CodeCompletion.Clock

/-! # From an array of local constraints to a genuine run

The local rule may forbid invalid neighborhoods or an attempted move beyond
the segment. Each cell has a tuple of bits, with missing neighbors replaced by
the current cell. We prove that every satisfying array yields exactly the run
obtained by iterating the deterministic rule. No assumption of cellwise action
of the orthogonal maps is needed.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion.Clock

open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Equality in the bound on a sum of bits restricted by an indicator. -/
theorem dot_uniform {w f : I → ℝ} (hw : Binary w) (hf : Binary f)
    {b : ℝ} (hb : Bit b) :
    (∀ i, w i = 1 → f i = b) ↔ dot w f = b * ∑ i, w i := by
  constructor
  · intro h
    rw [dot, mul_sum]
    refine sum_congr rfl ?_
    intro i _
    rcases hw i with e|e
    · simp [e]
    · simp [h i e, e]
  · intro h i hi
    rcases hb with e|e
    · rw [e, zero_mul] at h
      have hh := (sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j).nonneg (hf j).nonneg)).mp h i (mem_univ i)
      simpa only [e, hi, one_mul] using hh
    · rw [e, one_mul] at h
      have hz : ∑ j, (w j - w j * f j) = 0 := by
        rw [sum_sub_distrib]
        exact sub_eq_zero.mpr h.symm
      have hn (j : I) : 0 ≤ w j - w j * f j := by
        rcases hf j with e'|e'
        · simpa only [e', mul_zero, sub_zero] using (hw j).nonneg
        · simp [e']
      have hh := (sum_eq_zero_iff_of_nonneg
        (fun j _ => hn j)).mp hz i (mem_univ i)
      rw [hi, one_mul] at hh
      exact (sub_eq_zero.mp hh).symm.trans e.symm

/-- Uniformity on an indicator is preserved and reflected by a simultaneous
orthogonal shift when the four vectors involved are binary. -/
theorem Shift.uniform (T : Shift I) {w f w' f' : I → ℝ}
    (hw : Binary w) (hf : Binary f) (hw' : Binary w') (hf' : Binary f')
    (ew : T.act w = w') (ef : T.act f = f') (b : ℝ) :
    (∀ i, w i = 1 → f i = b) ↔ ∀ i, w' i = 1 → f' i = b := by
  have aux (hb : Bit b) : (∀ i, w i = 1 → f i = b) ↔ ∀ i, w' i = 1 → f' i = b := by
    rw [dot_uniform hw hf hb, dot_uniform hw' hf' hb, ← ew, ← ef, T.ortho, T.mass]
  by_cases hb : Bit b
  · exact aux hb
  have hmass : ∑ i, w' i = ∑ i, w i := ew ▸ T.mass w
  constructor
  · intro h i hi
    obtain ⟨j, hj⟩ := hw.hit (hmass ▸ hw'.mass_pos ⟨i, hi⟩)
    exact (hb (h j hj ▸ hf j)).elim
  · intro h i hi
    obtain ⟨j, hj⟩ := hw'.hit (hmass.symm ▸ hw.mass_pos ⟨i, hi⟩)
    exact (hb (h j hj ▸ hf' j)).elim

namespace Data.Cycle

variable {C : Data I J} {h : ℕ}

theorem distinct_pos (p : C.Cycle h) {m n : ℕ}
    (hm : 0 < m) (hm' : m ≤ h) (hn : 0 < n) (hn' : n ≤ h) (e : C.X m = C.X n) :
    m = n := by
  cases m with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Data.X_succ, Data.X_succ] at e
      exact congrArg Nat.succ (p.distinct m n hm' hn' (C.T.injective e))

theorem common_X (p : C.Cycle h) {m n : ℕ}
    (hm : 0 < m) (hm' : m ≤ h) (hn : 0 < n) (hn' : n ≤ h)
    {x : I} (a : C.X m x = 1) (b : C.X n x = 1) : m = n :=
  p.distinct_pos hm hm' hn hn' (C.X_eq_of_Y_eq
    (((C.block m).row x a).symm.trans ((C.block n).row x b)))

theorem common_Y (p : C.Cycle h) {m n : ℕ}
    (hm : 0 < m) (hm' : m ≤ h) (hn : 0 < n) (hn' : n ≤ h)
    {y : J} (a : C.Y m y = 1) (b : C.Y n y = 1) : m = n :=
  p.distinct_pos hm hm' hn hn'
    (((C.block m).col y a).symm.trans ((C.block n).col y b))

theorem first_x (p : C.Cycle h) {i : ℕ} (hi : i < h) {x : I}
    (hx : C.X (h-i) x = 1) : C.u x = if i = 0 then 1 else 0 := by
  split
  next e => simpa [e, p.X_ret] using hx
  next e =>
    apply (C.bu x).resolve_right
    intro he
    have := p.common_X (by omega) (by omega) p.pos le_rfl hx
      (show C.X h x = 1 by rw [p.X_ret]; exact he)
    omega

theorem last_x (p : C.Cycle h) {i : ℕ} (hi : i < h) {x : I}
    (hx : C.X (h-i) x = 1) : C.T.act C.u x = if i+1 = h then 1 else 0 := by
  change C.X 1 x = _
  split
  next e => rwa [show h - i = 1 by omega] at hx
  next e =>
    apply ((C.block 1).bx x).resolve_right
    intro he
    have := p.common_X (by omega) (by omega) (by omega) (by omega) hx he
    omega

theorem last_y (p : C.Cycle h) {t : ℕ} (ht : t < h) {y : J}
    (hy : C.Y (h-t) y = 1) : C.S.act C.v y = if t+1 = h then 1 else 0 := by
  change C.Y 1 y = _
  split
  next e => rwa [show h - t = 1 by omega] at hy
  next e =>
    apply ((C.block 1).byn y).resolve_right
    intro he
    have := p.common_Y (by omega) (by omega) (by omega) (by omega) hy he
    omega

end Data.Cycle

variable {K : Type*}

/-- K indexes the bits of a cell's contents. End flags are supplied separately.
Left and right arguments are ignored at the corresponding endpoints. -/
structure Rule (K : Type*) where
  start : ℝ → K → ℝ
  update : ℝ → ℝ → (K → ℝ) → (K → ℝ) → (K → ℝ) → K → ℝ
  allowed : ℝ → ℝ → (K → ℝ) → (K → ℝ) → (K → ℝ) → Prop
  final : (K → ℝ) → Prop

def boundary (flag : ℝ) (current neighbor : K → ℝ) : K → ℝ :=
  if flag = 1 then current else neighbor

namespace Rule

variable (R : Rule K)

/-- One actual time step for a segment of length h. Only i < h is relevant. -/
def next (h : ℕ) (f : ℕ → K → ℝ) (i : ℕ) : K → ℝ :=
  let a : ℝ := if i = 0 then 1 else 0
  let b : ℝ := if i+1 = h then 1 else 0
  R.update a b (boundary a (f i) (f (i-1))) (f i) (boundary b (f i) (f (i+1)))

def allowedAt (h : ℕ) (f : ℕ → K → ℝ) (i : ℕ) : Prop :=
  let a : ℝ := if i = 0 then 1 else 0
  let b : ℝ := if i+1 = h then 1 else 0
  R.allowed a b (boundary a (f i) (f (i-1))) (f i) (boundary b (f i) (f (i+1)))

def run (h : ℕ) : ℕ → ℕ → K → ℝ
  | 0 => fun i => R.start (if i = 0 then 1 else 0)
  | n+1 => R.next h (run h n)

/-- A genuine run, with all internal steps allowed, and a final configuration. -/
def Accepts (h : ℕ) : Prop := 0 < h ∧
  (∀ t, t < h → ∀ i, i < h → Binary (R.run h t i)) ∧
  (∀ t, t+1 < h → ∀ i, i < h → R.allowedAt h (R.run h t) i) ∧
  (∀ i, i < h → R.final (R.run h (h-1) i))

end Rule


/-- A tableau satisfying local constraints only. P is the predecessor array;
N the successor array; F is the next-time array. -/
structure Tableau (C : Data I J) (R : Rule K) where
  H : I → J → K → ℝ
  P : I → J → K → ℝ
  N : I → J → K → ℝ
  F : I → J → K → ℝ
  bH : ∀ x y k, Bit (H x y k)
  bP : ∀ x y k, Bit (P x y k)
  bN : ∀ x y k, Bit (N x y k)
  bF : ∀ x y k, Bit (F x y k)
  prev : ∀ y k, C.T.act (fun i => P i y k) = fun i => H i y k
  succ : ∀ y k, C.T.act (fun i => H i y k) = fun i => N i y k
  future : ∀ x k, C.S.act (fun j => H x j k) = fun j => F x j k
  initial : ∀ x y, C.v y = 1 → H x y = R.start (C.u x)
  step : ∀ x y, C.S.act C.v y = 0 →
    let a := C.u x
    let b := C.T.act C.u x
    let l := boundary a (H x y) (P x y)
    let r := boundary b (H x y) (N x y)
    R.allowed a b l (H x y) r ∧ F x y = R.update a b l (H x y) r
  terminal : ∀ x y, C.S.act C.v y = 1 → R.final (H x y)

namespace Tableau

variable {C : Data I J} {R : Rule K} {h : ℕ} (W : Tableau C R)

/-- Values at the displayed time are already pinned down on each cell class. -/
def Exact (h t : ℕ) : Prop :=
  ∀ (i : ℕ), i < h → ∀ x y, C.X (h-i) x = 1 → C.Y (h-t) y = 1 →
    W.H x y = R.run h t i

theorem update (p : C.Cycle h) {t : ℕ} (ht : t+1 < h) (e : W.Exact h t)
    {i : ℕ} (hi : i < h) {x : I} {y : J} (hx : C.X (h-i) x = 1)
    (hy : C.Y (h-t) y = 1) :
    R.allowedAt h (R.run h t) i ∧ W.F x y = R.run h (t+1) i := by
  have hc := e i hi x y hx hy
  have left : boundary (C.u x) (W.H x y) (W.P x y) =
      boundary (C.u x) (W.H x y) (R.run h t (i-1)) := by
    by_cases hz : i = 0
    · simp [boundary, p.first_x hi hx, hz]
    have hp : W.P x y = R.run h t (i-1) := by
      funext k
      have hh := C.T.uniform (C.block (h-i)).bx (fun j => W.bP j y k)
        (C.block (h-i+1)).bx (fun j => W.bH j y k)
        (C.X_succ (h-i)).symm (W.prev y k) (R.run h t (i-1) k)
      apply hh.mpr _ x hx
      intro j hj
      rw [show h-i+1 = h-(i-1) by omega] at hj
      exact congrFun (e (i-1) (by omega) j y hj hy) k
    rw [hp]
  have right : boundary (C.T.act C.u x) (W.H x y) (W.N x y) =
      boundary (C.T.act C.u x) (W.H x y) (R.run h t (i+1)) := by
    by_cases hz : i+1 = h
    · simp [boundary, p.last_x hi hx, hz]
    have hn : W.N x y = R.run h t (i+1) := by
      funext k
      have hh := C.T.uniform (C.block (h-(i+1))).bx (fun j => W.bH j y k)
        (C.block (h-i)).bx (fun j => W.bN j y k)
        (show C.T.act (C.X (h-(i+1))) = C.X (h-i) by
          rw [← C.X_succ, show h-(i+1)+1 = h-i by omega]) (W.succ y k)
        (R.run h t (i+1) k)
      apply hh.mp _ x hx
      intro j hj
      exact congrFun (e (i+1) (by omega) j y hj hy) k
    rw [hn]
  have ha := W.step x y (by rw [p.last_y (by omega) hy, ite_eq_right (by omega)])
  dsimp only at ha
  rw [left, right, hc, p.first_x hi hx, p.last_x hi hx] at ha
  exact ha

/-- Agreement with the actual iterated rule at each step. -/
theorem exact_run (p : C.Cycle h) (t : ℕ) (ht : t < h) : W.Exact h t := by
  induction t with
  | zero =>
    intro i hi x y hx hy
    rw [Nat.sub_zero, p.Y_ret] at hy
    rw [W.initial x y hy, p.first_x hi hx]
    rfl
  | succ t ih =>
    intro i hi x y hx hy
    funext k
    have hh := C.S.uniform (C.block (h-(t+1))).byn (fun j => W.bH x j k)
      (C.block (h-t)).byn (fun j => W.bF x j k)
      (show C.S.act (C.Y (h-(t+1))) = C.Y (h-t) by
        rw [← C.Y_succ, show h-(t+1)+1 = h-t by omega]) (W.future x k)
      (R.run h (t+1) i k)
    apply hh.mpr _ y hy
    intro j hj
    exact congrFun (W.update p ht (ih (by omega)) hi hx hj).2 k

include W in
theorem accepts_of_cycle (p : C.Cycle h) : R.Accepts h := by
  refine ⟨p.pos, ?_, ?_, ?_⟩
  · intro t ht i hi
    obtain ⟨x, hx⟩ := (C.block (h-i)).hx
    obtain ⟨y, hy⟩ := (C.block (h-t)).hy
    rw [← W.exact_run p t ht i hi x y hx hy]
    exact W.bH x y
  · intro t ht i hi
    obtain ⟨x, hx⟩ := (C.block (h-i)).hx
    obtain ⟨y, hy⟩ := (C.block (h-t)).hy
    exact (W.update p ht (W.exact_run p t (by omega)) hi hx hy).1
  · intro i hi
    obtain ⟨x, hx⟩ := (C.block (h-i)).hx
    obtain ⟨y, hy⟩ := (C.block (h-(h-1))).hy
    rw [← W.exact_run p (h-1) (by omega) i hi x y hx hy]
    exact W.terminal x y (by rw [p.last_y (by omega) hy, ite_eq_left (by omega)])

include W in
/-- A satisfying tableau with arbitrary real orthogonal transfers yields a
positive length at which the deterministic computation accepts. -/
theorem forces_acceptance : ∃ h, C.Cycle h ∧ R.Accepts h := by
  obtain ⟨h, p⟩ := C.synchronization
  exact ⟨h, p, W.accepts_of_cycle p⟩

end Tableau
end CodeCompletion.Clock
