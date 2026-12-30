module

public import CodeCompletion.ClockRealization
public import SubalgebraFreeness.Machine

/-! # A nearest-neighbour simulation of Mathlib's Post-Turing machines

Tape locations are absolute integers. Track one of site i stores location i,
track two stores location -i-1. Thus the only interaction across tracks
takes place at site zero. A missing transition holds the configuration fixed.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion.Clock.Post
open Turing

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Tape contents and optional state at a single integer location. -/
abbrev Letter (Γ Λ : Type*) := Γ × Option Λ
abbrev Pair (Γ Λ : Type*) := Letter Γ Λ × Letter Γ Λ

variable (M : TM0.Machine Γ Λ)

/-- New symbol, outgoing state, signed displacement. -/
def emit (c : Letter Γ Λ) : Γ × Option Λ × ℤ :=
  match c.2 with
  | none => (c.1, none, 0)
  | some q =>
    match M q c.1 with
    | none => (c.1, some q, 0)
    | some (r, .write d) => (d, some r, 0)
    | some (r, .move .right) => (c.1, some r, 1)
    | some (r, .move .left) => (c.1, some r, -1)

def arrive (c : Letter Γ Λ) (d : ℤ) : Option Λ :=
  if (emit M c).2.2 = d then (emit M c).2.1 else none

def combine (l c r : Letter Γ Λ) : Letter Γ Λ :=
  ((emit M c).1, ((arrive M l 1).or (arrive M c 0)).or (arrive M r (-1)))

def stopped (c : Letter Γ Λ) : Prop := ∀ q, c.2 = some q → M q c.1 = none

structure Frame (Γ Λ : Type*) [Inhabited Γ] where
  cfg : TM0.Cfg Γ Λ
  pos : ℤ

namespace Frame

variable (s : Frame Γ Λ)

def read (z : ℤ) : Letter Γ Λ :=
  (s.cfg.Tape.nth (z - s.pos), if z = s.pos then some s.cfg.q else none)

def pair (i : ℕ) : Pair Γ Λ := (s.read i, s.read (-↑i-1))

def tick : Frame Γ Λ :=
  match M s.cfg.q s.cfg.Tape.head with
  | none => s
  | some (r, .write d) => ⟨⟨r, s.cfg.Tape.write d⟩, s.pos⟩
  | some (r, .move .right) => ⟨⟨r, s.cfg.Tape.move .right⟩, s.pos+1⟩
  | some (r, .move .left) => ⟨⟨r, s.cfg.Tape.move .left⟩, s.pos-1⟩

theorem tick_step : (s.tick M).cfg = (TM0.step M s.cfg).getD s.cfg := by
  unfold tick TM0.step
  split <;> simp_all

theorem speed : s.pos - 1 ≤ (s.tick M).pos ∧ (s.tick M).pos ≤ s.pos + 1 := by
  unfold tick
  split <;> (try dsimp) <;> omega

theorem symbol (z : ℤ) : (emit M (s.read z)).1 = ((s.tick M).read z).1 := by
  by_cases e : z = s.pos
  · subst z
    simp [read, sub_self, Tape.nth_zero, emit]
    unfold tick
    split <;> simp_all
    rfl
  · simp only [read, ite_eq_right e, emit]
    unfold tick
    split
    · rfl
    · simp [sub_eq_zero, e]
    · simp [show z - (s.pos + 1) + 1 = z - s.pos by omega]
    · simp [show z - (s.pos - 1) - 1 = z - s.pos by omega]

theorem arrival (z d : ℤ) :
    arrive M (s.read z) d = if z = s.pos ∧ (s.tick M).pos = z + d then
      some (s.tick M).cfg.q else none := by
  by_cases e : z = s.pos
  · subst z
    simp [arrive, read, sub_self, Tape.nth_zero, emit]
    unfold tick
    split <;> simp_all <;> split_ifs <;> first | rfl | omega
  · simp [arrive, read, e, emit]

/-- Values at the two external neighbours need only have the right incoming
states. This permits dropping both far-end neighbours of a finite segment. -/
theorem local_step (z : ℤ) (l r : Letter Γ Λ)
    (hl : arrive M l 1 = arrive M (s.read (z-1)) 1)
    (hr : arrive M r (-1) = arrive M (s.read (z+1)) (-1)) :
    combine M l (s.read z) r = (s.tick M).read z := by
  apply Prod.ext
  · exact s.symbol M z
  change ((arrive M l 1).or (arrive M (s.read z) 0)).or (arrive M r (-1)) =
    if z = (s.tick M).pos then some (s.tick M).cfg.q else none
  rw [hl, hr, s.arrival, s.arrival, s.arrival]
  have sp := s.speed M
  split_ifs <;> first | rfl | omega

theorem all_stopped (z : ℤ) (h : TM0.step M s.cfg = none) : stopped M (s.read z) := by
  intro q hq
  simp [read] at hq
  obtain ⟨e, rfl⟩ := hq
  subst z
  simpa [read, TM0.step] using h

theorem stopped_here (h : stopped M (s.read s.pos)) : TM0.step M s.cfg = none := by
  have he := h s.cfg.q (by simp [read])
  simpa [read, TM0.step] using he

end Frame


def idle : Letter Γ Λ := (default, none)

/-- The near end exchanges the tracks. No incoming head can enter at the
far end from a location that the machine has not yet reached. -/
def foldStep (a b : ℝ) (l c r : Pair Γ Λ) : Pair Γ Λ :=
  (combine M (if a = 1 then c.2 else l.1) c.1 (if b = 1 then idle else r.1),
   combine M (if b = 1 then idle else r.2) c.2 (if a = 1 then c.1 else l.2))

theorem Frame.fold_step (s : Frame Γ Λ) {i h : ℕ} (_hi : i < h)
    (lo : -(h : ℤ) ≤ s.pos) (up : s.pos < h) :
    foldStep M (if i = 0 then 1 else 0) (if i+1 = h then 1 else 0)
      (s.pair (i-1)) (s.pair i) (s.pair (i+1)) = (s.tick M).pair i := by
  apply Prod.ext
  · apply s.local_step M i
    · by_cases e : i = 0
      · simp [e, pair]
      · simp [pair, e, Nat.cast_sub (show 1 ≤ i by omega)]
    · by_cases e : i+1 = h
      · have hn : (↑i : ℤ)+1 ≠ s.pos := by omega
        simp [e, idle, arrive, read, hn, emit]
      · simp [pair, e]
  · apply s.local_step M (-↑i-1)
    · by_cases e : i+1 = h
      · have hn : -(↑i : ℤ)-1-1 ≠ s.pos := by omega
        simp [e, idle, arrive, read, hn, emit]
      · have eq : -(↑(i+1 : ℕ) : ℤ)-1 = -↑i-1-1 := by omega
        simp only [e, ite_false, zero_ne_one, pair, eq]
    · by_cases e : i = 0
      · simp [e, pair]
      · have eq : -(↑(i-1 : ℕ) : ℤ)-1 = -↑i-1+1 := by omega
        simp only [e, ite_false, zero_ne_one, pair, eq]

variable (w : List Γ)

def trace : ℕ → Frame Γ Λ
  | 0 => ⟨TM0.init w, 0⟩
  | t+1 => (trace t).tick M

theorem trace_bound (t : ℕ) :
    -(t : ℤ) ≤ (trace M w t).pos ∧ (trace M w t).pos ≤ t := by
  induction t with
  | zero => simp [trace]
  | succ t ih =>
    rw [trace]
    have sp := (trace M w t).speed M
    omega

theorem trace_reaches (t : ℕ) : TM0.Reaches M (TM0.init w) (trace M w t).cfg := by
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih =>
    rw [trace, Frame.tick_step]
    cases e : TM0.step M (trace M w t).cfg with
    | none => exact ih
    | some c => exact Relation.ReflTransGen.tail ih (by exact e)

theorem halt_iff : SubalgebraFreeness.Machine.Halts M w ↔
    ∃ t, TM0.step M (trace M w t).cfg = none := by
  constructor
  · rintro ⟨c, hc, halt⟩
    suffices ∃ t, (trace M w t).cfg = c by
      obtain ⟨t, rfl⟩ := this
      exact ⟨t, halt⟩
    clear halt
    induction hc with
    | refl => exact ⟨0, rfl⟩
    | tail _ hs ih =>
      obtain ⟨t, rfl⟩ := ih
      refine ⟨t+1, ?_⟩
      rw [trace, Frame.tick_step]
      change TM0.step M (trace M w t).cfg = some _ at hs
      rw [hs]
      rfl
  · rintro ⟨t, ht⟩
    exact ⟨_, trace_reaches M w t, ht⟩

end CodeCompletion.Clock.Post
