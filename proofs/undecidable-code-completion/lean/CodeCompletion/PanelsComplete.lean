module

public import CodeCompletion.PanelsSound
public import CodeCompletion.ClockLinksPrivate
public import CodeCompletion.PanelsAuxiliary

/-! # The finite rectangle reduction in both directions

The instance is specified by the finite lists of equations and arrow
endpoints. Every signal in the normalized system is used. The order and
mask of a given signal are shared between all its incidences.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective.Links

open Grid

variable {e : Instructions} {n : ℕ} [NeZero n]

theorem physical (W : Filling e n) (hn : 2 ≤ n) :
    ∃ P : Grid.Physical (A e) (B e) n, P.Exact (origin e) := by
  obtain ⟨P,hP,hz,hl,hr⟩ := private_filling W hn
  apply (Replicate.normalized_exact (scheme e).leftAxis (scheme e).rightAxis
    ((scheme e).prescribed required) n).mpr
  exact ⟨(scheme e).extend P, (scheme e).full P hP hz hl hr⟩

def Possible (e : Instructions) : Prop :=
  ∃ D : Grid.Data (A e) (B e), D.Solves (origin e)

def Special (e : Instructions) : Prop :=
  ∃ (n : ℕ) (_ : NeZero n), 2 ≤ n ∧
    ∃ P : Grid.Physical (A e) (B e) n, P.Exact (origin e)

theorem special_of_halts {m : ℕ} (h : CodeCompletion.Halts m) :
    Special (instructions m) := by
  obtain ⟨n,hn,le,⟨W⟩⟩ := filling_of_halts h
  exact ⟨n,hn,le,physical W le⟩

theorem possible_of_special (h : Special e) : Possible e := by
  obtain ⟨n,hn,_,P,hP⟩ := h
  exact ⟨P.data,P.solves hP⟩

theorem possible_iff (m : ℕ) : Possible (instructions m) ↔ CodeCompletion.Halts m := by
  constructor
  · rintro ⟨D,s⟩
    exact halts_of_rectangles D s
  · exact fun h => possible_of_special (special_of_halts h)

theorem special_iff (m : ℕ) : Special (instructions m) ↔ CodeCompletion.Halts m :=
  ⟨fun h => (possible_iff m).mp (possible_of_special h),special_of_halts⟩

theorem negative_not_re : ¬ REPred (fun e => ¬ Possible e) := by
  intro h
  have hh : REPred (fun m => ¬ Possible (instructions m)) :=
    Partrec.comp h instructions_prim.to_comp
  exact CodeCompletion.no_negative_search (hh.of_eq fun m => not_congr (possible_iff m))

theorem rectangles_undecidable : ¬ ComputablePred Possible :=
  fun h => negative_not_re h.not.to_re

theorem special_undecidable : ¬ ComputablePred Special := by
  intro h
  have hh : REPred (fun m => ¬ Special (instructions m)) :=
    Partrec.comp h.not.to_re instructions_prim.to_comp
  exact CodeCompletion.no_negative_search (hh.of_eq fun m => not_congr (special_iff m))

end CodeCompletion.Clock.Post.Effective.Links
