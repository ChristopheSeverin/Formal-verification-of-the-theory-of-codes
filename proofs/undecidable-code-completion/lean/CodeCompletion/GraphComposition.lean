module

public import CodeCompletion.GraphPaths
public import CodeCompletion.GraphPhasesProbes
public import CodeCompletion.GraphViewPanels

/-! # Computing the complete binary instance -/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Clock.Post.Effective Grid.Replicate Grid.Replicate.Blocks Encoding

def localPaths (d : Bool) (v : View) : Paths :=
  half d v (probes (zone d) v) (probes .outer (outerView v))

def full (e : Instructions) : Paths :=
  both (localPaths true (view false e)) (localPaths false (view true e))
    (middle (view false e) (view true e) (pins e))

def plan (e : Instructions) : Plan := pack (full e)

theorem local_prim (d : Bool) : Primrec (localPaths d) :=
  half_prim d .id (probes_prim (zone d)) ((probes_prim .outer).comp outerView_prim)

theorem full_prim : Primrec full :=
  both_prim ((local_prim true).comp (view_prim false))
    ((local_prim false).comp (view_prim true))
    (middle_prim (view_prim false) (view_prim true) pins_prim)

theorem plan_prim : Primrec fun e => (plan e).description :=
  (description_prim.comp full_prim).of_eq fun _ => (describe _).symm

theorem words_prim : Primrec fun e => (plan e).words := by
  have hb : Primrec (fun p : ℕ × Instance ℕ => binary p.1 p.2) := binary_prim
  exact (hb.comp plan_prim).of_eq fun e => binary_eq (plan e).paths

theorem compiled_prim : Primrec fun m => (plan (instructions m)).words :=
  words_prim.comp instructions_prim

end CodeCompletion.GraphCode
