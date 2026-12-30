module

public import CodeCompletion.ClockLayoutPanels
public import CodeCompletion.Enumerate
public import CodeCompletion.PanelsSound

/-! # Effective normalized incidences and their interpretation -/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective.Links.Layout

open Grid Grid.Replicate Grid.Replicate.Enum

abbrev Expanded := Enum.Rows (Row × List Sig) (Sig × Bool)

def expanded (d : Bool) (e : Instructions) : Expanded :=
  duplicate (assemble (indices e) (entries d e))

theorem expanded_prim (d : Bool) : Primrec (expanded d) :=
  dup_prim.comp (assemble_prim.comp indices_prim (entries_prim d))

theorem compiled_expanded (d : Bool) : Primrec (fun m => expanded d (instructions m)) :=
  (expanded_prim d).comp instructions_prim

theorem packed (d : Bool) (e : Instructions) :
    Enum.Presents (side d e) rowId sigId (assemble (indices e) (entries d e)) :=
  assemble_correct row_inj sig_inj (mem_indices e) (mem_entries d e)

def rowCode (d : Bool) (e : Instructions) := (packed d e).index
def label (d : Bool) (e : Instructions) :=
  Enum.Presents.copyName (A := side d e) sigId

theorem represents (d : Bool) (e : Instructions) :
    Enum.Presents (normalized (side d e)) (rowCode d e) (label d e) (expanded d e) :=
  (packed d e).correct

theorem represents_left (e : Instructions) :
    Enum.Presents (A e) (rowCode false e) (label false e) (expanded false e) :=
  represents false e

theorem represents_right (e : Instructions) :
    Enum.Presents (B e) (rowCode true e) (label true e) (expanded true e) :=
  represents true e

theorem rigid_iff (d : Bool) (e : Instructions) (a : Live (side d e) × Bool) :
    (normalized (side d e)).rigid a ↔ (label d e a).1 ∈ rigids d e := by
  rw [mem_rigids]
  constructor
  · exact fun h => ⟨a.1.val,h,rfl⟩
  · rintro ⟨b,hb,he⟩
    have eq : b = a.1.val := sig_inj he
    subst b
    exact hb

theorem pinned_iff (e : Instructions) (a : AxisH e) (b : AxisG e) :
    origin e a b ↔ ((label false e a).1,(label true e b).1) ∈ origins e := by
  rw [mem_origins]
  constructor
  · exact fun h => ⟨a.1.val,b.1.val,h,rfl⟩
  · rintro ⟨x,y,h,eq⟩
    obtain ⟨hx,hy⟩ := Prod.mk.inj eq
    have e₁ : x = a.1.val := sig_inj hx
    have e₂ : y = b.1.val := sig_inj hy
    subst x y
    exact h

end CodeCompletion.Clock.Post.Effective.Links.Layout
