module

public import CodeCompletion.PanelsScheme
public import CodeCompletion.ClockLinksRead

/-! # The rectangle system for a finite set of instructions

The ambient names are countable. Restriction to used names recovers
finite alphabets. Each axis uses one common signal for its own arrows,
one signal per arrow on the other axis, and two marker signals.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective.Links

open Grid Grid.Panels Finset Reading
open scoped Classical

abbrev Name := (Bool ⊕ Option PairName) ⊕ Ordinary

def name (d : Bool) : Term → Name
  | .inr b => .inr b
  | .inl (.inl b) => .inl (.inl b)
  | .inl (.inr (a,p,_)) => .inl (.inr (if d = a then none else some p))

def mode (d : Bool) : Term → Bool
  | .inl (.inr (a,_,s)) => if d = a then s else false
  | _ => false

def rigid (d : Bool) : Name → Prop
  | .inl (.inl b) => d ≠ b
  | _ => False

variable (e : Instructions)

abbrev Equation := {l // l ∈ equations e}

def terms (i : Equation e) := i.val.toFinset

theorem distinct (i : Equation e) (d : Bool) :
    Set.InjOn (name d) ↑(terms e i) := by
  intro t ht u hu eq
  have ht' : t ∈ i.val := List.mem_toFinset.mp ht
  have hu' : u ∈ i.val := List.mem_toFinset.mp hu
  rcases shape e i.val i.property with h|⟨o,ho⟩
  · obtain ⟨b,rfl⟩ := h t ht'
    obtain ⟨c,rfl⟩ := h u hu'
    simpa [name] using eq
  · rw [ho] at ht' hu'
    simp only [cover,List.mem_cons,List.not_mem_nil,or_false] at ht' hu'
    rcases ht' with rfl|rfl <;> rcases hu' with rfl|rfl <;>
      cases o <;> simp [name] at eq ⊢

def exposure (d : Bool) : Exposure (terms e) Name where
  name := name d
  mode := mode d
  rigid := rigid d
  consistent i _ _ ha hb hn := congrArg _ (distinct e i d ha hb hn)

def scheme : Scheme (terms e) Name Name where
  left := exposure e false
  right := exposure e true
  unique i := fun _ ha _ hb eq => distinct e i false ha hb (congrArg Prod.fst eq)

def required (a b : Name) : Prop :=
  ∃ d : Bool, a = .inl (.inl d) ∧ b = .inl (.inl d)

def tag (a : Name) : Signal (Principal (Equation e) Name) (scheme e).Test :=
  .inl (.inl a)

abbrev Tables := Grid.Data (scheme e).leftAxis (scheme e).rightAxis
abbrev Good (D : Tables e) := D.Solves ((scheme e).prescribed required)

def sample (D : Tables e) (k l : ℤ) (t : Term) : ℕ :=
  D.weight (tag e (name false t)) (tag e (name true t)) (mode false t) (mode true t) k l

variable {e}

theorem exact_sample {D : Tables e} (sol : Good e D) (k l : ℤ) :
    Exact e (sample e D k l) := by
  intro a ha
  exact (scheme e).equations sol ⟨a,ha⟩ k l

theorem marker_mem (e : Instructions) (b : Bool) :
    cover (.inl b) ∈ equations e := by
  cases b <;> simp [equations,bindTo]

def markRow (e : Instructions) (b : Bool) : Equation e :=
  ⟨cover (.inl b),marker_mem e b⟩

def mark (e : Instructions) (b : Bool) := tag e (.inl (.inl b))

theorem mark_values {D : Tables e} (sol : Good e D) (b : Bool) :
    D.F (mark e b) (mark e b) 0 0 ∧
    (∃ c, c < D.U.n (mark e b) ∧ D.U.mask (mark e b) false c) ∧
    (∃ d, d < D.V.n (mark e b) ∧ D.V.mask (mark e b) false d) := by
  have hm : Sum.inl (Sum.inl b) ∈ terms e (markRow e b) := by
    simp [terms,markRow,cover]
  obtain ⟨ha,hb,ea,eb⟩ := (scheme e).layout.occurs _ _ hm
  have la := D.U.used (.inl (markRow e b)) (mark e b) (Finset.mem_map.mpr ⟨_,ha,rfl⟩)
  have lb := D.V.used (.inl (markRow e b)) (mark e b) (Finset.mem_map.mpr ⟨_,hb,rfl⟩)
  change (scheme e).leftAxis.variant (.inl (markRow e b)) (mark e b) = false at ea
  change (scheme e).rightAxis.variant (.inl (markRow e b)) (mark e b) = false at eb
  rw [ea] at la
  rw [eb] at lb
  exact ⟨sol.1 _ _ (show required (.inl (.inl b)) (.inl (.inl b)) from ⟨b,rfl,rfl⟩),la,lb⟩

end CodeCompletion.Clock.Post.Effective.Links
