module

public import CodeCompletion.ClockEffectiveSolver

/-! # Exact-one equations with observed endpoints and ordinary bits

A pair name consists of an edge (or none for the constant link) and a
continuation bit. The direction is false for horizontal links. Variant
false reads a source and true reads a target. Every observation has its
own complement. In particular no sum contains two observed endpoints.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective.Links
open Finset

abbrev PairName := Option (ℕ × ℕ) × Bool
abbrev Obs := Bool ⊕ (Bool × PairName × Bool)
abbrev Ordinary := Option ((ℕ ⊕ ℕ) ⊕ Obs)
abbrev Term := Obs ⊕ Ordinary

instance termDecidableEq : DecidableEq Term := Classical.decEq _

def unitBit : Ordinary := none
def wire (i : ℕ) : Ordinary := some (.inl (.inl i))
def selector (i : ℕ) : Ordinary := some (.inl (.inr i))
def complement (o : Obs) : Ordinary := some (.inr o)
def endpoint (d : Bool) (p : PairName) (s : Bool) : Obs := .inr (d,p,s)

def selTerms (l : List ℕ) : List Term := l.map fun i => .inr (selector i)
def argument (q : ℕ × List ℕ) : List Term := .inr (wire q.1) :: selTerms q.2
def cover (o : Obs) : List Term := [.inl o,.inr (complement o)]
def bindTo (o : Obs) (b : Ordinary) : List (List Term) :=
  [cover o, [.inr b,.inr (complement o)]]

/-- The extra observation at the end of the continuation is allowed
to be any bit. Its cover equation enforces this even for natural values. -/
def block (d : Bool) (a : Option (ℕ × ℕ)) (b c : Ordinary) : List (List Term) :=
  bindTo (endpoint d (a,false) false) b ++
  bindTo (endpoint d (a,false) true) c ++
  bindTo (endpoint d (a,true) false) c ++
  [cover (endpoint d (a,true) true)]

def edgeBlock (d : Bool) (p : ℕ × ℕ) :=
  block d (some p) (wire p.1) (wire p.2)

def links (d : Bool) (ps : List (ℕ × ℕ)) :=
  block d none unitBit unitBit ++ ps.flatMap (edgeBlock d)

def equations (e : Instructions) : List (List Term) :=
  [[.inr unitBit], selTerms e.1.1] ++ e.1.2.map argument ++
    bindTo (.inl false) (wire (marker .u)) ++ bindTo (.inl true) (wire (marker .v)) ++
    links false e.2.1 ++ links true e.2.2

def Exact (e : Instructions) (y : Term → ℕ) : Prop :=
  ∀ l ∈ equations e, ∑ t ∈ l.toFinset, y t = 1

/-- Only covers use an observation. All other terms are ordinary. -/
def Shape (l : List Term) : Prop :=
  (∀ t ∈ l, ∃ b, t = .inr b) ∨ ∃ o, l = cover o

theorem shape (e : Instructions) (l : List Term) (h : l ∈ equations e) : Shape l := by
  have hc (o : Obs) : Shape (cover o) := .inr ⟨o,rfl⟩
  have hb (o : Obs) (b : Ordinary) : ∀ a ∈ bindTo o b, Shape a := by
    simp only [bindTo,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true, and_true]
    exact ⟨hc _, .inl (by simp)⟩
  have hf (d : Bool) (p : Option (ℕ × ℕ)) (b c : Ordinary) :
      ∀ a ∈ block d p b c, Shape a := by
    simp only [block,List.forall_mem_append]
    exact ⟨⟨⟨hb _ _,hb _ _⟩,hb _ _⟩,by simp only [List.mem_singleton]; rintro _ rfl; exact hc _⟩
  have hr (d : Bool) (ps : List (ℕ × ℕ)) : ∀ a ∈ links d ps, Shape a := by
    rw [links,List.forall_mem_append]
    refine ⟨hf _ _ _ _,?_⟩
    intro a ha
    obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp ha
    exact hf _ _ _ _ a hp
  have ha (q : ℕ × List ℕ) : Shape (argument q) := .inl (by simp [argument,selTerms])
  have hs : ∀ a ∈ equations e, Shape a := by
    simp only [equations,List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨by
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨.inl (by simp),.inl (by simp [selTerms])⟩,by rintro a hmem; obtain ⟨q,_,rfl⟩ := List.mem_map.mp hmem; exact ha q⟩,
      hb _ _⟩,hb _ _⟩,hr _ _⟩,hr _ _⟩
  exact hs l h

variable (y : Term → ℕ)

def Holds (L : List (List Term)) := ∀ l ∈ L, ∑ t ∈ l.toFinset, y t = 1

theorem append (L K : List (List Term)) : Holds y (L ++ K) ↔ Holds y L ∧ Holds y K := by
  simp only [Holds,List.forall_mem_append]

theorem covered (o : Obs) :
    (∑ t ∈ (cover o).toFinset, y t) = 1 ↔ y (.inl o) + y (.inr (complement o)) = 1 := by
  simp [cover]

theorem bound_to (o : Obs) (b : Ordinary) (h : b ≠ complement o) :
    Holds y (bindTo o b) ↔ y (.inl o) + y (.inr (complement o)) = 1 ∧
      y (.inl o) = y (.inr b) := by
  simp [Holds, bindTo, covered, h]
  omega

theorem selected (l : List ℕ) :
    ∑ t ∈ (selTerms l).toFinset, y t = ∑ i ∈ l.toFinset, y (.inr (selector i)) := by
  have he : (selTerms l).toFinset = l.toFinset.image (fun i => (Sum.inr (selector i) : Term)) := by
    ext t
    simp [selTerms]
  rw [he, sum_image]
  intro i _ j _ h
  simpa [selector] using h

theorem argument_sum (q : ℕ × List ℕ) :
    ∑ t ∈ (argument q).toFinset, y t =
      y (.inr (wire q.1)) + ∑ i ∈ q.2.toFinset, y (.inr (selector i)) := by
  rw [argument, List.toFinset_cons, sum_insert, selected]
  simp [selTerms,selector,wire]

def Tied (d : Bool) (a : Option (ℕ × ℕ)) (b c : Ordinary) : Prop :=
  y (.inl (endpoint d (a,false) false)) = y (.inr b) ∧
  y (.inl (endpoint d (a,false) true)) = y (.inr c) ∧
  y (.inl (endpoint d (a,true) false)) = y (.inr c) ∧
  y (.inl (endpoint d (a,true) true)) ≤ 1

def Clean (a : Ordinary) : Prop := ∀ o, a ≠ complement o

theorem clean_wire (i : ℕ) : Clean (wire i) := by simp [Clean,wire,complement]
theorem clean_unit : Clean unitBit := by simp [Clean,unitBit,complement]

theorem tied_of_block (d : Bool) (a : Option (ℕ × ℕ)) {b c : Ordinary}
    (hb : Clean b) (hc : Clean c) (h : Holds y (block d a b c)) :
    Tied y d a b c ∧ y (.inr b) ≤ 1 ∧ y (.inr c) ≤ 1 := by
  rw [block, append, append, append, bound_to _ _ _ (hb _),
    bound_to _ _ _ (hc _), bound_to _ _ _ (hc _)] at h
  obtain ⟨⟨⟨⟨a₁,e₁⟩,⟨a₂,e₂⟩⟩,⟨_,e₃⟩⟩,t⟩ := h
  have ht := (covered y (endpoint d (a,true) true)).mp (t _ (List.mem_singleton_self _))
  exact ⟨⟨e₁,e₂,e₃,by omega⟩,by omega,by omega⟩

theorem links_split (d : Bool) (ps : List (ℕ × ℕ)) :
    Holds y (links d ps) ↔ Holds y (block d none unitBit unitBit) ∧
      ∀ p ∈ ps, Holds y (edgeBlock d p) := by
  rw [links,append]
  simp [Holds,List.mem_flatMap]
  aesop

def get (i : ℕ) : Bool := decide (y (.inr (wire i)) = 1)

theorem get_eq (i : ℕ) (h : y (.inr (wire i)) ≤ 1) :
    (get y i).toNat = y (.inr (wire i)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e|e <;> simp [get,e]

structure Core (e : Instructions) : Prop where
  one : y (.inr unitBit) = 1
  checks : Checks e.1 (get y)
  mu : y (.inl (.inl false)) = (get y (marker .u)).toNat
  mv : y (.inl (.inl true)) = (get y (marker .v)).toNat
  hor : Holds y (links false e.2.1)
  ver : Holds y (links true e.2.2)

theorem core {e : Instructions} (h : Exact e y) : Core y e := by
  change Holds y (equations e) at h
  rw [equations,append,append,append,append,append, bound_to _ _ _ (clean_wire _ _),
    bound_to _ _ _ (clean_wire _ _)] at h
  obtain ⟨⟨⟨⟨⟨base,args⟩,⟨a,ma⟩⟩,⟨b,mb⟩⟩,hor⟩,ver⟩ := h
  refine ⟨by simpa using base [.inr unitBit] (by simp), ?_, ?_, ?_, hor, ver⟩
  · refine ⟨fun i => y (.inr (selector i)), ?_, ?_⟩
    · rw [← selected]
      exact base (selTerms e.1.1) (by simp)
    · intro q hq
      have hh := args (argument q) (List.mem_map_of_mem hq)
      rw [argument_sum] at hh
      rw [get_eq _ _ (by omega)]
      exact hh
  · rw [get_eq _ _ (by omega)]
    exact ma
  · rw [get_eq _ _ (by omega)]
    exact mb

end CodeCompletion.Clock.Post.Effective.Links
