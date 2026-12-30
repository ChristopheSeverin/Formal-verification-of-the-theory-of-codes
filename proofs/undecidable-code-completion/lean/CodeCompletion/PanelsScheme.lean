module

public import CodeCompletion.Panels

/-! # Constructing the principal and auxiliary incidences from a list of sums

A term specifies a signal and a variant on each axis. The axes may share
signals between sums. Within a sum the variant of each exposed signal
must be unambiguous and each pair must occur at most once.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Grid.Panels

open Finset
open scoped Classical

variable {I H G T : Type}

/-- The two Boolean indices of a private signal specify its color and
which of the two slots of that color it occupies. -/
abbrev Principal (I H : Type) := H ⊕ (I × Bool × Bool)

structure Exposure (terms : I → Finset T) (H : Type) where
  name : T → H
  mode : T → Bool
  rigid : H → Prop
  consistent : ∀ i u v, u ∈ terms i → v ∈ terms i → name u = name v → mode u = mode v

variable {terms : I → Finset T}
namespace Exposure
variable (E : Exposure terms H)

def principal : Axis I (Principal I H) where
  row i := ((terms i).image fun t => Sum.inl (E.name t)) ∪
    (univ.image fun b : Bool × Bool => Sum.inr (i,b))
  variant i a :=
    match a with
    | .inl h => decide (∃ t ∈ terms i, E.name t = h ∧ E.mode t = true)
    | .inr _ => false
  rigid a :=
    match a with
    | .inl h => E.rigid h
    | .inr _ => False

theorem mem (i : I) (h : H) :
    Sum.inl h ∈ E.principal.row i ↔ ∃ u ∈ terms i, E.name u = h := by
  simp [principal]

theorem variant {i : I} {u : T} (hu : u ∈ terms i) :
    E.principal.variant i (.inl (E.name u)) = E.mode u := by
  have he : (∃ t ∈ terms i, E.name t = E.name u ∧ E.mode t = true) ↔ E.mode u = true := by
    constructor
    · rintro ⟨t,ht,eq,em⟩
      exact (E.consistent i t u ht hu eq).symm.trans em
    · exact fun h => ⟨u,hu,rfl,h⟩
  simp [principal,he]

def slots : Rectangles.Slots I (Principal I H) where
  row := E.principal.row
  slot i c b := .inr (i,c,b)
  color
    | .inl _ => false
    | .inr (_,c,_) => c
  private_mem := by intro i c b j; simp [principal]; exact eq_comm
  colored _ _ _ := rfl
  different := by intro i c; simp

end Exposure

structure Scheme (terms : I → Finset T) (H G : Type) where
  left : Exposure terms H
  right : Exposure terms G
  unique : ∀ i, Set.InjOn (fun a => (left.name a,right.name a)) ↑(terms i)

namespace Scheme
variable (S : Scheme terms H G)

def cell (a : T) : Principal I H × Principal I G :=
  (.inl (S.left.name a),.inl (S.right.name a))

/-- The diagonal has one auxiliary intersection for each forbidden
pair. Including the equation index avoids choosing a global witness. -/
def forbidden (i : I) :=
  (S.left.principal.row i ×ˢ S.right.principal.row i) \ (terms i).image S.cell

abbrev Test := (i : I) × ↥(S.forbidden i)

def fst (z : S.Test) := z.2.val.1
def snd (z : S.Test) := z.2.val.2

def layout : Layout S.left.principal S.right.principal S.fst S.snd terms where
  x a := .inl (S.left.name a)
  y a := .inl (S.right.name a)
  s := S.left.mode
  t := S.right.mode
  occurs i a ha := ⟨(S.left.mem ..).mpr ⟨a,ha,rfl⟩, (S.right.mem ..).mpr ⟨a,ha,rfl⟩,
    S.left.variant ha,S.right.variant ha⟩
  separate i := by
    intro a ha b hb he
    apply S.unique i ha hb
    simpa using he
  cover := by
    intro i a b ha hb
    by_cases h : (a,b) ∈ (terms i).image S.cell
    · obtain ⟨u,hu,eq⟩ := mem_image.mp h
      exact .inl ⟨u,hu,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    · have h' : (a,b) ∈ S.forbidden i := mem_sdiff.mpr ⟨mem_product.mpr ⟨ha,hb⟩,h⟩
      exact .inr ⟨⟨i,⟨(a,b),h'⟩⟩,rfl,rfl⟩

abbrev leftAxis := axis S.left.principal S.fst
abbrev rightAxis := axis S.right.principal S.snd

def origins (p : H → G → Prop) : Principal I H → Principal I G → Prop
  | .inl a, .inl b => p a b
  | _, _ => False

def prescribed (p : H → G → Prop) := pins (Z := S.Test) (origins (I := I) p)

theorem equations {p : H → G → Prop} {D : Data S.leftAxis S.rightAxis}
    (sol : D.Solves (S.prescribed p)) (i : I) (k l : ℤ) :
    (∑ u ∈ terms i, D.weight (.inl (.inl (S.left.name u))) (.inl (.inl (S.right.name u)))
      (S.left.mode u) (S.right.mode u) k l) = 1 :=
  S.layout.exact_one sol i k l

end Scheme
end CodeCompletion.Grid.Panels
