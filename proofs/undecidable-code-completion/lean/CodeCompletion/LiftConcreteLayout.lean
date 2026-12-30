module

public import CodeCompletion.LiftConcrete

/-! # Numberings for the four cycle layouts

There are r five-phase blocks, p signal pairs preceding the blocks and
q signal pairs following them. Ordinary signals and controls can be
numbered in their respective groups. The left inner cycle has q = 0,
the right inner cycle has the controls in the last group, and the two
outer cycles have p = 0.
-/

@[expose] public section
noncomputable section

namespace CodeCompletion.Lift.Cycle.Numbered
open Vertex
open ThreeWordCodes ThreeWordCodes.WordSeries
open scoped ThreeWordCodes.WordSeries

variable (r p q : ℕ)

abbrev Phase := Vertex (Fin r) (Fin (p+q))

def pos : Phase r p q → ℕ
  | origin => 0
  | c i => 1 + 2*p + 5*i.val
  | a i => 2 + 2*p + 5*i.val
  | z i => 3 + 2*p + 5*i.val
  | b i => 4 + 2*p + 5*i.val
  | m i => 5 + 2*p + 5*i.val
  | signal j => 1 + 2*j.val + (if j.val < p then 0 else 5*r)
  | delta j => 2 + 2*j.val + (if j.val < p then 0 else 5*r)

def size := 1 + 2*(p+q) + 5*r

set_option maxHeartbeats 800000 in
theorem injective : Function.Injective (pos r p q) := by
  intro u v e
  cases u <;> cases v <;> simp only [pos] at e <;>
    (try split_ifs at e) <;> first | rfl | omega | (congr 1; omega)

theorem bounded (u : Phase r p q) : pos r p q u < size r p q := by
  cases u <;> simp only [pos,size] <;> (try split_ifs) <;> omega

private theorem signal_pair (n shift : ℕ) (j : Fin (p+q))
    (h : shift = if j.val < p then 0 else 5*r)
    (lo : 1 + 2*j.val + shift ≤ n) (hi : n ≤ 2 + 2*j.val + shift) :
    ∃ v, pos r p q v = n := by
  by_cases e : n = 1 + 2*j.val + shift
  · exact ⟨signal j,by rw [pos,← h,e]⟩
  · exact ⟨delta j,by rw [pos,← h]; omega⟩

theorem full (n : ℕ) (hn : n < size r p q) : ∃ v, pos r p q v = n := by
  unfold size at hn
  by_cases zero : n = 0
  · exact ⟨origin,zero.symm⟩
  by_cases front : n ≤ 2*p
  · let j : Fin (p+q) := ⟨(n-1)/2,by omega⟩
    exact signal_pair r p q n 0 j
      (by rw [ite_eq_left (by simp [j]; omega)]) (by simp [j]; omega) (by simp [j]; omega)
  by_cases back : 2*p + 5*r < n
  · let j : Fin (p+q) := ⟨(n-1-5*r)/2,by omega⟩
    exact signal_pair r p q n (5*r) j
      (by rw [ite_eq_right (by simp [j]; omega)]) (by simp [j]; omega) (by simp [j]; omega)
  let i : Fin r := ⟨(n-1-2*p)/5,by omega⟩
  by_cases h₁ : n = 1+2*p+5*i.val
  · exact ⟨c i,h₁.symm⟩
  by_cases h₂ : n = 2+2*p+5*i.val
  · exact ⟨a i,h₂.symm⟩
  by_cases h₃ : n = 3+2*p+5*i.val
  · exact ⟨z i,h₃.symm⟩
  by_cases h₄ : n = 4+2*p+5*i.val
  · exact ⟨b i,h₄.symm⟩
  exact ⟨m i,by simp only [pos,i] at *; omega⟩

def layout : Layout (Fin r) (Fin (p+q)) where
  pos := pos r p q
  inj := injective _ _ _
  ca i := by simp only [pos]; omega
  az i := by simp only [pos]; omega
  zb i := by simp only [pos]; omega
  bm i := by simp only [pos]; omega
  sd i := by simp only [pos]; omega

def numbering : Numbering (layout r p q) where
  N := size r p q
  pos := by unfold size; omega
  bound := bounded _ _ _
  full := full _ _ _


/-- The factorization on a concrete numbered cycle. The orders, signal
incidences and delays are arbitrary subject to the bounds in Orders. -/
theorem coefficient (o : Orders (Fin r) (Fin (p+q))) (w : Word (Phase r p q))
    (chain : w.IsChain (numbering r p q).follows) :
    let B := numbering r p q
    (poly (B.turns o) + (poly (B.language (Numbering.left o)) ⋆
      poly (B.language (Numbering.right o)))) w =
    ((epsilon : Series (Phase r p q)) + ((poly (B.language (Numbering.left o)) ⋆ letters) ⋆
      poly (B.language (Numbering.right o)))) w := by
  let B := numbering r p q
  exact cycle_identity (show poly (B.language (Numbering.right o)) [] = 1 by
    simp [poly,B.right_empty]) (B.turn_zero o) (B.whole o) w chain

end CodeCompletion.Lift.Cycle.Numbered

namespace CodeCompletion.Lift.Cycle.Numbering

open ThreeWordCodes ThreeWordCodes.WordSeries
open scoped ThreeWordCodes.WordSeries

variable {E A : Type*}

private theorem map_conv {j : E → A} {p q : Series E} {s t : Series A}
    (hp : ∀ x, s (List.map j x) = p x) (hq : ∀ x, t (List.map j x) = q x)
    (w : Word E) : (s ⋆ t) (w.map j) = (p ⋆ q) w := by
  induction w generalizing p s with
  | nil => exact congrArg₂ Nat.mul (hp []) (hq [])
  | cons a w ih =>
    rw [List.map_cons,conv_cons,conv_cons]
    exact congrArg₂ Nat.add (congrArg₂ Nat.mul (hp []) (hq (a :: w)))
      (ih (p := shift a p) (s := shift (j a) s) (fun u => hp (a :: u)))

private theorem map_poly {j : E → A} (inj : Function.Injective j) (X : Set (Word E))
    (w : Word E) : poly (List.map j '' X) (w.map j) = poly X w := by
  have eq : w.map j ∈ List.map j '' X ↔ w ∈ X := (List.map_injective_iff.mpr inj).mem_set_image
  by_cases h : w ∈ X
  · simp [poly,eq.mpr h,h]
  · simp [poly,mt eq.mp h,h]

variable {I S : Type*} {l : Layout I S} (B : Numbering l) (o : Orders I S)

/-- The coefficient identity is unchanged by any injective labelling
of the cycle edges in the ambient graph. -/
theorem labelled {j : Vertex I S → A} (inj : Function.Injective j)
    (w : Word (Vertex I S)) (hw : w.IsChain B.follows) :
    let P := List.map j '' B.language (left o)
    let Q := List.map j '' B.language (right o)
    let K := List.map j '' B.turns o
    (poly K + (poly P ⋆ poly Q)) (w.map j) =
      ((epsilon : Series A) + ((poly P ⋆ letters) ⋆ poly Q)) (w.map j) := by
  have letters_eq (v : Word (Vertex I S)) : letters (v.map j) = letters v := by
    match v with
    | [] | [_] | _ :: _ :: _ => rfl
  have eps : epsilon (w.map j) = epsilon w := by cases w <;> rfl
  dsimp only [Pi.add_apply]
  rw [map_poly inj,map_conv (map_poly inj _) (map_poly inj _),eps,
    map_conv (map_conv (map_poly inj _) letters_eq) (map_poly inj _)]
  exact cycle_identity (show poly (B.language (right o)) [] = 1 by
    simp [poly,B.right_empty]) (B.turn_zero o) (B.whole o) w hw


/-- The phases carrying master markers. -/
def master : Vertex I S → Prop
  | .origin | .m _ | .c _ | .delta _ => True
  | _ => False

/-- Natural master markers as a language of edge words. -/
def markers : Set (Word (Vertex I S)) :=
  {z | ∃ v k, master v ∧ k < o.order v ∧ B.arc v .origin k = z}

/-- Exactly the P arcs ending at the origin are master markers. -/
theorem marker_test (v : Vertex I S) (k : ℕ) :
    B.arc v .origin k ∈ B.language (left o) ↔ master v ∧ k < o.order v := by
  have e : B.arc v .origin k ∈ B.language (left o) ↔ left o v .origin k := by
    rw [← language_pos (B := B) (left_unit o)]
    by_cases h : B.arc v .origin k ∈ B.language (left o) <;> simp [poly,h]
  rw [e]
  cases v <;> simp [master,left,Orders.keep,Orders.block,Orders.missing]

theorem markers_sub : B.markers o ⊆ B.language (left o) := by
  rintro _ ⟨v,k,hv,hk,rfl⟩
  exact (B.marker_test o _ _).mpr ⟨hv,hk⟩

private theorem terminal_conv (f : Series (Vertex I S)) (v : Vertex I S)
    (z : Word (Vertex I S)) (h : B.Runs v z .origin) :
    (f ⋆ poly (B.markers o)) z = (f ⋆ poly (B.language (left o))) z := by
  have same (u : Vertex I S) (w : Word (Vertex I S)) (p : B.Runs u w .origin) :
      poly (B.markers o) w = poly (B.language (left o)) w := by
    by_cases hm : w ∈ B.language (left o)
    · have h' : w ∈ B.markers o := by
        obtain ⟨k,rfl⟩ := p.as_arc
        obtain ⟨hu,hk⟩ := (B.marker_test o _ _).mp hm
        exact ⟨u,k,hu,hk,rfl⟩
      simp [poly,hm,h']
    · have h' : w ∉ B.markers o := fun he => hm (B.markers_sub o he)
      simp [poly,hm,h']
  induction z generalizing f v with
  | nil => simp [same v [] h]
  | cons a z ih =>
    rw [conv_cons,conv_cons,same _ _ h]
    cases h with
    | cons h => rw [ih _ _ h]

/-- Every path ending at the origin is covered once by W times
the natural master markers. -/
theorem all_markers (u : Vertex I S) (k : ℕ) :
    ((poly (B.language (right o)) ⋆ kleene (poly (B.turns o))) ⋆
      poly (B.markers o)) (B.arc u .origin k) = 1 := by
  rw [B.terminal_conv o _ _ _ (B.run_arc ..)]
  exact B.whole o _ (B.run_arc ..).chain

end CodeCompletion.Lift.Cycle.Numbering
