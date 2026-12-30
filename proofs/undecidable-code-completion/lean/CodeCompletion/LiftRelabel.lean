module

public import CodeCompletion.Lift

/-! # Changing the alphabet of the path factors

The partial map from new letters to old letters can omit any unused
letters and introduce new ones in the same step. It need only be injective
where defined. Words containing undefined letters have zero negative
coefficient, so the path relation can be pulled back along any total
extension. This allows the graph proof to use typed edges, including
potential probes that never occur in a prescription.
-/

@[expose] public noncomputable section

namespace CodeCompletion.Lift

open ThreeWordCodes ThreeWordCodes.WordSeries
open scoped ThreeWordCodes.WordSeries

variable {E F : Type*}

structure Factors (E : Type*) where
  compose : E → E → Prop
  P : Set (Word E)
  Q : Set (Word E)
  paths : ∀ w ∈ P, w.IsChain compose
  qpaths : ∀ w ∈ Q, w.IsChain compose
  p0 : [] ∈ P
  q0 : [] ∈ Q
  fp : P.Finite
  fq : Q.Finite
  r : E → ℤ
  t : E → ℤ
  labels : Labels P Q r t
  positive : ∀ w, w ≠ [] → w.IsChain compose → Good (poly P) (poly Q) w

def Factors.support (D : Factors E) := positivePaths D.compose D.P D.Q

structure Restriction (E F : Type*) where
  read : F → E
  used : Set F
  inj : Set.InjOn read used

namespace Restriction

variable (f : Restriction E F)

def valid (w : Word F) := ∀ a ∈ w, a ∈ f.used

def pull (X : Set (Word E)) : Set (Word F) :=
  {w | f.valid w ∧ w.map f.read ∈ X}

theorem finite {X : Set (Word E)} (hX : X.Finite) : (f.pull X).Finite := by
  apply Set.Finite.of_finite_image (f := List.map f.read)
  · exact hX.subset (by rintro _ ⟨_,h,rfl⟩; exact h.2)
  intro x hx y hy he
  have act (u v : Word F) (hu : f.valid u) (hv : f.valid v)
      (e : u.map f.read = v.map f.read) : u = v := by
    induction u generalizing v with
    | nil => simpa using e.symm
    | cons a u ih =>
      cases v with
      | nil => cases e
      | cons b v =>
        obtain ⟨eq,h⟩ := List.cons.inj e
        exact congrArg₂ List.cons (f.inj (hu _ List.mem_cons_self) (hv _ List.mem_cons_self) eq)
          (ih v (fun _ hm => hu _ (.tail _ hm)) (fun _ hm => hv _ (.tail _ hm)) h)
  exact act _ _ hx.1 hy.1 he

theorem labels {P Q : Set (Word E)} {r t : E → ℤ} (h : Labels P Q r t) :
    Labels (f.pull P) (f.pull Q) (r ∘ f.read) (t ∘ f.read) where
  left u a i hu hn hi := by
    apply h.left (u.map f.read) (f.read a) (f.read i)
    · simpa using hu.2
    · exact fun he => hn ⟨fun _ hm => hu.1 _ (List.mem_append_left _ hm),he⟩
    · have he := List.head?_map (f := f.read) (l := u ++ [a])
      rw [hi,List.map_append,List.map_singleton] at he
      exact he
  right u a i hu hn hi := by
    apply h.right (u.map f.read) (f.read a) (f.read i)
    · exact hu.2
    · exact fun he => hn ⟨fun _ hm => hu.1 _ (.tail _ hm),he⟩
    · have he := List.getLast?_map (f := f.read) (l := a :: u)
      rw [hi] at he
      exact he

theorem product {p q : Series E} {s t : Series F}
    (l : ∀ w, f.valid w → s w = p (w.map f.read))
    (r : ∀ w, f.valid w → t w = q (w.map f.read))
    (w : Word F) (hw : f.valid w) :
    (s ⋆ t) w = (p ⋆ q) (w.map f.read) := by
  induction w generalizing s p with
  | nil => exact congrArg₂ Nat.mul (l [] hw) (r [] hw)
  | cons a w ih =>
    rw [List.map_cons,conv_cons,conv_cons]
    have ha := hw a List.mem_cons_self
    refine congrArg₂ Nat.add (congrArg₂ Nat.mul (l [] (by simp [valid])) (r _ hw))
      (ih (p := shift (f.read a) p) (s := shift a s) ?_ (fun _ hm => hw _ (.tail _ hm)))
    intro u hu
    exact l (a :: u) (by simp [valid,ha]; exact hu)

theorem indicator (X : Set (Word E)) (w : Word F) (hw : f.valid w) :
    poly (f.pull X) w = poly X (w.map f.read) := by
  by_cases h : w.map f.read ∈ X
  · have h' : w ∈ f.pull X := ⟨hw,h⟩
    simp [poly,h',h]
  · have h' : w ∉ f.pull X := fun e => h e.2
    simp [poly,h',h]

theorem marked (P Q : Set (Word E)) (w : Word F) (hw : f.valid w) :
    ((poly (f.pull P) ⋆ letters) ⋆ poly (f.pull Q)) w =
      ((poly P ⋆ letters) ⋆ poly Q) (w.map f.read) := by
  refine f.product (f.product (f.indicator P) ?_) (f.indicator Q) w hw
  rintro (_|⟨a,_|⟨b,w⟩⟩) _ <;> rfl

theorem positive (D : Factors E) (w : Word F) (ne : w ≠ [])
    (path : w.IsChain (fun a b => D.compose (f.read a) (f.read b))) :
    Good (poly (f.pull D.P)) (poly (f.pull D.Q)) w := by
  unfold Good
  by_cases hv : f.valid w
  · rw [f.marked _ _ _ hv,f.product (f.indicator _) (f.indicator _) _ hv]
    exact D.positive _ (by simpa using ne) ((List.isChain_map _).mpr path)
  apply (Nat.eq_zero_of_not_pos ?_).le.trans (Nat.zero_le _)
  intro hp
  obtain ⟨u,v,rfl,hu,hv'⟩ := conv_pos.mp hp
  have valid_of {X : Set (Word E)} {z : Word F} (h : 0 < poly (f.pull X) z) : f.valid z := by
    by_cases inX : z ∈ f.pull X
    · exact inX.1
    · simp [poly,inX] at h
  exact hv (fun a ha => (List.mem_append.mp ha).elim (valid_of hu a) (valid_of hv' a))

def factors (D : Factors E) : Factors F where
  compose a b := D.compose (f.read a) (f.read b)
  P := f.pull D.P
  Q := f.pull D.Q
  paths w h := (List.isChain_map _).mp (D.paths _ h.2)
  qpaths w h := (List.isChain_map _).mp (D.qpaths _ h.2)
  p0 := ⟨by simp [valid],D.p0⟩
  q0 := ⟨by simp [valid],D.q0⟩
  fp := f.finite D.fp
  fq := f.finite D.fq
  r := D.r ∘ f.read
  t := D.t ∘ f.read
  labels := f.labels D.labels
  positive := f.positive D

theorem support (D : Factors E) (w : Word F) (hw : f.valid w) :
    w ∈ (f.factors D).support ↔ w.map f.read ∈ D.support := by
  unfold Factors.support positivePaths
  simp only [Set.mem_ofPred_eq,factors,List.isChain_map,
    f.marked _ _ _ hw,f.product (f.indicator _) (f.indicator _) _ hw]

end Restriction
end CodeCompletion.Lift
