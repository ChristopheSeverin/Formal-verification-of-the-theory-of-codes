module

public import CodeCompletion.GraphSupport
public import CodeCompletion.LiftConnector
public import CodeCompletion.LiftConcreteDefects

/-! # Evaluating a connector on actual edge words

Each side may use its own alphabet for the local expansion. Only
prefix and suffix values along the specified path occur in the two
products. The connector letter occupies a fixed position in the word.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Lift Lift.Cycle ThreeWordCodes ThreeWordCodes.WordSeries
open scoped ThreeWordCodes.WordSeries

variable {E F G : Type*}

theorem map_cuts {g : F → E} {x : Word F} {p q : Series E} {s t : Series F}
    (hs : ∀ i, i <+: x → p (i.map g) = s i) (ht : ∀ i, i <:+ x → q (i.map g) = t i) :
    (p ⋆ q) (x.map g) = (s ⋆ t) x := by
  induction x generalizing p s with
  | nil => exact congrArg₂ Nat.mul (hs _ (List.prefix_refl _)) (ht _ (List.suffix_refl _))
  | cons a x ih =>
    rw [List.map_cons,conv_cons,conv_cons]
    refine congrArg₂ Nat.add (congrArg₂ Nat.mul (hs [] List.nil_prefix) (ht _ (List.suffix_refl _)))
      (ih (p := shift (g a) p) (s := shift a s) ?_ ?_)
    · rintro i ⟨z,rfl⟩
      exact hs (a :: i) ⟨z,rfl⟩
    · exact fun i hi => ht _ (hi.trans (List.suffix_cons _ _))

theorem map_marked_cuts {g : F → E} {x : Word F} {p q : Series E} {s t : Series F}
    (hs : ∀ i, i <+: x → p (i.map g) = s i) (ht : ∀ i, i <:+ x → q (i.map g) = t i) :
    ((p ⋆ letters) ⋆ q) (x.map g) = ((s ⋆ letters) ⋆ t) x := by
  refine map_cuts (fun i hi => map_cuts (fun j hj => hs j (hj.trans hi)) ?_) ht
  rintro (_|⟨a,_|⟨b,w⟩⟩) _ <;> rfl

/-- Turn the two local convolutions into the coefficient at the
concatenation in the common alphabet, including both extreme cuts. -/
theorem connector_coefficient {f : F → E} {g : G → E} {p q : Series E} {a : E}
    {x : Word F} {y : Word G} {left lossQ : Series F} {right lossP : Series G} {weight : ℕ}
    (lp : ∀ i, i <+: x → p (i.map f) = left i)
    (rq : ∀ j, j <:+ y → q (j.map g) = right j)
    (lq : ∀ i, i <:+ x → q (i.map f ++ a :: y.map g) = lossQ i)
    (rp : ∀ j, j <+: y → p (x.map f ++ a :: j.map g) = lossP j)
    (bridge : weight + ((left ⋆ lossQ) x + (lossP ⋆ right) y) =
      ((left ⋆ letters) ⋆ lossQ) x + (left x * right y + ((lossP ⋆ letters) ⋆ right) y)) :
    weight + (p ⋆ q) (x.map f ++ a :: y.map g) =
      ((p ⋆ letters) ⋆ q) (x.map f ++ a :: y.map g) := by
  have lq' : ∀ i, i <:+ x → (fun u => q (u ++ a :: y.map g)) (i.map f) = lossQ i := lq
  have rp' : ∀ j, j <+: y → (fun u => p (x.map f ++ a :: u)) (j.map g) = lossP j := rp
  rw [Connector.split,Connector.marked,map_cuts lp lq',map_cuts rp' rq,
    map_marked_cuts lp lq',map_marked_cuts rp' rq,lp _ (List.prefix_refl _),
    rq _ (List.suffix_refl _)]
  exact bridge

variable {I S : Type*} {l : Layout I S} {B : Numbering l} {o : Orders I S}
  {f : Vertex I S → E} {R : E → E → Prop} {P Q : Set (Word E)}

theorem CycleAgreement.to_connector (h : CycleAgreement B o f R P Q)
    {a : E} (adj : ∀ t, B.next t = .origin → R (f t) a)
    (u : Vertex I S) (d : ℕ) :
    ((B.arc u .origin d).map f ++ [a]).IsChain R := by
  have run := B.run_arc u .origin d
  refine List.isChain_append.mpr ⟨h.chain run.chain,.singleton _,?_⟩
  intro i hi j hj
  change _ = some i at hi
  rw [List.getLast?_map] at hi
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hi
  have eq : a = j := Option.some.inj hj
  subst j
  exact adj t (run.last ht).symm

theorem connector_chain {a : E} {x y : Word E}
    (l : (x ++ [a]).IsChain R) (r : (y ++ [a]).IsChain (revRel R)) :
    (x ++ a :: y.reverse).IsChain R := by
  have hr : (a :: y.reverse).IsChain R := by
    rw [← show (y ++ [a]).reverse = a :: y.reverse by simp]
    exact List.isChain_reverse.mpr r
  cases e : y.reverse with
  | nil => exact l
  | cons b z =>
    rw [e] at hr
    exact List.isChain_append_cons_cons.mpr ⟨l,List.isChain_cons_cons.mp hr⟩

end CodeCompletion.GraphCode
