module

public import CodeCompletion.GraphSheetDefectsQ

/-! # Lifting labels on the words of the central connector

The contact classification gives the inequalities on the graph words
after the two cycle alphabets are mapped to a common alphabet. A missing
initial edge at the special b or control starts would contradict the
presence of the coefficient at the successor.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Sheet

open Lift Lift.Cycle.Numbering ThreeWordCodes

variable {I J H G E : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}
    {v w : View}

/-- Transport a connector series to the common alphabet, preserving the
positive support. The right word is already in its global orientation. -/
def patch (f : Node I H → E) (g : Node J G → E) (a : E)
    (F : Word (Node I H) → Word (Node J G) → ℕ) : Set (Word E) :=
  {z | ∃ x y, 0 < F x y ∧ x.map f ++ a :: y.map g = z}

private theorem first_place {S : Type} {l : Cycle.Layout I (S ⊕ I)}
    {C : Cycle.Numbering l} (f : Node I S → E)
    (loc : E → Place) (place : Phase → Place) (a : E)
    (hf : ∀ u, loc (f u) = place u.phase) (ha : loc a = place .origin)
    {u : Node I S} {k : ℕ} (zs : List E) {i : E}
    (hd : ((C.arc u .origin k).map f ++ a :: zs).head? = some i) :
    loc i = place u.phase := by
  have p := C.run_arc u .origin k
  cases e : C.arc u .origin k with
  | nil =>
    obtain ⟨rfl,_⟩ := arc_nil e
    rw [e] at hd
    exact (Option.some.inj hd : a = i) ▸ ha
  | cons b x =>
    rw [e] at p hd
    have hu := p.head (i := b) rfl
    subst b
    exact (Option.some.inj hd : f u = i) ▸ hf u

private theorem last_place {l : Cycle.Layout J (G ⊕ J)}
    {C : Cycle.Numbering l} (g : Node J G → E)
    (loc : E → Place) (a : E)
    (hg : ∀ u, loc (g u) = .right u.phase) (ha : loc a = .right .origin)
    {u : Node J G} {k : ℕ} (zs : List E) {i : E}
    (last : (zs ++ a :: (C.arc u .origin k).reverse.map g).getLast? = some i) :
    loc i = .right u.phase := by
  rw [← List.head?_reverse,List.reverse_append,List.reverse_cons,← List.map_reverse,
    List.reverse_reverse,List.append_assoc,List.singleton_append] at last
  exact first_place g loc .right a hg ha zs.reverse last

variable [Nonempty I] [Nonempty J] (D : Sheet A B n)
    (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "lo" => innerOrders A hn hl
local notation "ro" => innerOrders B hn hr
local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)
local notation "linkD" => D.link L R hn hl hr

variable [Fintype (Node J G)] [Fintype (Node I H)]

theorem patch_labels [Fintype (Column (innerOrders B hn hr))]
    (f : Node I H → E) (g : Node J G → E) (a : E)
    (src dst : E → Place)
    (hf : ∀ u, src (f u) = .left u.phase) (hg : ∀ u, dst (g u) = .right u.phase)
    (ha : src a = .left .origin) (hb : dst a = .right .origin) :
    Labels (patch f g a (linkD).correctP) (patch f g a (linkD).correctQ)
      (rk ∘ src) (tk ∘ dst) := by
  apply labels_of_classes
  · intro p b i mem _ hd
    obtain ⟨x,y,hxy,eq⟩ := mem
    obtain ⟨m,⟨u,d⟩,hp,rfl,rfl⟩ := ((linkD).correctP_iff x y).mp hxy
    have last : (p ++ [b]).getLast? = some b := by simp
    rw [← eq] at hd last
    rw [first_place f src .left a hf ha _ hd,last_place g dst a hg hb _ last]
    exact .central (D.positive_Px L R hn hl hr m u d hp)
  · intro p b i mem loss last
    obtain ⟨x,y,hxy,eq⟩ := mem
    obtain ⟨⟨u,k⟩,s,hq,rfl,rfl⟩ := ((linkD).correctQ_iff x y).mp hxy
    have hd : (b :: p).head? = some b := rfl
    rw [← eq] at hd last
    change (((LB).arc u .origin k).map f ++ a ::
      ((RB).arc s.site .origin s.idx).reverse.map g).head? = some b at hd
    change (((LB).arc u .origin k).map f ++ a ::
      ((RB).arc s.site .origin s.idx).reverse.map g).getLast? = some i at last
    rw [first_place f src .left a hf ha _ hd,last_place g dst a hg hb _ last]
    rcases D.positive_correctQ L R hn hl hr u s.site k s.idx hxy with cls|⟨z,hz,hz'⟩
    · exact .central cls
    · change ((LB).arc u .origin k).map f ++ a ::
        ((RB).arc s.site .origin s.idx).reverse.map g = b :: p at eq
      rw [hz,List.map_cons,List.cons_append] at eq
      exact False.elim (loss ⟨_,_,hz',(List.cons.inj eq).2⟩)

theorem typed_labels [Fintype (Column (innerOrders B hn hr))] :
    Labels (patch (leftLetter A B) (rightLetter A B) (.inr (.inr ())) (linkD).correctP)
      (patch (leftLetter A B) (rightLetter A B) (.inr (.inr ())) (linkD).correctQ)
      (rk ∘ Prod.fst ∘ Defects.endpoints L R) (tk ∘ Prod.snd ∘ Defects.endpoints L R) := by
  apply D.patch_labels L R hn hl hr _ _ _ (Prod.fst ∘ Defects.endpoints L R)
    (Prod.snd ∘ Defects.endpoints L R)
  · intro u; simp [leftLetter,Defects.endpoints,Defects.endpointsOnSide]
  · intro u; simp [rightLetter,Defects.endpoints,Defects.endpointsOnSide]
  · rfl
  · rfl

theorem numbered_labels [Fintype (Column (innerOrders B hn hr))] :
    Labels (patch (L.cycleLabel true 0) (R.cycleLabel false 0) 0 (linkD).correctP)
      (patch (L.cycleLabel true 0) (R.cycleLabel false 0) 0 (linkD).correctQ)
      (rk ∘ Defects.src L R) (tk ∘ Defects.dst L R) := by
  apply D.patch_labels L R hn hl hr
  · exact fun u => congrArg Prod.fst (Defects.inner_left L R u)
  · exact fun u => congrArg Prod.snd (Defects.inner_right L R u)
  · exact congrArg Prod.fst (Defects.numbered_id L R (.inr (.inr ())))
  · exact congrArg Prod.snd (Defects.numbered_id L R (.inr (.inr ())))

end CodeCompletion.GraphCode.Sheet
