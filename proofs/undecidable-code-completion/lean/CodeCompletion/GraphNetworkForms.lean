module

public import CodeCompletion.GraphNetworkTables

/-! # Unique parameters for spanning words

Inside a wing a terminal arc may be preceded by an outer arc and the
transfer. A central letter separates two such descriptions. In contrast,
a probe on just one wing does not contain the central letter.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift.Cycle.Numbering (Column)
open scoped Classical

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View} {n : ℕ}

inductive Wing (A : Grid.Axis I H) where
  | plain (u : Node I H) (k : ℕ)
  | turn (u : Node I (Graph.Copy A)) (k d : ℕ)

def leg (L : Represents A v) (b : Bool) : Wing A → Word (Tags A)
  | .plain u k => markIn A ((L.numbering (zone b)).arc u .origin k)
  | .turn u k d => gateAt A ((L.outer.numbering .outer).arc u .origin k)
      ((L.numbering (zone b)).arc .origin .origin d)

theorem leg_inj (L : Represents A v) (b : Bool) : Function.Injective (leg L b) := by
  rintro (⟨u,k⟩|⟨u,k,d⟩) (⟨x,j⟩|⟨x,j,e⟩) h <;> simp only [leg] at h
  · have eq := (L.numbering (zone b)).terminal_inj (a₁ := (u,k)) (a₂ := (x,j)) (in_inj h)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl
  · have a := congrArg envelope h
    rw [in_empty,gate_trace] at a
    cases a
  · have a := congrArg envelope h
    rw [gate_trace,in_empty] at a
    cases a
  · let O := L.outer.numbering .outer
    let T := L.numbering (zone b)
    have q := gateWord_inj (A := A) Function.injective_id
      (a₁ := (O.arc u .origin k,T.arc .origin .origin d))
      (a₂ := (O.arc x .origin j,T.arc .origin .origin e)) h
    obtain ⟨o,t⟩ := Prod.mk.inj q
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (O.terminal_inj (a₁ := (u,k)) (a₂ := (x,j)) o)
    rw [T.arc_inj t]

def passage (A : Grid.Axis I H) (B : Grid.Axis J G) (x : Word (Tags A)) (y : Word (Tags B)) :=
  x.map (west A B) ++ cross A B :: orient A B y

theorem orient_inj : Function.Injective (orient A B) :=
  List.reverse_injective.comp (List.map_injective_iff.mpr
    (Sum.inr_injective.comp Sum.inl_injective))

theorem passage_inj {x u : Word (Tags A)} {y t : Word (Tags B)}
    (e : passage A B x y = passage A B u t) : x = u ∧ y = t := by
  induction x generalizing u with
  | nil =>
    cases u with
    | nil => exact ⟨rfl,orient_inj (List.cons.inj e).2⟩
    | cons => cases e
  | cons a x ih =>
    cases u with
    | nil => cases e
    | cons b u =>
      have h := ih (List.cons.inj e).2
      exact ⟨congrArg₂ List.cons (Sum.inl.inj (List.cons.inj e).1) h.1,h.2⟩

theorem passage_cross (x : Word (Tags A)) (y : Word (Tags B)) :
    cross A B ∈ passage A B x y := by simp [passage]

def tipped (L : Represents A v) (b : Bool) (x : Wing A) (D : Set (Phase I H)) :=
  leg L b x ++ [innerExit A D]

inductive Form (A : Grid.Axis I H) (B : Grid.Axis J G) where
  | probeL (x : Wing A) (D : Set (Phase I H))
  | probeR (y : Wing B) (D : Set (Phase J G))
  | both (x : Wing A) (y : Wing B)

def spell (L : Represents A v) (R : Represents B w) : Form A B → Word (Alphabet A B)
  | .probeL x D => (tipped L true x D).map (west A B)
  | .probeR y D => orient A B (tipped R false y D)
  | .both x y => passage A B (leg L true x) (leg R false y)

theorem tipped_inj {L : Represents A v} {b : Bool} {x y : Wing A} {D T : Set (Phase I H)}
    (h : tipped L b x D = tipped L b y T) : x = y ∧ D = T := by
  have he : D = T := by simpa [tipped,innerExit] using congrArg List.getLast? h
  subst T
  exact ⟨leg_inj L b (List.append_cancel_right h),rfl⟩

theorem spell_inj (L : Represents A v) (R : Represents B w) : Function.Injective (spell L R) := by
  rintro (⟨x,D⟩|⟨y,D⟩|⟨x,y⟩) (⟨u,T⟩|⟨t,T⟩|⟨u,t⟩) e <;> simp only [spell] at e
  · obtain ⟨rfl,rfl⟩ := tipped_inj (List.map_injective_iff.mpr Sum.inl_injective e)
    rfl
  · have := (apart_wings e).1; simp [tipped] at this
  · exact False.elim (no_west_cross _ (e.symm ▸ passage_cross _ _))
  · have := (apart_wings e.symm).1; simp [tipped] at this
  · obtain ⟨rfl,rfl⟩ := tipped_inj (orient_inj e)
    rfl
  · exact False.elim (no_east_cross _ (e.symm ▸ passage_cross _ _))
  · exact False.elim (no_west_cross _ (e ▸ passage_cross _ _))
  · exact False.elim (no_east_cross _ (e ▸ passage_cross _ _))
  · obtain ⟨h,k⟩ := passage_inj e
    rw [leg_inj _ _ h,leg_inj _ _ k]

def privateValue (u : Node I (Graph.Copy A)) (k : ℕ) (f : Graph.Copy A ⊕ I → ℕ) : ℕ :=
  match u,k with
  | .delta s,0 => f s
  | _,_ => 0

theorem private_pos {u : Node I (Graph.Copy A)} {k : ℕ} {f : Graph.Copy A ⊕ I → ℕ}
    (h : 0 < privateValue u k f) : ∃ s, u = .delta s ∧ k = 0 ∧ 0 < f s := by
  unfold privateValue at h
  split at h
  · exact ⟨_,rfl,rfl,h⟩
  · omega

theorem private_le (u : Node I (Graph.Copy A)) (k : ℕ) {f : Graph.Copy A ⊕ I → ℕ}
    (h : ∀ s, f s ≤ 1) : privateValue u k f ≤ 1 := by
  unfold privateValue
  split
  · exact h _
  · omega

def Wing.num : Wing A → ℕ
  | .plain _ _ => 0
  | .turn _ _ _ => 1

theorem leg_num (L : Represents A v) (b : Bool) (x : Wing A) :
    (envelope (leg L b x)).length = x.num := by
  cases x <;> simp [leg,in_empty,gate_trace,Wing.num]

def Form.num : Form A B → ℕ
  | .probeL x _ => x.num + 1
  | .probeR y _ => y.num + 1
  | .both x y => x.num + (1 + y.num)

theorem tipped_num (L : Represents A v) (b : Bool) (x : Wing A) (D) :
    (envelope (tipped L b x D)).length = x.num + 1 := by
  rw [tipped,append_trace,List.length_append,leg_num]
  rfl

theorem spell_num (L : Represents A v) (R : Represents B w) (a : Form A B) :
    degree (spell L R a) = a.num := by
  cases a with
  | probeL => rw [spell,west_deg,tipped_num,Form.num]
  | probeR => rw [spell,east_deg,tipped_num,Form.num]
  | both x y =>
    rw [spell,passage,degree,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    change degree ((leg L true x).map (west A B)) +
      (1 + degree (orient A B (leg R false y))) = _
    rw [west_deg,east_deg,leg_num,leg_num,Form.num]

end CodeCompletion.GraphCode.Network
