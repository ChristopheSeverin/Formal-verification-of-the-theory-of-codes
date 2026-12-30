module

public import CodeCompletion.GraphNetworkForms
public import CodeCompletion.GraphNetworkValidity

/-! # The paths of the spanning terms

A wing is always composable up to the inner origin. Both a valid
probe and the central connector may follow it, including when either
part of the wing contains zero letters.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift.Cycle (Numbering Layout)
open scoped Classical

variable {I H J G E : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View}

def Form.Valid : Form A B → Prop
  | .probeL _ D => Phase.Probe (Graph.inc A) D
  | .probeR _ D => Phase.Probe (Graph.inc B) D
  | .both _ _ => True

private theorem to_end {S : Type} {l : Layout I S} (T : Numbering l) (C : E → E → Prop)
    (f : Lift.Cycle.Vertex I S → E) (e : E)
    (adj : ∀ a b, T.follows a b → C (f a) (f b))
    (stop : ∀ a, T.next a = .origin → C (f a) e)
    (u : Lift.Cycle.Vertex I S) (k : ℕ) :
    (((T.arc u .origin k).map f) ++ [e]).IsChain C := by
  have run := T.run_arc u .origin k
  refine List.isChain_append.mpr
    ⟨(List.isChain_map _).mpr (run.chain.imp (fun {a b} => adj a b)),.singleton _,?_⟩
  intro i hi j hj
  change _ = some i at hi
  rw [List.getLast?_map] at hi
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hi
  have eq : e = j := Option.some.inj hj
  subst j
  exact stop t (run.last ht).symm

theorem leg_to_end (L : Represents A v) (d : Bool) (x : Wing A)
    (C : E → E → Prop) (f : Tags A → E) (e : E)
    (adj : ∀ a b, follows d L a b → C (f a) (f b))
    (stop : ∀ a, (ends d L a).2 = some (.inl .origin) → C (f a) e) :
    ((leg L d x).map f ++ [e]).IsChain C := by
  let T := L.numbering (zone d)
  let O := L.outer.numbering .outer
  have core (u k) : ((T.arc u .origin k).map (f ∘ coreLetter) ++ [e]).IsChain C := by
    refine to_end T _ _ _ ?_ ?_ u k
    · intro a b h
      apply adj
      change T.next a = b at h
      subst b
      simp [T,follows,ends,join,coreLetter]
    · intro a h
      apply stop
      simp [T] at h
      simp [ends,coreLetter,h]
  cases x with
  | plain u k =>
    rw [leg,markIn,List.map_map]
    exact core u k
  | turn u k t =>
    let g := f (transferTag A)
    have rim : ((O.arc u .origin k).map (f ∘ rimLetter) ++ [g]).IsChain C := by
      refine to_end O _ _ _ ?_ ?_ u k
      · intro a b h
        apply adj
        change O.next a = b at h
        subst b
        simp [O,follows,ends,join,rimLetter]
      · intro a h
        apply adj
        simp [O] at h
        simp [follows,ends,rimLetter,transferTag,join,h]
    have last := core .origin t
    change (markOut A (O.arc u .origin k) ++ transferTag A ::
      markIn A (T.arc .origin .origin t)).map f ++ [e] |>.IsChain C
    rw [List.map_append,List.map_cons,markOut,markIn,List.map_map,List.map_map,
      List.append_assoc,List.cons_append]
    have run := T.run_arc .origin .origin t
    cases eq : T.arc .origin .origin t with
    | nil =>
      apply List.isChain_append_cons_cons.mpr
      exact ⟨rim,stop _ rfl,.singleton _⟩
    | cons b y =>
      rw [eq] at run last
      obtain rfl := (run.head (i := b) rfl).symm
      exact List.isChain_append_cons_cons.mpr ⟨rim,adj _ _ (by simp
        [follows,join,ends,coreLetter,transferTag]),last⟩

theorem spell_paths (L : Represents A v) (R : Represents B w) {s : Form A B} (h : s.Valid) :
    (spell L R s).IsChain (compose L R) := by
  cases s with
  | probeL x D =>
    change Phase.Probe (Graph.inc A) D at h
    rw [spell,tipped,List.map_append,List.map_singleton]
    apply leg_to_end L true x _ _ _ (fun a b => (west_iff L R a b).mpr)
    intro a ha
    apply (west_iff L R a _).mpr
    exact ⟨_,ha,by simp [innerExit,ends,h]⟩
  | probeR y D =>
    change Phase.Probe (Graph.inc B) D at h
    rw [spell,tipped,orient,List.map_append,List.map_singleton]
    apply List.isChain_reverse.mpr
    apply leg_to_end R false y _ _ _ (fun a b => (east_iff L R b a).mpr)
    intro a ha
    apply (east_iff L R _ a).mpr
    exact ⟨_,ha,by simp [innerExit,ends,h]⟩
  | both x y =>
    apply connector_chain
    · exact leg_to_end L true x _ _ _ (fun a b => (west_iff L R a b).mpr)
        (fun a => (to_center L R a).mpr)
    · exact leg_to_end R false y _ _ _ (fun a b => (east_iff L R b a).mpr)
        (fun a => (from_center L R a).mpr)

end CodeCompletion.GraphCode.Network
