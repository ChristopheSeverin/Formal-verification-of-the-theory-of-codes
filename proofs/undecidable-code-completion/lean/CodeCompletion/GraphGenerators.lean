module

public import CodeCompletion.GraphArcsWalk
public import CodeCompletion.GraphExact
public import CodeCompletion.LiftRelabel

/-! # Prescribed generators in the typed graph

No binary word decoding or bounds on unused edge names are needed for
sufficiency. Every computed prescription is the image of a listed path
over the typed graph alphabet.
-/

@[expose] public noncomputable section

namespace CodeCompletion.GraphCode

open Reading Reading.Phase Grid.Replicate Grid.Replicate.Blocks Lift.Cycle ThreeWordCodes

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View}

namespace Represents
variable (h : Represents A v) (s : Zone) (d : Bool) (k : ℕ)

def walk (u r : Phase I H) (n : ℕ) :=
  ((h.numbering s).arc (vertexPhase.symm u) (vertexPhase.symm r) n).map vertexPhase

theorem walk_map (u r : Phase I H) (n : ℕ) :
    (h.walk s u r n).map (fun a => edgeId d k (point h a)) =
      ((h.numbering s).arc (vertexPhase.symm u) (vertexPhase.symm r) n).map
        (h.cycleLabel d k) := by rw [walk,List.map_map]; rfl

theorem walk_turn (u : Phase I H) :
    (h.walk s u u 1).map (fun a => edgeId d k (point h a)) =
      fullturn (phases s v) (cycleIds d k (phases s v)) (point h u) := by
  rw [h.walk_map,h.map_turn,Equiv.apply_symm_apply]

theorem walk_shortest (u r : Phase I H) :
    (h.walk s u r 0).map (fun a => edgeId d k (point h a)) =
      arc (phases s v) (cycleIds d k (phases s v)) (point h u) (point h r) := by
  rw [h.walk_map,h.map_shortest,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem walk_exit (u : Phase I H) :
    (h.walk s u .origin 0).map (fun a => edgeId d k (point h a)) =
      exit (phases s v) (cycleIds d k (phases s v)) (point h u) := by
  rw [h.walk_map]
  exact (h.map_exit s d k (vertexPhase.symm u)).trans (by rw [Equiv.apply_symm_apply])

theorem origin_power (n : ℕ) :
    ((h.numbering s).arc .origin .origin n).map (h.cycleLabel d k) =
      wordPow (cycleIds d k (phases s v)) n := by
  have one : ((h.numbering s).arc .origin .origin 1).map (h.cycleLabel d k) =
      cycleIds d k (phases s v) := by
    rw [h.map_turn,show vertexPhase (Vertex.origin : Vertex I (H ⊕ I)) = .origin from rfl]
    simp [fullturn,back,front,(h.listing s).index_origin]
  induction n with
  | zero => rw [Numbering.arc_zero]; rfl
  | succ n ih =>
    have e := (h.numbering s).concatenate .origin .origin .origin n 1
    simp [Lift.Cycle.Layout.extra,Lift.Cycle.Layout.cross] at e
    rw [← e,List.map_append,ih,one,wordPow_succ]

theorem walk_tail (u : Phase I H) (ne : u ≠ .origin) (n : ℕ) :
    (h.walk s u .origin n).map (fun a => edgeId d k (point h a)) =
      tail (phases s v) (cycleIds d k (phases s v)) (point h u) n := by
  have e := (h.numbering s).concatenate (vertexPhase.symm u) .origin .origin 0 n
  simp [Lift.Cycle.Layout.extra,Lift.Cycle.Layout.cross] at e
  have nz : point h u ≠ (0,0) := fun he => ne (point_inj h he)
  rw [h.walk_map,show vertexPhase.symm (Phase.origin : Phase I H) = .origin from rfl,
    ← e,List.map_append,h.origin_power,h.map_exit,Equiv.apply_symm_apply,exit,ite_eq_right nz]
  rfl

theorem walk_front (u : Phase I H) (n : ℕ) :
    (h.walk s .origin u n).map (fun a => edgeId d k (point h a)) =
      wordPow (cycleIds d k (phases s v)) n ++
      front (phases s v) (cycleIds d k (phases s v)) (point h u) := by
  have e := (h.numbering s).concatenate .origin .origin (vertexPhase.symm u) n 0
  simp [Lift.Cycle.Layout.extra,Lift.Cycle.Layout.cross] at e
  rw [h.walk_map,show vertexPhase.symm (Phase.origin : Phase I H) = .origin from rfl,
    ← e,List.map_append,h.origin_power,h.map_shortest,Equiv.apply_symm_apply,
    show vertexPhase (Vertex.origin : Vertex I (H ⊕ I)) = .origin from rfl]
  simp [arc,(h.listing s).index_origin]

def corePath (u r : Phase I H) (n : ℕ) : List (Tags A) :=
  (h.walk (zone d) u r n).map Sum.inl

def rimPath (u r : Phase I (Graph.Copy A)) (n : ℕ) : List (Tags A) :=
  (h.outer.walk .outer u r n).map (Sum.inr ∘ Sum.inl)

theorem core_map (u r : Phase I H) (n : ℕ) :
    (h.corePath d u r n).map (sideId d h) =
      (h.walk (zone d) u r n).map (fun a => edgeId d 0 (point h a)) := by
  rw [corePath,List.map_map]; rfl

theorem rim_map (u r : Phase I (Graph.Copy A)) (n : ℕ) :
    (h.rimPath u r n).map (sideId d h) =
      (h.outer.walk .outer u r n).map (fun a => edgeId d 1 (point h.outer a)) := by
  rw [rimPath,List.map_map]; rfl

def fee : Phase I (Graph.Copy A) → ℕ
  | .signal u | .delta u => if u.val.2 then 2 else 1
  | .beta _ | .f _ => d.toNat
  | _ => 0

def transferPath (u : Phase I (Graph.Copy A)) : List (Tags A) :=
  h.rimPath u .origin 0 ++ [.inr (.inr (.inr (.inr (.inr ()))))] ++
    h.corePath d .origin (project (fun x => x.val.1) u) (fee d u)

theorem transfer_map (u : Phase I (Graph.Copy A)) :
    (h.transferPath d u).map (sideId d h) = transfer d v (point h.outer u) := by
  have lag' : lag d (point h.outer u) = fee d u := by rw [lag_eq]; cases u <;> rfl
  rw [transferPath,List.map_append,List.map_append,h.rim_map,h.core_map,h.outer.walk_exit,
    h.walk_front,transfer,projection h,lag',enter,List.append_assoc _ (wordPow _ _)]
  rfl

end Represents
open Represents

/-- The six families of paths prescribed locally. -/
structure LocalSupport (d : Bool) (h : Represents A v) (X : Set (List (Tags A))) : Prop where
  outer : ∀ r, h.rimPath r r 1 ∈ X
  inner : ∀ r, Rigid r → h.corePath d r r 1 ∈ X
  signal : ∀ g, A.rigid g → h.corePath d (.signal g) (.signal g) 1 ∈ X
  enter : ∀ k i r, On (Graph.exposed A) k i r →
    (.inr (.inr (.inl (k,i)))) :: h.rimPath (Graph.start k i) r 0 ∈ X
  probe : ∀ D r, Probe (Graph.inc A) D → r ∈ D →
    h.corePath d r .origin 0 ++ [.inr (.inr (.inr (.inl D)))] ∈ X
  outerProbe : ∀ D r, Probe (Graph.exposed A) D → r ∈ D →
    h.rimPath r .origin 0 ++ [.inr (.inr (.inr (.inr (.inl D))))] ∈ X
  transfer : ∀ r, h.transferPath d r ∈ X

theorem LocalSupport.covers {d : Bool} {h : Represents A v} {X : Set (List (Tags A))}
    (support : LocalSupport d h X) {p : List ℕ} (hp : p ∈ localPaths d v) :
    ∃ a ∈ X, List.map (sideId d h) a = p := by
  simp only [localPaths,half,List.mem_append,List.mem_map] at hp
  rcases hp with (((((⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)|⟨t,ht,rfl⟩)|hip)|hop)|⟨t,ht,rfl⟩)
  · obtain ⟨r,rfl⟩ := (mem_phases h.outer _ _).mp ht
    exact ⟨_,support.outer r,(h.rim_map d r r 1).trans (h.outer.walk_turn .outer d 1 r)⟩
  · rcases (mem_rigid h _).mp ht with ⟨r,rig,rfl⟩|⟨g,rig,rfl⟩
    · exact ⟨_,support.inner r rig,(h.core_map d r r 1).trans (h.walk_turn _ _ _ r)⟩
    · exact ⟨_,support.signal g rig,(h.core_map d _ _ 1).trans (h.walk_turn _ _ _ _)⟩
  · obtain ⟨k,i,r,on',rfl⟩ := (mem_entries h.outer _).mp ht
    rw [outer_relation] at on'
    refine ⟨_,support.enter k i r on',?_⟩
    rw [List.map_cons,h.rim_map,h.outer.walk_shortest]
    rfl
  · obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hip
    obtain ⟨D,hD,rfl⟩ := (mem_probes h (zone d) t).mp ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    obtain ⟨r,hr,rfl⟩ := (mem_probe h (zone d) D a).mp ha
    refine ⟨_,support.probe D r hD hr,?_⟩
    rw [List.map_append,h.core_map,h.walk_exit]
    rfl
  · obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hop
    obtain ⟨D,hD,rfl⟩ := (mem_probes h.outer .outer t).mp ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    obtain ⟨r,hr,rfl⟩ := (mem_probe h.outer .outer D a).mp ha
    rw [outer_relation] at hD
    refine ⟨_,support.outerProbe D r hD hr,?_⟩
    rw [List.map_append,h.rim_map,h.outer.walk_exit]
    rfl
  · obtain ⟨r,rfl⟩ := (mem_phases h.outer _ _).mp ht
    exact ⟨_,support.transfer r,h.transfer_map d r⟩

variable (L : Represents A v) (R : Represents B w)

def centralPath (r : Phase I H) (d : ℕ) (s : Phase J G) : List (Alphabet A B) :=
  (L.corePath true r .origin d).map Sum.inl ++ [.inr (.inr ())] ++
    ((R.corePath false s .origin 0).map (Sum.inr ∘ Sum.inl)).reverse

theorem central_map (r : Phase I H) (d : ℕ) (s : Phase J G)
    (nr : r ≠ .origin) (ns : s ≠ .origin) :
    (centralPath L R r d s).map (alphabetId L R) =
      contact (inner true v) (core true v) (inner false w) (core false w)
        (point L r) d (point R s) 0 [0] := by
  simp only [centralPath,List.map_append,List.map_reverse,List.map_map]
  change (L.corePath true r .origin d).map (sideId true L) ++ [0] ++
    ((R.corePath false s .origin 0).map (sideId false R)).reverse = _
  rw [L.core_map,R.core_map,L.walk_tail _ _ _ _ nr,R.walk_tail _ _ _ _ ns]
  rfl

structure Generators (pins : H → G → Prop) (X : Set (List (Alphabet A B))) : Prop where
  left : LocalSupport true L {u | u.map Sum.inl ∈ X}
  right : LocalSupport false R {u | (u.map (Sum.inr ∘ Sum.inl)).reverse ∈ X}
  contact : ∀ i j r d s, Contact i j r d s → centralPath L R r d s ∈ X
  pin : ∀ h g, pins h g → centralPath L R (.signal h) 0 (.signal g) ∈ X

theorem Generators.covers {p : H → G → Prop} {ps : PinList}
    (hp : Describes L R p ps) {X : Set (List (Alphabet A B))} (h : Generators L R p X)
    {t : List ℕ} (ht : t ∈ both (localPaths true v) (localPaths false w) (middle v w ps)) :
    ∃ a ∈ X, List.map (alphabetId L R) a = t := by
  simp only [both,List.mem_append,middle,List.mem_map] at ht
  rcases ht with (hl|⟨a,ha,rfl⟩)|⟨b,hb,rfl⟩
  · obtain ⟨a,hx,rfl⟩ := h.left.covers hl
    exact ⟨a.map Sum.inl,hx,by rw [List.map_map]; rfl⟩
  · obtain ⟨a,hx,rfl⟩ := h.right.covers ha
    exact ⟨(a.map (Sum.inr ∘ Sum.inl)).reverse,hx,by rw [List.map_reverse,List.map_map]; rfl⟩
  · rcases (crosses hp _).mp hb with ⟨i,j,r,d,s,hc,rfl⟩ | ⟨a,b,he,rfl⟩
    · exact ⟨_,h.contact i j r d s hc,central_map L R r d s
        (by cases hc <;> simp) (by cases hc <;> simp)⟩
    · exact ⟨_,h.pin a b he,central_map L R (.signal a) 0 (.signal b) (by simp) (by simp)⟩

end CodeCompletion.GraphCode
