module

public import CodeCompletion.GraphNetworkValidityLocal

/-! # The endpoint classes of every local defect

Work in local direction until the last step. Reversal exchanges the
factors, reverses their words and swaps their initial and final places.
Probe exits are allowed only at the end of the second factor.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes Continuation
open Lift (LocalP LocalQ Place Labels rk tk mirror)
open Lift.Cycle.Numbering (Column left_defect right_defect)
open scoped Classical

variable {I H : Type} {A : Grid.Axis I H} {v : View} {n : ℕ}
    {L : Represents A v} {d : Bool}

def located (d : Bool) (x : Lift.Phase) := if d then Place.left x else Place.right x

def initial (L : Represents A v) (d : Bool) (a : Tags A) :=
  if d then (Defects.endpointsOnSide d L a).1 else (Defects.endpointsOnSide d L a).2

def finalPlace (L : Represents A v) (d : Bool) (a : Tags A) :=
  if d then (Defects.endpointsOnSide d L a).2 else (Defects.endpointsOnSide d L a).1

def classP (L : Represents A v) (d : Bool) (a i : Tags A) : Prop :=
  ∃ u t, initial L d a = located d u ∧ finalPlace L d i = located d t ∧ LocalP u t

def classQ (L : Represents A v) (d : Bool) (a i : Tags A) : Prop :=
  ∃ u, initial L d a = located d u ∧
    ((∃ t, finalPlace L d i = located d t ∧ LocalQ u t) ∨
      finalPlace L d i = if d then Place.sink else Place.source)

private theorem inner_initial (u : Node I H) :
    initial L d (coreLetter u) = located d u.phase := by
  cases d <;> simp [initial,Defects.endpointsOnSide,coreLetter,located]

private theorem inner_final (u : Node I H) :
    finalPlace L d (coreLetter u) = located d ((L.numbering (zone d)).next u).phase := by
  cases d <;> simp [finalPlace,Defects.endpointsOnSide,coreLetter,located]

private theorem outer_initial (u : Node I (Graph.Copy A)) :
    initial L d (rimLetter u) = located d u.phase := by
  cases d <;> simp [initial,Defects.endpointsOnSide,rimLetter,located]

private theorem outer_final (u : Node I (Graph.Copy A)) :
    finalPlace L d (rimLetter u) = located d ((L.outer.numbering .outer).next u).phase := by
  cases d <;> simp [finalPlace,Defects.endpointsOnSide,rimLetter,located]

section

open Lift.Cycle (Layout Numbering Orders)
variable {S : Type} {l : Layout I (S ⊕ I)} {B : Numbering l} {o : Orders I (S ⊕ I)}
    {x : Word (Node I S)} {a i : Tags A} {w : Word (Tags A)}

private theorem from_cycleP {f : Node I S → Tags A}
    (mem : x ∈ B.language (Numbering.left o)) (eq : x.map f = w ++ [a])
    (loss : w ∉ List.map f '' B.language (Numbering.left o))
    (hd : (w ++ [a]).head? = some i)
    (start : ∀ u, initial L d (f u) = located d u.phase)
    (stop : ∀ u, finalPlace L d (f u) = located d (B.next u).phase) :
    classP L d i a := by
  rw [← eq,List.head?_map] at hd
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨y,z,rfl,rfl,ez⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨b,rfl,rfl⟩ := List.map_eq_singleton_iff.mp ez
  exact ⟨_,_,start j,stop b,left_defect mem (fun h => loss ⟨_,h,rfl⟩) hj⟩

private theorem from_cycleQ {f : Node I S → Tags A}
    (mem : x ∈ B.language (Numbering.right o)) (eq : x.map f = a :: w)
    (loss : w ∉ List.map f '' B.language (Numbering.right o))
    (last : (a :: w).getLast? = some i)
    (start : ∀ u, initial L d (f u) = located d u.phase)
    (stop : ∀ u, finalPlace L d (f u) = located d (B.next u).phase) :
    classQ L d a i := by
  rw [← eq,List.getLast?_map] at last
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp last
  obtain ⟨b,y,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp eq
  exact ⟨_,start b,.inl ⟨_,stop j,right_defect mem (fun h => loss ⟨_,h,rfl⟩) hj⟩⟩

end


variable {x : Word (Node I (Graph.Copy A))} {y : Word (Node I H)}
    {u : Node I (Graph.Copy A)} {t : Node I H} {a i : Tags A}

theorem gate_places (pre : (L.outer.numbering .outer).Runs u x .origin)
    (post : (L.numbering (zone d)).Runs .origin y t)
    (hd : (gateAt A x y).head? = some a) (last : (gateAt A x y).getLast? = some i) :
    initial L d a = located d u.phase ∧ finalPlace L d i = located d t.phase := by
  constructor
  · cases pre with
    | nil =>
      have e : transferTag A = a := Option.some.inj hd
      subst a
      cases d <;> rfl
    | cons _ =>
      have e : rimLetter u = a := Option.some.inj hd
      subst a
      exact outer_initial _
  · change (markOut A x ++ transferTag A :: markIn A y).getLast? = _ at last
    cases y using List.reverseRecOn with
    | nil =>
      cases post
      simp only [markIn,List.map_nil,List.getLast?_append,List.getLast?_singleton] at last
      have e : transferTag A = i := Option.some.inj last
      subst i
      cases d <;> rfl
    | append_singleton ys b =>
      rw [markIn,List.map_append,List.map_singleton,← List.cons_append,← List.append_assoc] at last
      have e : coreLetter b = i := by
        simpa only [List.getLast?_append,List.getLast?_singleton,Option.or,Option.some.injEq] using last
      subst i
      rw [post.last (i := b) (by simp)]
      exact inner_final _

private theorem from_probe {w : Word (Tags A)} {e : Tags A}
    (eq : w ++ [e] = a :: (w ++ [e]).tail)
    (last : (w ++ [e]).getLast? = some i)
    (stop : finalPlace L d e = if d then Place.sink else Place.source)
    (start : ∀ b ∈ w ++ [e], ∃ u, initial L d b = located d u) : classQ L d a i := by
  obtain ⟨u,hu⟩ := start a (by rw [eq]; exact .head _)
  have he : e = i := by simpa using last
  subst i
  exact ⟨u,hu,.inr stop⟩

private theorem from_probeIn {D : Set (Phase I H)} {w : Word (Tags A)}
    (eq : markIn A y ++ [innerExit A D] = a :: w) (last : (a :: w).getLast? = some i) :
    classQ L d a i := by
  rw [← eq] at last
  refine from_probe (by rw [eq]; rfl) last (by cases d <;> rfl) ?_
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact ⟨_,inner_initial c⟩
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨.origin,by cases d <;> rfl⟩

private theorem from_probeOut {D : Set (Phase I (Graph.Copy A))} {w : Word (Tags A)}
    (eq : markOut A x ++ [outerExit A D] = a :: w) (last : (a :: w).getLast? = some i) :
    classQ L d a i := by
  rw [← eq] at last
  refine from_probe (by rw [eq]; rfl) last (by cases d <;> rfl) ?_
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact ⟨_,outer_initial c⟩
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨.origin,by cases d <;> rfl⟩


variable [Fintype (Node I (Graph.Copy A))] [Fintype (Column (outerOrders A))]
    {hn : 2 ≤ n} {hl : RigidFirst A} {w : Word (Tags A)}

theorem local_classP (mem : w ++ [a] ∈ localPart L d hn hl true)
    (loss : w ∉ localPart L d hn hl true) (hd : (w ++ [a]).head? = some i) :
    classP L d i a := by
  have M := identity_projection L d hn hl
  have keep := mem
  rcases mem with ((((⟨x,hx,eq⟩|⟨x,hx,eq⟩)|g)|⟨h,_⟩)|⟨h,_⟩)
  · exact from_cycleP hx eq (fun h => loss (.inl (.inl (.inl (.inl h))))) hd
      inner_initial inner_final
  · exact from_cycleP hx eq (fun h => loss (.inl (.inl (.inl (.inr h))))) hd
      outer_initial outer_final
  · obtain ⟨x,y,u,t,pre,post,eq⟩ := gate_runs L d hn hl g
    have last : (w ++ [a]).getLast? = some a := by simp
    rw [← eq] at hd last keep
    obtain ⟨hi,ha⟩ := gate_places pre post hd last
    refine ⟨_,_,hi,ha,left_class M.transfer M.side pre post keep ?_⟩
    change (gateAt A x y).dropLast ∉ _
    simpa [eq] using loss
  · cases h
  · cases h

theorem local_classQ (mem : a :: w ∈ localPart L d hn hl false)
    (loss : w ∉ localPart L d hn hl false) (last : (a :: w).getLast? = some i) :
    classQ L d a i := by
  have M := identity_projection L d hn hl
  have keep := mem
  rcases mem with ((((⟨x,hx,eq⟩|⟨x,hx,eq⟩)|g)|⟨_,D,_,_,_,eq⟩)|⟨_,D,_,_,_,eq⟩)
  · exact from_cycleQ hx eq (fun h => loss (.inl (.inl (.inl (.inl h))))) last
      inner_initial inner_final
  · exact from_cycleQ hx eq (fun h => loss (.inl (.inl (.inl (.inr h))))) last
      outer_initial outer_final
  · obtain ⟨x,y,u,t,pre,post,eq⟩ := gate_runs L d hn hl g
    have hd : (a :: w).head? = some a := rfl
    rw [← eq] at hd last keep
    obtain ⟨ha,hi⟩ := gate_places pre post hd last
    exact ⟨_,ha,.inl ⟨_,hi,right_class M.transfer pre post keep⟩⟩
  · exact from_probeIn eq last
  · exact from_probeOut eq last


variable (L hn hl)

theorem local_forward :
    Labels (localPart L true hn hl true) (localPart L true hn hl false)
      (rk ∘ Prod.fst ∘ Defects.endpointsOnSide true L)
      (tk ∘ Prod.snd ∘ Defects.endpointsOnSide true L) := by
  apply Lift.labels_of_classes (initial L true) (finalPlace L true)
  · intro w e j mem loss hd
    obtain ⟨_,_,hj,he,c⟩ := local_classP mem loss hd
    rw [hj,he]
    exact .localLeft c
  · intro w e j mem loss last
    obtain ⟨_,he,h⟩ := local_classQ mem loss last
    rw [he]
    rcases h with ⟨_,hj,c⟩ | hj
    · rw [hj]
      exact .localLeft c
    · rw [hj]
      exact .probe

theorem local_backward :
    Labels (mirror (localPart L false hn hl false)) (mirror (localPart L false hn hl true))
      (rk ∘ Prod.fst ∘ Defects.endpointsOnSide false L)
      (tk ∘ Prod.snd ∘ Defects.endpointsOnSide false L) := by
  apply Lift.labels_of_classes (finalPlace L false) (initial L false)
  · intro w e j mem loss hd
    have q : e :: w.reverse ∈ localPart L false hn hl false := by simpa [mirror] using mem
    have last : (e :: w.reverse).getLast? = some j := by
      rw [← show (w ++ [e]).reverse = e :: w.reverse by simp,List.getLast?_reverse]
      exact hd
    obtain ⟨_,he,h⟩ := local_classQ q loss last
    rw [he]
    rcases h with ⟨_,hj,c⟩ | hj
    · rw [hj]
      exact .localRight c
    · rw [hj]
      exact .probe
  · intro w e j mem loss last
    have p : w.reverse ++ [e] ∈ localPart L false hn hl true := by simpa [mirror] using mem
    have hd : (w.reverse ++ [e]).head? = some j := by
      rw [← show (e :: w).reverse = w.reverse ++ [e] by simp,List.head?_reverse]
      exact last
    obtain ⟨_,_,hj,he,c⟩ := local_classP p loss hd
    rw [hj,he]
    exact .localRight c

end CodeCompletion.GraphCode.Network
