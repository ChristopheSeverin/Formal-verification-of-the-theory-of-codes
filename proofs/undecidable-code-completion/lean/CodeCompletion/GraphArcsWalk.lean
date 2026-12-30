module

public import CodeCompletion.GraphArcsOrder
public import CodeCompletion.GraphArcsNames

/-! # Mapping the numbered cycle walks to the compiler's edge names

A walk splits at the origin into ordinary list intervals. The calculation
gives both the zero-turn arc and the nonempty turn at a phase.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Grid.Replicate Grid.Replicate.Blocks Lift.Cycle ThreeWordCodes

variable {I S H : Type}

/-- The letter at each position names precisely its source. -/
structure Names {l : Lift.Cycle.Layout I S} (B : Numbering l) (es : List ℕ)
    (label : Vertex I S → ℕ) : Prop where
  len : es.length = B.N
  get : ∀ u, es[l.pos u]'(len.symm ▸ B.bound u) = label u

namespace Names
variable {l : Lift.Cycle.Layout I S} {B : Numbering l} {es : List ℕ}
  {label : Vertex I S → ℕ} (h : Names B es label)

include h

theorem interval (u : Vertex I S) (n : ℕ) (bound : l.pos u + n ≤ B.N) :
    (B.walk u n).map label = (es.drop (l.pos u)).take n := by
  induction n generalizing u with
  | zero => simp [Numbering.walk]
  | succ n ih =>
    rw [Numbering.walk,List.map_cons,List.drop_eq_getElem_cons (h.len.symm ▸ B.bound u),
      List.take_succ_cons,h.get]
    cases n with
    | zero => simp [Numbering.walk]
    | succ n =>
      have hn : l.pos (B.next u) = l.pos u + 1 := by
        have eq : l.pos (B.next u) = (l.pos u + 1) % B.N :=
          (B.full _ (Nat.mod_lt (l.pos u + 1) B.pos)).choose_spec
        rw [eq,Nat.mod_eq_of_lt (by omega)]
      rw [ih _ (by omega),hn]

theorem to_end (u : Vertex I S) :
    (B.walk u (B.N - l.pos u)).map label = es.drop (l.pos u) := by
  rw [h.interval _ _ (by have := B.bound u; omega)]
  exact List.take_of_length_le (by rw [List.length_drop,h.len])

theorem from_zero (zero : l.pos .origin = 0) (v : Vertex I S) :
    (B.walk .origin (l.pos v)).map label = es.take (l.pos v) := by
  rw [h.interval _ _ (by rw [zero,Nat.zero_add]; exact (B.bound v).le),zero,List.drop_zero]

/-- At the origin, the suffix is the entire edge list. -/
theorem wrapped (zero : l.pos .origin = 0) (u v : Vertex I S) :
    (B.walk u (l.pos v + B.N - l.pos u)).map label =
      es.drop (l.pos u) ++ es.take (l.pos v) := by
  obtain ⟨len,w,hw⟩ := B.walk_runs u (B.N - l.pos u)
  have he := hw.coord
  rw [len,Nat.add_sub_of_le (B.bound u).le,Nat.mod_self] at he
  have ew : w = .origin := l.inj (he.symm.trans zero.symm)
  subst w
  obtain ⟨len',_,hv⟩ := B.walk_runs .origin (l.pos v)
  have spell := (hw.append hv).spell
  rw [List.length_append,len,len',show B.N - l.pos u + l.pos v =
    l.pos v + B.N - l.pos u by have := B.bound u; omega] at spell
  rw [spell,List.map_append,h.to_end,h.from_zero zero]

theorem one_turn (zero : l.pos .origin = 0) (u : Vertex I S) :
    (B.arc u u 1).map label = es.drop (l.pos u) ++ es.take (l.pos u) := by
  simpa [Numbering.arc,Numbering.dist,Lift.Cycle.Layout.cross] using h.wrapped zero u u

theorem shortest (zero : l.pos .origin = 0) (u v : Vertex I S) :
    (B.arc u v 0).map label =
      if l.pos u ≤ l.pos v then (es.take (l.pos v)).drop (l.pos u)
      else es.drop (l.pos u) ++ es.take (l.pos v) := by
  by_cases le : l.pos u ≤ l.pos v
  · simp only [Numbering.arc,Numbering.dist,Lift.Cycle.Layout.cross,not_lt_of_ge le,
      ite_false,Nat.mul_zero,Nat.add_zero,ite_eq_left le,List.drop_take]
    exact h.interval _ _ (by rw [Nat.add_sub_of_le le]; exact (B.bound v).le)
  · simp only [Numbering.arc,Numbering.dist,Lift.Cycle.Layout.cross,lt_of_not_ge le,
      ite_true,Nat.add_zero,Nat.mul_one,ite_eq_right le]
    exact h.wrapped zero _ _

omit h in
theorem with_turns (B : Numbering l) (u v : Vertex I S) (d : ℕ) :
    B.arc u v d = B.arc u v 0 ++ wordPow (B.arc v v 1) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [wordPow_succ,← List.append_assoc,← ih,B.concatenate]
    simp [Lift.Cycle.Layout.extra,Lift.Cycle.Layout.cross]

end Names

namespace Represents

variable {A : Grid.Axis I H} {v : View} (h : Represents A v) (s : Zone) (d : Bool) (k : ℕ)

def cycleLabel (x : Vertex I (H ⊕ I)) : ℕ :=
  edgeId d k (point h (vertexPhase x))

theorem cycleLabel_inj : Function.Injective (h.cycleLabel d k) := by
  intro x y he
  exact vertexPhase.injective (point_inj h
    (Encodable.encode_injective (identifier_eq.mp he).2.2))

theorem cycle_names :
    Names (h.numbering s) (cycleIds d k (phases s v)) (h.cycleLabel d k) where
  len := List.length_map _
  get u := by
    simp only [cycleIds,List.getElem_map,route]
    rw [List.getElem_idxOf ((h.listing s).index_lt _)]
    rfl

theorem map_turn (x : Vertex I (H ⊕ I)) :
    ((h.numbering s).arc x x 1).map (h.cycleLabel d k) =
      fullturn (phases s v) (cycleIds d k (phases s v)) (point h (vertexPhase x)) :=
  (h.cycle_names s d k).one_turn (h.route_zero s) x

theorem map_shortest (x y : Vertex I (H ⊕ I)) :
    ((h.numbering s).arc x y 0).map (h.cycleLabel d k) =
      arc (phases s v) (cycleIds d k (phases s v)) (point h (vertexPhase x))
        (point h (vertexPhase y)) :=
  (h.cycle_names s d k).shortest (h.route_zero s) x y

theorem map_exit (x : Vertex I (H ⊕ I)) :
    ((h.numbering s).arc x .origin 0).map (h.cycleLabel d k) =
      exit (phases s v) (cycleIds d k (phases s v)) (point h (vertexPhase x)) := by
  by_cases hx : x = .origin
  · subst x
    rw [Numbering.arc_zero]
    rfl
  · have ne : point h (vertexPhase x) ≠ (0,0) :=
      fun he => hx (vertexPhase.injective (point_inj h (show
        point h (vertexPhase x) = point h (vertexPhase .origin) from he)))
    have neq : (phases s v).idxOf (point h (vertexPhase x)) ≠ 0 :=
      fun he => hx ((h.route s).inj (he.trans (h.route_zero s).symm))
    rw [h.map_shortest,exit,ite_eq_right ne,arc]
    change (if _ ≤ (phases s v).idxOf (point h .origin) then _ else
      _ ++ front _ _ (point h .origin)) = _
    simp [front,(h.listing s).index_origin,neq]

/-- Every cycle path, including any number of extra turns, has the
spelling obtained by compiling its shortest arc and its terminal loop. -/
theorem text_walk (x y : Vertex I (H ⊕ I)) (n : ℕ) :
    let T := ((h.listing s).textWheel (cycleIds d k (phases s v)) (List.length_map _)).spelled
    text (((h.numbering s).arc x y n).map (h.cycleLabel d k)) =
      Graph.arc T (vertexPhase x) (vertexPhase y) ++ wordPow (T.atPhase (vertexPhase y)) n := by
  let es := cycleIds d k (phases s v)
  have len : es.length = (phases s v).length := List.length_map _
  have power (w : List (Vertex I (H ⊕ I))) (n : ℕ) :
      (wordPow w n).map (h.cycleLabel d k) = wordPow (w.map (h.cycleLabel d k)) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [wordPow_succ,List.map_append,ih,wordPow_succ]
  rw [Names.with_turns,List.map_append,power,h.map_shortest,h.map_turn,text_append,text_power,
    (h.listing s).text_arc _ len,(h.listing s).text_fullturn _ len]

end Represents

end CodeCompletion.GraphCode
