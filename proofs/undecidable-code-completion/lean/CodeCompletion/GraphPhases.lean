module

public import CodeCompletion.GraphView
public import CodeCompletion.ReplicateOrder
public import CodeCompletion.ClockLayout
public import CodeCompletion.Enumerate

/-!
# Numbered phase tables

A point contains a phase tag and a name from the appropriate field of
the view. Removing repetitions before expanding the blocks fixes a list
order even when the input table contains repeated records.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode
open Reading Phase Grid.Replicate Grid.Replicate.Blocks
open Clock.Post.Effective.Links.Layout

abbrev Point := ℕ × ℕ

variable {I H : Type} {A : Grid.Axis I H} {v : View}

/-- Names in different sorts are separated by distinct tags. -/
def point (h : Represents A v) : Phase I H → Point
  | origin => (0,0)
  | signal t => (1,h.sig t)
  | delta t => (2,h.sig t)
  | m i => (3,h.row i)
  | a i => (4,h.row i)
  | beta i => (5,h.row i)
  | f i => (6,h.row i)
  | c i => (7,h.row i)
  | z i => (8,h.row i)
  | b i => (9,h.row i)

theorem point_inj (h : Represents A v) : Function.Injective (point h) := by
  intro x y e
  cases x <;> cases y <;> simp [point,h.row_inj.eq_iff,h.sig_inj.eq_iff] at e ⊢ <;> assumption

def block (tags : List ℕ) (n : ℕ) : List Point := tags.map fun t => (t,n)

def phases (side : Zone) (v : View) : List Point :=
  let sig := v.2.1.dedup.flatMap (block [1,2])
  let ctrl := v.1.dedup.flatMap (block [5,6])
  let rows := v.1.dedup.flatMap (block [7,4,8,9,3])
  (0,0) :: match side with
    | .left => sig ++ ctrl ++ rows
    | .right => sig ++ rows ++ ctrl
    | .outer => rows ++ sig ++ ctrl

theorem block_prim (tags : List ℕ) : Primrec (block tags) :=
  Primrec.list_map (.const tags) (Primrec.snd.pair .fst).to₂

theorem phases_prim (side : Zone) : Primrec (phases side) := by
  have sig : Primrec (fun v : View => v.2.1.dedup.flatMap (block [1,2])) :=
    Primrec.list_flatMap (dedup_prim.comp (Primrec.fst.comp .snd))
      ((block_prim _).comp .snd).to₂
  have ctrl : Primrec (fun v : View => v.1.dedup.flatMap (block [5,6])) :=
    Primrec.list_flatMap (dedup_prim.comp .fst) ((block_prim _).comp .snd).to₂
  have rows : Primrec (fun v : View => v.1.dedup.flatMap (block [7,4,8,9,3])) :=
    Primrec.list_flatMap (dedup_prim.comp .fst) ((block_prim _).comp .snd).to₂
  cases side with
  | left =>
    exact Primrec.list_cons.comp (.const (0,0))
      (Primrec.list_append.comp (Primrec.list_append.comp sig ctrl) rows)
  | right =>
    exact Primrec.list_cons.comp (.const (0,0))
      (Primrec.list_append.comp (Primrec.list_append.comp sig rows) ctrl)
  | outer =>
    exact Primrec.list_cons.comp (.const (0,0))
      (Primrec.list_append.comp (Primrec.list_append.comp rows sig) ctrl)

private theorem list_names {X : Type} {name : X → ℕ} (inj : Function.Injective name)
    {l : List ℕ} (h : ∀ n, n ∈ l ↔ ∃ x, name x = n) :
    ∃ r : List X, r.Nodup ∧ (∀ x, x ∈ r) ∧ r.map name = l.dedup := by
  have lift (t : List ℕ) (ht : ∀ n ∈ t, ∃ x, name x = n) : ∃ r : List X, r.map name = t := by
    induction t with
    | nil => exact ⟨[],rfl⟩
    | cons a t ih =>
      obtain ⟨x,rfl⟩ := ht a (by simp)
      obtain ⟨r,er⟩ := ih (fun n hn => ht n (List.mem_cons_of_mem _ hn))
      exact ⟨x::r,by simp [er]⟩
  obtain ⟨r,er⟩ := lift l.dedup (fun n hn => (h n).mp (List.mem_dedup.mp hn))
  refine ⟨r,List.Nodup.of_map name (er.symm ▸ List.nodup_dedup _),?_,er⟩
  intro x
  rw [← List.mem_map_of_injective inj,er,List.mem_dedup,h]
  exact ⟨x,rfl⟩

/-- The order on the names lifts to a single order on each typed family
valid for all three allowed arrangements. -/
theorem phases_eq (h : Represents A v) :
    ∃ (l : List I) (r : List H), l.Nodup ∧ r.Nodup ∧ (∀ i, i ∈ l) ∧ (∀ t, t ∈ r) ∧
      ∀ s, phases s v = (Blocks.phases s l r).map (point h) := by
  obtain ⟨l,hl,el,ml⟩ := list_names h.row_inj h.rows
  obtain ⟨r,hr,er,mr⟩ := list_names h.sig_inj h.signals
  refine ⟨l,r,hl,hr,el,er,?_⟩
  intro s
  cases s <;> simp only [phases,← ml,← mr,Blocks.phases,List.map_cons,List.map_append,
    List.map_flatMap,List.flatMap_map] <;> rfl

theorem phases_nodup (h : Represents A v) (s : Zone) : (phases s v).Nodup := by
  obtain ⟨l,r,hl,hr,_,_,e⟩ := phases_eq h
  rw [e]
  exact List.Nodup.map (point_inj h) (Blocks.nodup s hl hr)

theorem point_mem (h : Represents A v) (s : Zone) (r : Phase I H) :
    point h r ∈ phases s v := by
  obtain ⟨l,t,_,_,hl,ht,e⟩ := phases_eq h
  rw [e]
  apply List.mem_map_of_mem
  cases s <;> cases r <;>
    simp [Blocks.phases,List.mem_flatMap,signals,controls,five,hl,ht]

theorem mem_phases (h : Represents A v) (s : Zone) (p : Point) :
    p ∈ phases s v ↔ ∃ r, point h r = p := by
  constructor
  · obtain ⟨l,t,_,_,_,_,e⟩ := phases_eq h
    rw [e]
    rintro hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨r,rfl⟩
  · rintro ⟨r,rfl⟩
    exact point_mem h s r

end CodeCompletion.GraphCode
