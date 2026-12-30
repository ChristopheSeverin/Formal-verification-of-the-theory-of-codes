module

public import CodeCompletion.GraphComposition
public import CodeCompletion.GraphArcsText

/-! # The computed paths give exactly the local generators -/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Phase Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View}

structure Separated (A : Grid.Axis I H) : Prop where
  used : ∀ h, ∃ i, Graph.inc A i h
  separated : ∀ i h f, Graph.inc A i h → h ≠ f →
    ∃ j, Graph.inc A j h ∧ A.variant j h = A.variant i h ∧ ¬Graph.inc A j f

theorem normalized_ok (A : Grid.Axis I H) : Separated (normalized A) :=
  ⟨normalized_used A,normalized_separated A⟩

theorem core_length (d : Bool) (v : View) : (core d v).length = (inner d v).length :=
  List.length_map _

theorem rim_length (d : Bool) (v : View) : (rim d v).length = (outer v).length :=
  List.length_map _

variable (d : Bool) (h : Represents A v) (ok : Separated A)

def layout : Graph.Layout A where
  inner := (h.listing (zone d)).textWheel (core d v) (core_length d v)
  outer := (h.outer.listing .outer).textWheel (rim d v) (rim_length d v)
  used := ok.used
  separated := ok.separated
  transferEdge := (gate d).succ
  entryEdge k i := (edgeId d 2 (kind k,h.row i)).succ
  probeEdge D := (probeId d 3 (probe (zone d) h D)).succ
  outerProbeEdge D := (probeId d 4 (probe .outer h.outer D)).succ
  controlDelay := d

theorem outer_relation :
    Graph.inc (outerAxis A) = Graph.exposed A :=
  funext fun i => funext fun r => propext (mem_outerAxis A i r)

theorem text_entry (k : Kind) (i : I) (r : Phase I (Graph.Copy A)) :
    text (entry d v (kind k,h.row i, point h.outer (Graph.start k i), point h.outer r)) =
      (layout d h ok).labels.entry k i ++
        Graph.arc (layout d h ok).outer.spelled (Graph.start k i) r := by
  rw [entry,text_append,text_one]
  exact congrArg (_ ++ ·) ((h.outer.listing .outer).text_arc _ (rim_length d v) _ _)

theorem text_transfer (r : Phase I (Graph.Copy A)) :
    text (transfer d v (point h.outer r)) =
      (layout d h ok).inner.spelled.enter (project (fun a => a.val.1) r)
        ((layout d h ok).delay r)
        (Graph.exitArc (layout d h ok).outer.spelled r ++ (layout d h ok).side.connector) := by
  rw [transfer,projection h]
  have lg : lag d (point h.outer r) = (layout d h ok).delay r := by
    rw [lag_eq]
    cases r <;> rfl
  unfold inner outer
  rw [lg,(h.listing (zone d)).text_enter _ (core_length d v),text_append,
    (h.outer.listing .outer).text_exit _ (rim_length d v),text_one]
  rfl

def Occurs (ps : Paths) (w : List Bool) : Prop := ∃ p ∈ ps, text p = w

theorem occurs_append (ps qs : Paths) (w : List Bool) :
    Occurs (ps ++ qs) w ↔ Occurs ps w ∨ Occurs qs w := by
  simp only [Occurs,List.mem_append,or_and_right,exists_or]

theorem occurs_map {X : Type} (l : List X) (f : X → List ℕ) (w : List Bool) :
    Occurs (l.map f) w ↔ ∃ x ∈ l, text (f x) = w := by
  constructor
  · rintro ⟨_,hp,rfl⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,List.mem_map_of_mem hx,rfl⟩

theorem occurs_probes (s : Zone) (k : ℕ) (es : List ℕ)
    (len : es.length = (phases s v).length) (word : List Bool) :
    Occurs (probePaths d k (phases s v) es (probes s v)) word ↔
      ∃ D r, Probe (Graph.inc A) D ∧ r ∈ D ∧
        Graph.exitArc ((h.listing s).textWheel es len).spelled r ++
          edge false true (probeId d k (probe s h D)).succ = word := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hu
    obtain ⟨D,hD,rfl⟩ := (mem_probes h s p).mp hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    obtain ⟨r,hr,rfl⟩ := (mem_probe h s D a).mp ha
    refine ⟨D,r,hD,hr,?_⟩
    rw [text_append,(h.listing s).text_exit es len,text_one]
  · rintro ⟨D,r,hD,hr,rfl⟩
    have hD' := (mem_probes h s _).mpr ⟨D,hD,rfl⟩
    have hr' := (point_mem_probe h s D r).mpr hr
    refine ⟨_,List.mem_flatMap.mpr ⟨_,hD',List.mem_map_of_mem hr'⟩,?_⟩
    rw [text_append,(h.listing s).text_exit es len,text_one]


theorem local_iff (word : List Bool) :
    Occurs (localPaths d v) word ↔ (layout d h ok).labels.Local word := by
  unfold localPaths half inner outer
  simp only [occurs_append,occurs_map]
  rw [occurs_probes d h _ _ _ (core_length d v),
      occurs_probes d h.outer _ _ _ (rim_length d v),outer_relation]
  constructor
  · rintro (((((⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)|⟨p,hp,rfl⟩)|⟨D,r,hD,hr,rfl⟩)|
      ⟨D,r,hD,hr,rfl⟩)|⟨p,hp,rfl⟩)
    · obtain ⟨r,rfl⟩ := (mem_phases h.outer _ _).mp hp
      rw [(h.outer.listing .outer).text_fullturn _ (rim_length d v)]
      exact .outer_turn r
    · rcases (mem_rigid h _).mp hp with ⟨r,hr,rfl⟩ | ⟨a,ha,rfl⟩
      · rw [(h.listing (zone d)).text_fullturn _ (core_length d v)]
        exact .inner_turn r hr
      · rw [(h.listing (zone d)).text_fullturn _ (core_length d v)]
        exact .signal_turn a ha
    · obtain ⟨k,i,r,hr,rfl⟩ := (mem_entries h.outer p).mp hp
      rw [outer_relation] at hr
      rw [show h.outer.row i = h.row i from rfl, text_entry d h ok]
      exact .enter k i r hr
    · exact .exit_inner D r hD hr
    · exact .exit_outer D r hD hr
    · obtain ⟨r,rfl⟩ := (mem_phases h.outer _ _).mp hp
      rw [text_transfer d h ok]
      exact .transfer r
  · intro hm
    cases hm with
    | outer_turn r =>
      exact .inl (.inl (.inl (.inl (.inl ⟨_,point_mem h.outer .outer r,
        (h.outer.listing .outer).text_fullturn _ (rim_length d v) r⟩))))
    | inner_turn r hr =>
      exact .inl (.inl (.inl (.inl (.inr ⟨_,(mem_rigid h _).mpr (.inl ⟨r,hr,rfl⟩),
        (h.listing (zone d)).text_fullturn _ (core_length d v) r⟩))))
    | signal_turn a ha =>
      exact .inl (.inl (.inl (.inl (.inr ⟨_,(mem_rigid h _).mpr (.inr ⟨a,ha,rfl⟩),
        (h.listing (zone d)).text_fullturn _ (core_length d v) _⟩))))
    | enter k i r hr =>
      have hr' : On (Graph.inc (outerAxis A)) k i r := by rw [outer_relation]; exact hr
      exact .inl (.inl (.inl (.inr ⟨_,(mem_entries h.outer _).mpr ⟨k,i,r,hr',rfl⟩,
        text_entry d h ok k i r⟩)))
    | exit_inner D r hD hr => exact .inl (.inl (.inr ⟨D,r,hD,hr,rfl⟩))
    | exit_outer D r hD hr => exact .inl (.inr ⟨D,r,hD,hr,rfl⟩)
    | transfer r => exact .inr ⟨_,point_mem h.outer .outer r,text_transfer d h ok r⟩

end CodeCompletion.GraphCode
