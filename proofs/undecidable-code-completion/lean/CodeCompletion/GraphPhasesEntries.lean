module

public import CodeCompletion.GraphPhases

/-!
# Numbered entry rows and rigidity

The table of supports lists the start vertex along with all the destinations.
Flattening it enumerates the prescribed entry arcs, with the same external
letter used for every destination in one row.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode
open Reading Phase Kind Reading.Graph
open Clock.Post.Effective.Links.Layout

variable {I H : Type} {A : Grid.Axis I H} {v : View}

def kind : Kind → ℕ
  | ordinary => 0
  | triple => 1
  | complement => 2
  | auxiliary => 3

theorem kind_inj : Function.Injective kind := by
  intro x y e
  cases x <;> cases y <;> simp [kind] at e ⊢

def firstTag : Kind → ℕ
  | ordinary => 3
  | triple => 9
  | complement => 7
  | auxiliary => 5

theorem point_start (h : Represents A v) (k : Kind) (i : I) :
    point h (start k i) = (firstTag k,h.row i) := by cases k <;> rfl

def links (v : View) (n : ℕ) : List Point :=
  (v.2.2.1.filter fun t => decide (t.1 = n)).map fun t => (1,t.2.1)

def support (k : Kind) (v : View) (n : ℕ) : List Point :=
  match k with
  | ordinary => block [3,4,5] n ++ links v n
  | triple => block [3,9,8] n
  | complement => block [7,4] n
  | auxiliary => block [5,6] n

abbrev Support := ℕ × ℕ × Point × List Point
abbrev Entry := ℕ × ℕ × Point × Point

def record (k : Kind) (v : View) (n : ℕ) : Support :=
  (kind k,n,(firstTag k,n),support k v n)

def supports (v : View) : List Support :=
  v.1.flatMap fun n =>
    [record ordinary v n,record triple v n,record complement v n,record auxiliary v n]

def entries (v : View) : List Entry :=
  (supports v).flatMap fun t => t.2.2.2.map fun p => (t.1,t.2.1,t.2.2.1,p)

def rigid (v : View) : List Point :=
  (v.1.flatMap (block [4,5,6,7,8])) ++ v.2.2.2.map fun n => (1,n)

theorem links_prim : Primrec₂ links := by
  have test : PrimrecRel (fun p : ℕ × ℕ × Bool => fun n : ℕ => p.1 = n) :=
    Primrec.eq.comp (Primrec.fst.comp .fst) .snd
  have ed : Primrec (fun v : View => v.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  exact Primrec.list_map (test.listFilter.comp (ed.comp .fst) .snd)
    ((Primrec.const 1).pair (Primrec.fst.comp (Primrec.snd.comp .snd))).to₂

theorem support_prim (k : Kind) : Primrec₂ (support k) := by
  cases k with
  | ordinary => exact Primrec.list_append.comp ((block_prim _).comp .snd) links_prim
  | triple | complement | auxiliary => exact (block_prim _).comp .snd

theorem record_prim (k : Kind) : Primrec₂ (record k) :=
  (Primrec.const (kind k)).pair
    (Primrec.snd.pair (((Primrec.const (firstTag k)).pair .snd).pair (support_prim k)))

theorem supports_prim : Primrec supports :=
  Primrec.list_flatMap .fst
    (Primrec.list_cons.comp (record_prim ordinary)
      (Primrec.list_cons.comp (record_prim triple)
        (Primrec.list_cons.comp (record_prim complement)
          (Primrec.list_cons.comp (record_prim auxiliary) (.const []))))).to₂

theorem entries_prim : Primrec entries := by
  have f : Primrec (fun t : Support => t.2.2.2.map fun p => (t.1,t.2.1,t.2.2.1,p)) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp .snd))
      ((Primrec.fst.comp .fst).pair
        ((Primrec.fst.comp (Primrec.snd.comp .fst)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .fst))).pair .snd))).to₂
  exact Primrec.list_flatMap supports_prim (f.comp .snd).to₂

theorem rigid_prim : Primrec rigid :=
  Primrec.list_append.comp
    (Primrec.list_flatMap .fst ((block_prim _).comp .snd).to₂)
    (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp .snd))
      ((Primrec.const 1).pair .snd).to₂)

theorem mem_links (h : Represents A v) (i : I) (p : Point) :
    p ∈ links v (h.row i) ↔ ∃ t, inc A i t ∧ point h (signal t) = p := by
  constructor
  · intro hp
    obtain ⟨t,ht,ep⟩ := List.mem_map.mp hp
    obtain ⟨ht,hi⟩ := List.mem_filter.mp ht
    obtain ⟨j,g,hg,rfl⟩ := (h.inc t).mp ht
    obtain rfl := h.row_inj (show h.row j = h.row i from of_decide_eq_true hi)
    exact ⟨g,hg,ep⟩
  · rintro ⟨g,hg,rfl⟩
    exact List.mem_map.mpr ⟨(h.row i,h.sig g,A.variant i g),
      List.mem_filter.mpr ⟨(h.inc _).mpr ⟨i,g,hg,rfl⟩,by simp⟩,rfl⟩

theorem mem_support (h : Represents A v) (k : Kind) (i : I) (p : Point) :
    p ∈ support k v (h.row i) ↔ ∃ r, On (inc A) k i r ∧ point h r = p := by
  cases k <;>
    simp [support,block,mem_links h,On,or_and_right,exists_or,
      and_assoc,← exists_and_right,point,eq_comm]

theorem mem_supports (h : Represents A v) (t : Support) :
    t ∈ supports v ↔ ∃ k i, record k v (h.row i) = t := by
  constructor
  · intro ht
    obtain ⟨n,hn,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i,rfl⟩ := (h.rows _).mp hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with e|e|e|e
    · exact ⟨ordinary,i,e.symm⟩
    · exact ⟨triple,i,e.symm⟩
    · exact ⟨complement,i,e.symm⟩
    · exact ⟨auxiliary,i,e.symm⟩
  · rintro ⟨k,i,rfl⟩
    refine List.mem_flatMap.mpr ⟨h.row i,(h.rows _).mpr ⟨i,rfl⟩,?_⟩
    cases k <;> simp

theorem mem_entries (h : Represents A v) (e : Entry) :
    e ∈ entries v ↔ ∃ k i r, On (inc A) k i r ∧
      (kind k,h.row i,point h (start k i),point h r) = e := by
  constructor
  · intro he
    obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp he
    obtain ⟨k,i,rfl⟩ := (mem_supports h t).mp ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨r,hr,rfl⟩ := (mem_support h k i p).mp hp
    exact ⟨k,i,r,hr,by rw [point_start];rfl⟩
  · rintro ⟨k,i,r,hr,rfl⟩
    refine List.mem_flatMap.mpr ⟨_,(mem_supports h _).mpr ⟨k,i,rfl⟩,?_⟩
    exact List.mem_map.mpr ⟨point h r,(mem_support h k i _).mpr ⟨r,hr,rfl⟩,
      by rw [point_start];rfl⟩

theorem mem_rigid (h : Represents A v) (p : Point) :
    p ∈ rigid v ↔ (∃ r, Rigid r ∧ point h r = p) ∨
      ∃ g, A.rigid g ∧ point h (signal g) = p := by
  rw [rigid,List.mem_append]
  apply or_congr
  · constructor
    · intro hp
      obtain ⟨n,hn,hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨i,rfl⟩ := (h.rows _).mp hn
      simp only [block,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl
      · exact ⟨a i,trivial,rfl⟩
      · exact ⟨beta i,trivial,rfl⟩
      · exact ⟨f i,trivial,rfl⟩
      · exact ⟨c i,trivial,rfl⟩
      · exact ⟨z i,trivial,rfl⟩
    · rintro ⟨r,hr,rfl⟩
      have hi (i : I) : h.row i ∈ v.1 := (h.rows _).mpr ⟨i,rfl⟩
      cases r <;> simp [Rigid] at hr <;>
        rename_i i <;> exact List.mem_flatMap.mpr ⟨_,hi i,by simp [point,block]⟩
  · constructor
    · intro hp
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hp
      obtain ⟨g,hg,rfl⟩ := (h.rigid _).mp hn
      exact ⟨g,hg,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      exact List.mem_map.mpr ⟨_,(h.rigid _).mpr ⟨g,hg,rfl⟩,rfl⟩

end CodeCompletion.GraphCode
