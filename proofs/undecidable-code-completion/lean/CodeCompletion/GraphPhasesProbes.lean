module

public import CodeCompletion.GraphPhasesEntries

/-!
# Effective enumeration of separating probes

A probe is a subset of a cycle meeting each of its supports exactly once.
Testing sublists of the ordered cycle gives one canonical name per probe.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode
open Classical
open Reading Phase Reading.Graph Grid.Replicate Grid.Replicate.Blocks
open Clock.Post.Effective.Links.Layout

variable {I H : Type} {A : Grid.Axis I H} {v : View}

/-- One point of the candidate list meets this support. -/
def Hits (r d : List Point) : Prop := ∃! p, p ∈ r ∧ p ∈ d

def Valid (d : List Point) (v : View) : Prop :=
  (0,0) ∈ d ∧ (∀ t ∈ v.2.1, Hits [(1,t),(2,t)] d) ∧
  ∀ r ∈ supports v, Hits r.2.2.2 d


def probes (s : Zone) (v : View) : List (List Point) :=
  (phases s v).sublists'.filter fun d => decide (Valid d v)

theorem hits_prim : PrimrecRel Hits := by
  have cmp : PrimrecRel (fun y : Point => fun t : Point × List Point =>
      y ∉ t.2 ∨ y = t.1) :=
    (member_prim.not.comp .fst (Primrec.snd.comp .snd)).or
      (Primrec.eq.comp .fst (Primrec.fst.comp .snd))
  have ok : PrimrecRel (fun x : Point => fun t : List Point × List Point =>
      x ∈ t.2 ∧ ∀ y ∈ t.1, y ∉ t.2 ∨ y = x) :=
    (member_prim.comp .fst (Primrec.snd.comp .snd)).and
      (cmp.forall_mem_list.comp (Primrec.fst.comp .snd)
        (Primrec.fst.pair (Primrec.snd.comp .snd)))
  apply (ok.exists_mem_list.comp Primrec.fst Primrec.id).of_eq
  rintro ⟨r,d⟩
  change (∃ x ∈ r, x ∈ d ∧ ∀ y ∈ r, y ∉ d ∨ y = x) ↔ Hits r d
  constructor
  · rintro ⟨x,hx,hd,hu⟩
    exact ⟨x,⟨hx,hd⟩,fun y hy => (hu y hy.1).resolve_left (not_not.mpr hy.2)⟩
  · rintro ⟨x,⟨hx,hd⟩,hu⟩
    exact ⟨x,hx,hd,fun y hy => or_iff_not_imp_left.mpr fun h => hu y ⟨hy,not_not.mp h⟩⟩

theorem valid_prim : PrimrecRel Valid := by
  have pair : PrimrecRel (fun t : ℕ => fun d : List Point => Hits [(1,t),(2,t)] d) :=
    hits_prim.comp (Primrec.list_cons.comp ((Primrec.const 1).pair .fst)
      (Primrec.list_cons.comp ((Primrec.const 2).pair .fst) (.const []))) .snd
  have test : PrimrecRel (fun r : Support => fun d : List Point => Hits r.2.2.2 d) :=
    hits_prim.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .fst))) .snd
  exact (member_prim.comp (.const (0,0)) .fst).and
    ((pair.forall_mem_list.comp (Primrec.fst.comp (Primrec.snd.comp .snd)) .fst).and
      (test.forall_mem_list.comp (supports_prim.comp .snd) .fst))


theorem probes_prim (s : Zone) : Primrec (probes s) :=
  valid_prim.listFilter.comp (Enum.subsets_prim.comp (phases_prim s)) .id

theorem probes_nodup (h : Represents A v) (s : Zone) : (probes s v).Nodup :=
  (List.nodup_sublists'.mpr (phases_nodup h s)).filter _

/-- Interpret the list as a set of typed phases. -/
def decode (h : Represents A v) (d : List Point) : Set (Phase I H) :=
  {r | point h r ∈ d}

/-- Canonical ordered list for a subset of phases. -/

def probe (s : Zone) (h : Represents A v) (D : Set (Phase I H)) : List Point :=
  (phases s v).filter fun p => decide (∃ r ∈ D, point h r = p)

theorem mem_probe (h : Represents A v) (s : Zone) (D : Set (Phase I H)) (p : Point) :
    p ∈ probe s h D ↔ ∃ r ∈ D, point h r = p := by
  rw [probe,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp (by rintro ⟨r,_,rfl⟩; exact point_mem h s r)

theorem point_mem_probe (h : Represents A v) (s : Zone) (D : Set (Phase I H)) (r : Phase I H) :
    point h r ∈ probe s h D ↔ r ∈ D := by
  rw [mem_probe]
  simp [(point_inj h).eq_iff]

theorem decode_probe (h : Represents A v) (s : Zone) (D : Set (Phase I H)) :
    decode h (probe s h D) = D :=
  Set.ext (point_mem_probe h s D)

theorem probe_inj (h : Represents A v) (s : Zone) : Function.Injective (probe s h) :=
  Function.LeftInverse.injective (decode_probe h s)

theorem probe_decode (h : Represents A v) (s : Zone) {d : List Point}
    (hd : d.Sublist (phases s v)) : probe s h (decode h d) = d := by
  classical
  let q := fun p : Point => decide (∃ r ∈ decode h d, point h r = p)
  have incl : ∀ p ∈ d, q p = true := by
    intro p hp
    obtain ⟨r,rfl⟩ := (mem_phases h s p).mp (hd.subset hp)
    exact decide_eq_true ⟨r,hp,rfl⟩
  have sub : d.Sublist (probe s h (decode h d)) := by
    have hs := hd.filter q
    rw [List.filter_eq_self.mpr incl] at hs
    exact hs
  have other : probe s h (decode h d) ⊆ d := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := (mem_probe h s _ p).mp hp
    exact hr
  have nd : (probe s h (decode h d)).Nodup := (phases_nodup h s).filter _
  exact (sub.eq_of_length (le_antisymm sub.length_le (nd.length_le_of_subset other))).symm

private theorem hits_iff (h : Represents A v) {r : List Point} {P : Phase I H → Prop}
    (hr : ∀ p, p ∈ r ↔ ∃ x, P x ∧ point h x = p) (d : List Point) :
    Hits r d ↔ ∃! x, P x ∧ x ∈ decode h d := by
  constructor
  · rintro ⟨p,⟨hp,hd⟩,hu⟩
    obtain ⟨x,hx,rfl⟩ := (hr p).mp hp
    exact ⟨x,⟨hx,hd⟩,fun y hy => point_inj h
      (hu _ ⟨(hr _).mpr ⟨y,hy.1,rfl⟩,hy.2⟩)⟩
  · rintro ⟨x,⟨hx,hd⟩,hu⟩
    refine ⟨point h x,⟨(hr _).mpr ⟨x,hx,rfl⟩,hd⟩,?_⟩
    rintro p ⟨hp,hp'⟩
    obtain ⟨y,hy,rfl⟩ := (hr p).mp hp
    exact congrArg (point h) (hu y ⟨hy,hp'⟩)

theorem valid_iff (h : Represents A v) (d : List Point) :
    Valid d v ↔ Probe (inc A) (decode h d) := by
  have pair (t : H) :
      Hits [(1,h.sig t),(2,h.sig t)] d ↔
      ∃! x, (x = signal t ∨ x = delta t) ∧ x ∈ decode h d :=
    hits_iff h (by intro p; simp [or_and_right,exists_or,point,eq_comm]) d
  constructor
  · rintro ⟨ho,hs,hr⟩
    refine ⟨ho,fun t => (pair t).mp (hs _ ((h.signals _).mpr ⟨t,rfl⟩)),?_⟩
    intro k i
    exact (hits_iff h (mem_support h k i) d).mp
      (hr _ ((mem_supports h _).mpr ⟨k,i,rfl⟩))
  · intro hd
    refine ⟨hd.origin_mem,?_,?_⟩
    · intro n hn
      obtain ⟨t,rfl⟩ := (h.signals n).mp hn
      exact (pair t).mpr (hd.pair t)
    · intro r hr
      obtain ⟨k,i,rfl⟩ := (mem_supports h r).mp hr
      exact (hits_iff h (mem_support h k i) d).mpr (hd.meet k i)

theorem mem_probes (h : Represents A v) (s : Zone) (d : List Point) :
    d ∈ probes s v ↔ ∃ D, Probe (inc A) D ∧ probe s h D = d := by
  rw [probes,List.mem_filter,decide_eq_true_eq,List.mem_sublists',valid_iff h]
  constructor
  · rintro ⟨hl,hd⟩
    exact ⟨_,hd,probe_decode h s hl⟩
  · rintro ⟨D,hD,rfl⟩
    exact ⟨List.filter_sublist,by rw [decode_probe];exact hD⟩

end CodeCompletion.GraphCode
