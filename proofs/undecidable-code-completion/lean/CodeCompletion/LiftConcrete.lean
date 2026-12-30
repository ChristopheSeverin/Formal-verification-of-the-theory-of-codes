module

public import CodeCompletion.LiftCycle

/-! # The coordinate cycle as actual edge lists

Each edge is named by its source. A numbering of the phases by consecutive
integers supplies the successor function. Runs keep their endpoints even
when empty, so that a cut of a list determines the intermediate phase.
-/

@[expose] public section
noncomputable section

namespace CodeCompletion.Lift.Cycle

open ThreeWordCodes ThreeWordCodes.WordSeries Vertex
open scoped ThreeWordCodes.WordSeries

variable {I S : Type*}

structure Numbering (l : Layout I S) where
  N : ℕ
  pos : 0 < N
  bound : ∀ v, l.pos v < N
  full : ∀ k, k < N → ∃ v, l.pos v = k

namespace Numbering
variable {l : Layout I S} (B : Numbering l)

def next (u : Vertex I S) :=
  (B.full _ (Nat.mod_lt (l.pos u + 1) B.pos)).choose

def follows (u v : Vertex I S) := B.next u = v

inductive Runs : Vertex I S → Word (Vertex I S) → Vertex I S → Prop
  | nil (u) : Runs u [] u
  | cons {u w v} : Runs (B.next u) w v → Runs u (u :: w) v

def walk (u : Vertex I S) : ℕ → Word (Vertex I S)
  | 0 => []
  | n+1 => u :: walk (B.next u) n

variable {B} {u v w : Vertex I S} {x y : Word (Vertex I S)}

theorem Runs.append (a : B.Runs u x v) (b : B.Runs v y w) : B.Runs u (x++y) w := by
  induction a with
  | nil => exact b
  | cons _ ih => exact .cons (ih b)

theorem Runs.split (h : B.Runs u (x++y) w) : ∃ v, B.Runs u x v ∧ B.Runs v y w := by
  induction x generalizing u with
  | nil => exact ⟨_,.nil _,h⟩
  | cons a x ih =>
    cases h with
    | cons h =>
      obtain ⟨v,p,q⟩ := ih h
      exact ⟨v,.cons p,q⟩

theorem Runs.coord (h : B.Runs u x v) : (l.pos u + x.length) % B.N = l.pos v := by
  induction h with
  | nil => simp [Nat.mod_eq_of_lt (B.bound _)]
  | @cons u x v _ ih =>
    have e : l.pos (B.next u) = (l.pos u + 1) % B.N :=
      (B.full _ (Nat.mod_lt (l.pos u + 1) B.pos)).choose_spec
    rw [e,Nat.mod_add_mod] at ih
    rw [List.length_cons,show l.pos u + (x.length+1) = l.pos u + 1 + x.length by omega,ih]

theorem Runs.start (p : B.Runs u x v) (q : B.Runs w x u') (hn : x ≠ []) : u = w := by
  cases p with
  | nil => contradiction
  | cons _ => cases q; rfl

theorem Runs.finish (p : B.Runs u x v) (q : B.Runs u x w) : v = w :=
  l.inj (p.coord.symm.trans q.coord)

theorem Runs.spell (p : B.Runs u x v) : B.walk u x.length = x := by
  induction p with
  | nil => rfl
  | cons _ ih => simp [walk,ih]

variable (B)

theorem walk_runs (u : Vertex I S) (n : ℕ) :
    (B.walk u n).length = n ∧ ∃ v, B.Runs u (B.walk u n) v := by
  induction n generalizing u with
  | zero => exact ⟨rfl,_,.nil _⟩
  | succ n ih =>
    obtain ⟨e,v,h⟩ := ih (B.next u)
    exact ⟨by simp [walk,e],v,.cons h⟩

theorem realize (x : Word (Vertex I S)) (h : x.IsChain B.follows) :
    ∃ u v, B.Runs u x v := by
  induction x with
  | nil => exact ⟨origin,_,.nil _⟩
  | cons u x ih =>
    cases x with
    | nil => exact ⟨u,_,.cons (.nil _)⟩
    | cons v x =>
      obtain ⟨a,b,p⟩ := ih h.tail
      have e : B.next u = v := (List.isChain_cons_cons.mp h).1
      cases p with
      | cons q => exact ⟨u,b,.cons (e.symm ▸ Runs.cons q)⟩

def dist (u v : Vertex I S) (d : ℕ) :=
  l.pos v + B.N * (l.cross u v + d) - l.pos u

def arc (u v : Vertex I S) (d : ℕ) := B.walk u (B.dist u v d)

theorem length_arc (u v : Vertex I S) (d : ℕ) :
    (B.arc u v d).length = B.dist u v d := (B.walk_runs ..).1

theorem distance (u v : Vertex I S) (d : ℕ) :
    l.pos u + B.dist u v d = l.pos v + B.N * (l.cross u v + d) := by
  unfold dist Layout.cross
  apply Nat.add_sub_of_le
  rw [Nat.mul_add]
  have := B.bound u
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem run_arc (u v : Vertex I S) (d : ℕ) : B.Runs u (B.arc u v d) v := by
  obtain ⟨len,w,h⟩ := B.walk_runs u (B.dist u v d)
  have he := h.coord
  rw [len,B.distance,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (B.bound _)] at he
  have eq := l.inj he
  subst w
  exact h

theorem arc_zero (u : Vertex I S) : B.arc u u 0 = [] := by
  simp [arc,dist,Layout.cross,walk]

theorem arc_inj {a b : ℕ} (e : B.arc u v a = B.arc u v b) : a = b := by
  have he := congrArg List.length e
  rw [B.length_arc,B.length_arc] at he
  have p := B.distance u v a
  rw [he,B.distance] at p
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left B.pos (Nat.add_left_cancel p.symm))

theorem concatenate (u v w : Vertex I S) (a b : ℕ) :
    B.arc u v a ++ B.arc v w b = B.arc u w (l.extra u v w + a + b) := by
  have len : (B.arc u v a ++ B.arc v w b).length = B.dist u w (l.extra u v w + a + b) := by
    rw [List.length_append,B.length_arc,B.length_arc]
    have p := B.distance u v a
    have q := B.distance v w b
    have r := B.distance u w (l.extra u v w + a + b)
    have t := congrArg (B.N * ·) (l.crossing u v w)
    simp only [Nat.mul_add] at p q r t
    omega
  have e := ((B.run_arc u v a).append (B.run_arc v w b)).spell
  rw [len] at e
  exact e.symm


variable {B}

theorem Runs.as_arc (h : B.Runs u x v) : ∃ d, x = B.arc u v d := by
  let k := (l.pos u + x.length) / B.N
  have eq : l.pos v + B.N*k = l.pos u + x.length := by
    rw [← h.coord]
    exact Nat.mod_add_div ..
  have le : l.cross u v ≤ k := by
    unfold Layout.cross
    split
    · by_contra hn
      have z : k = 0 := Nat.eq_zero_of_not_pos hn
      rw [z,Nat.mul_zero] at eq
      omega
    · exact Nat.zero_le _
  refine ⟨k-l.cross u v,?_⟩
  have dist := B.distance u v (k-l.cross u v)
  rw [Nat.add_sub_of_le le,eq] at dist
  unfold arc
  rw [Nat.add_left_cancel dist,h.spell]

theorem arc_nil {d : ℕ} (e : B.arc u v d = []) : u = v ∧ d = 0 := by
  have h := B.run_arc u v d
  rw [e] at h
  cases h
  exact ⟨rfl,B.arc_inj (e.trans (B.arc_zero _).symm)⟩

/-- A table of nonnegative arc delays. -/
abbrev Table (I S : Type*) := Vertex I S → Vertex I S → ℕ → Prop

def language (B : Numbering l) (T : Table I S) : Set (Word (Vertex I S)) :=
  {z | ∃ u v d, T u v d ∧ B.arc u v d = z}

theorem language_pos {T : Table I S} {d : ℕ}
    (units : ∀ a, T a a 0) : 0 < poly (B.language T) (B.arc u v d) ↔ T u v d := by
  classical
  constructor
  · intro h
    have mem : B.arc u v d ∈ B.language T := by
      by_contra hn
      simp [poly,hn] at h
    obtain ⟨a,b,k,hk,e⟩ := mem
    by_cases nil : B.arc u v d = []
    · obtain ⟨rfl,rfl⟩ := arc_nil nil
      exact units _
    have p := B.run_arc a b k
    rw [e] at p
    have q := B.run_arc u v d
    obtain rfl := p.start q nil
    obtain rfl := p.finish q
    obtain rfl := B.arc_inj e
    exact hk
  · intro h
    have mem : B.arc u v d ∈ B.language T := ⟨u,v,d,h,rfl⟩
    simp [poly,mem]

variable (o : Orders I S)

def left : Table I S := fun u v k => k < o.order u ∧ o.keep u v k

theorem order_pos (u : Vertex I S) : 0 < o.order u := by
  cases u <;> first | exact o.positive | exact o.pos _ | exact o.master_pos _ | exact Nat.one_pos

theorem left_unit (u : Vertex I S) : left o u u 0 := by
  refine ⟨order_pos _ _,?_⟩
  cases u <;> simp [Orders.keep,Orders.block,Orders.missing]

def choices (u : Vertex I S) (f : Vertex I S → ℕ → Prop) : Prop :=
  match u with
  | origin => f origin 0
  | m i | a i => f (m i) 0 ∨ f (a i) 0 ∨ ∃ s j, o.delay i s = some j ∧ f (signal s) j
  | c i => f (c i) 0 ∨ f (a i) 0
  | b i | z i => f (m i) 0 ∨ f (b i) 0 ∨ f (z i) 0
  | delta s => f (delta s) 0 ∨ f (signal s) (o.period s-1)
  | signal s => f (delta s) 0 ∨ f (signal s) 0

def right : Table I S := fun u v d => choices o u (fun w j => w = v ∧ j = d)

theorem right_unit (u : Vertex I S) : right o u u 0 := by
  cases u <;> simp [right,choices]

private theorem choices_iff (u : Vertex I S) (f : Vertex I S → ℕ → Prop) :
    choices o u f ↔ ∃ w j, right o u w j ∧ f w j := by
  cases u <;> simp only [right,choices] <;> grind

theorem split_iff (l : Layout I S) (u v w : Vertex I S) (d q k : ℕ) :
    o.pathSplit l u v d (w,q,k) ↔
      ∃ j, right o u w j ∧ left o w v k ∧
        d = j + l.extra u w v + (k + o.order w*q) := by
  have eq : o.pathSplit l u v d (w,q,k) ↔
      choices o u (fun z j => o.pathVia l u z v j d (w,q,k)) := by
    cases u <;> rfl
  rw [eq,choices_iff]
  simp only [Orders.pathVia,Orders.contact,via,left]
  grind


variable (B)

def turns := Set.range (fun u => B.arc u u (o.order u))

theorem turns_ne : [] ∉ turns B o := by
  rintro ⟨u,e⟩
  exact (order_pos o u).ne' (arc_nil e).2

theorem turns_prefix : InformationTheory.IsPrefixFree (turns B o) := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ ⟨z,e⟩
  have p := B.run_arc v v (o.order v)
  dsimp only at e
  rw [← e] at p
  obtain ⟨w,h,_⟩ := p.split
  have ne : B.arc u u (o.order u) ≠ [] :=
    fun he => (order_pos o u).ne' (arc_nil he).2
  obtain rfl := h.start (B.run_arc u u _) ne
  rfl

theorem turn_zero : poly (turns B o) [] = 0 := by simp [poly,turns_ne]

theorem loop_arc (u : Vertex I S) (q : ℕ) :
    0 < kleene (poly (turns B o)) (B.arc u u (o.order u*q)) := by
  induction q with
  | zero => simp [arc_zero]
  | succ q ih =>
    rw [kleene_unfold (turn_zero B o),Pi.add_apply]
    apply Nat.lt_of_lt_of_le _ (Nat.le_add_left _ _)
    apply conv_pos.mpr
    refine ⟨B.arc u u (o.order u),_,?_,?_,ih⟩
    · rw [B.concatenate]
      simp [Layout.extra,Layout.cross,Nat.mul_succ,Nat.add_comm]
    · have h : B.arc u u (o.order u) ∈ turns B o := ⟨u,rfl⟩
      simp [poly,h]

variable {B}

theorem Runs.loop (p : B.Runs u x v) (pos : 0 < kleene (poly (turns B o)) x) :
    u = v ∧ ∃ q, x = B.arc u u (o.order u*q) := by
  induction len : x.length using Nat.strong_induction_on generalizing x u with
  | ind n ih =>
    cases x with
    | nil =>
      cases p
      exact ⟨rfl,0,by simp [arc_zero]⟩
    | cons a x =>
      rw [kleene_unfold (turn_zero B o),Pi.add_apply,epsilon,Nat.zero_add] at pos
      obtain ⟨t,z,e,ht,hz⟩ := conv_pos.mp pos
      have mem : t ∈ turns B o := by
        by_contra hn
        simp [poly,hn] at ht
      obtain ⟨b,rfl⟩ := mem
      have ne : B.arc b b (o.order b) ≠ [] :=
        fun he => (order_pos o b).ne' (arc_nil he).2
      rw [← e] at p len ⊢
      obtain ⟨w,left,right⟩ := p.split
      have whole := B.run_arc b b (o.order b)
      obtain rfl := left.start whole ne
      obtain rfl := left.finish whole
      have lt : z.length < n := by
        rw [List.length_append] at len
        rw [← len]
        exact Nat.lt_add_of_pos_left (List.length_pos_iff.mpr ne)
      obtain ⟨he,q,hq⟩ := ih _ lt right hz rfl
      refine ⟨he,q+1,?_⟩
      rw [hq,B.concatenate]
      simp [Layout.extra,Layout.cross,Nat.mul_succ,Nat.add_comm]


variable (B)

theorem triple (u w v : Vertex I S) (j r k : ℕ) :
    B.arc u w j ++ B.arc w w r ++ B.arc w v k =
      B.arc u v (j + l.extra u w v + (k+r)) := by
  rw [B.concatenate,B.concatenate]
  have zero : l.extra u w w = 0 := by simp [Layout.extra,Layout.cross]
  rw [zero]
  congr 1
  omega

theorem concrete_pieces (u w v : Vertex I S) (d j q k : ℕ)
    (e : d = j + l.extra u w v + (k + o.order w*q)) :
    pieces o l B.arc u v d (w,q,k) =
      (B.arc u w j, B.arc w w (o.order w*q), B.arc w v k) := by
  have he : d - (l.extra u w v + k + o.order w * q) = j := by omega
  simp [pieces,he]

/-- Every word cut induces a route, by splitting the run at its cuts.
Conversely a route spells a cut whose middle factor is a concatenation
of whole blocks based at the intermediate vertex. -/
theorem represents :
    Represents B.follows (B.language (left o)) (B.language (right o))
      (B.turns o) o l B.arc := by
  intro z _ h
  obtain ⟨u,v,p⟩ := B.realize z h
  obtain ⟨d,rfl⟩ := p.as_arc
  refine ⟨u,v,d,rfl,?_⟩
  rintro ⟨x,y,t⟩
  constructor
  · rintro ⟨e,hx,hy,ht⟩
    change x ++ y ++ t = B.arc u v d at e
    rw [← e] at p
    obtain ⟨w,r,rt⟩ := p.split
    obtain ⟨a,rx,ry⟩ := r.split
    obtain ⟨rfl,q,rfl⟩ := ry.loop o hy
    obtain ⟨j,rfl⟩ := rx.as_arc
    obtain ⟨k,rfl⟩ := rt.as_arc
    rw [B.triple] at e
    have ed := (B.arc_inj e).symm
    refine ⟨(a,q,k),(split_iff ..).mpr ⟨j,?_,?_,ed⟩,B.concrete_pieces o _ _ _ _ _ _ _ ed⟩
    · exact (language_pos (right_unit o)).mp hx
    · exact (language_pos (left_unit o)).mp ht
  · rintro ⟨⟨w,q,k⟩,hs,eq⟩
    obtain ⟨j,hj,hk,ed⟩ := (split_iff ..).mp hs
    rw [B.concrete_pieces o _ _ _ _ _ _ _ ed] at eq
    rw [← eq]
    refine ⟨?_,(language_pos (right_unit o)).mpr hj,B.loop_arc o w q,
      (language_pos (left_unit o)).mpr hk⟩
    exact (B.triple _ _ _ _ _ _).trans (congrArg (B.arc u v) ed.symm)


variable {B}

theorem Runs.chain (p : B.Runs u x v) : x.IsChain B.follows := by
  induction p with
  | nil => exact .nil
  | @cons a w v h ih =>
    cases h with
    | nil => simp
    | cons h => exact List.isChain_cons_cons.mpr ⟨rfl,ih⟩

theorem mem_chain {T : Table I S} (p : x ∈ B.language T) : x.IsChain B.follows := by
  obtain ⟨u,v,d,_,rfl⟩ := p
  exact (B.run_arc u v d).chain

variable (B)

include B in
theorem vertex_finite : Finite (Vertex I S) :=
  Finite.of_injective (fun v => (⟨l.pos v,B.bound v⟩ : Fin B.N))
    (fun _ _ h => l.inj (congrArg Fin.val h))

theorem language_finite {T : Table I S} (n : ℕ) (bound : ∀ a b d, T a b d → d < n) :
    (B.language T).Finite := by
  have : Finite (Vertex I S) := B.vertex_finite
  have : Fintype (Vertex I S) := Fintype.ofFinite _
  apply (Set.finite_range (fun p : Vertex I S × Vertex I S × Fin n =>
    B.arc p.1 p.2.1 p.2.2.val)).subset
  rintro z ⟨a,b,d,h,rfl⟩
  exact ⟨(a,b,⟨d,bound _ _ _ h⟩),rfl⟩

theorem order_le (v : Vertex I S) : o.order v ≤ o.n := by
  cases v <;> first
    | exact le_rfl
    | exact o.positive
    | exact Nat.le_of_dvd o.positive (o.divides _)
    | exact Nat.le_of_dvd o.positive (o.master_dvd _)

theorem left_finite : (B.language (left o)).Finite :=
  B.language_finite o.n fun u _ _ h => h.1.trans_le (order_le o u)

theorem right_finite : (B.language (right o)).Finite := by
  apply B.language_finite o.n
  intro u v d h
  have pos := o.positive
  have less (i : I) (s : S) (j : ℕ) (e : o.delay i s = some j) : j < o.n :=
    (o.lt _ _ _ e).trans_le (Nat.le_of_dvd o.positive (o.divides s))
  have prior (s : S) : o.period s - 1 < o.n := by
    have := Nat.le_of_dvd o.positive (o.divides s)
    omega
  cases u <;> simp only [right,choices] at h <;> grind

theorem turns_finite : (B.turns o).Finite := by
  have : Finite (Vertex I S) := B.vertex_finite
  exact Set.finite_range _

theorem left_empty : [] ∈ B.language (left o) :=
  ⟨origin,origin,0,left_unit o _,B.arc_zero _⟩

theorem right_empty : [] ∈ B.language (right o) :=
  ⟨origin,origin,0,right_unit o _,B.arc_zero _⟩

/-- The factorization identity on every cycle word, including the empty
word. No hypothesis about the expansion of a product is needed. -/
theorem whole (z : Word (Vertex I S)) (h : z.IsChain B.follows) :
    ((poly (B.language (right o)) ⋆ kleene (poly (B.turns o))) ⋆
      poly (B.language (left o))) z = 1 := by
  by_cases nil : z = []
  · simp [nil,poly,B.right_empty,B.left_empty]
  obtain ⟨u,v,d,_,eq⟩ := B.represents o z nil h
  obtain ⟨p,hp,uniq⟩ := o.path_unique l u v d
  apply parsed_once (B.turns_prefix o) (B.turns_ne o)
  refine ⟨_,(eq _).mpr ⟨p,hp,rfl⟩,?_⟩
  intro t ht
  obtain ⟨y,hy,rfl⟩ := (eq _).mp ht
  rw [uniq y hy]

/-- On the numbered cycle, the polynomial is nonnegative and its
support consists exactly of the prescribed turn powers. -/
theorem positive :
    (∀ z : Word (Vertex I S), z ≠ [] → z.IsChain B.follows →
      Good (poly (B.language (left o))) (poly (B.language (right o))) z) ∧
    positivePaths B.follows (B.language (left o)) (B.language (right o)) = B.turns o := by
  obtain ⟨a,b⟩ := local_factorization (B.left_empty o) (B.right_empty o)
    (B.turns_prefix o) (B.turns_ne o) (B.represents o)
  refine ⟨a,b.trans ?_⟩
  ext z
  exact ⟨fun h => h.2,fun h => by
    obtain ⟨u,rfl⟩ := h
    exact ⟨(B.run_arc _ _ _).chain,⟨u,rfl⟩⟩⟩

end Numbering
end CodeCompletion.Lift.Cycle
