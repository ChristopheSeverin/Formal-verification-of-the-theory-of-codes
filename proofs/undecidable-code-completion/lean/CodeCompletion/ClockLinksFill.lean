module

public import CodeCompletion.ClockLinks

/-! # Satisfying all diagonal equations with singleton masks

The ordinary variables are filled pointwise. Continuation targets have
their own fresh complement even though no other equation reads them.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective.Links
open Finset

def Agree (o : Obs → Bool) (d : Bool) (a : Option (ℕ × ℕ)) (b c : Bool) : Prop :=
  o (endpoint d (a,false) false) = b ∧
  o (endpoint d (a,false) true) = c ∧
  o (endpoint d (a,true) false) = c

def Aligned (x : ℕ → Bool) (o : Obs → Bool) (d : Bool) (ps : List (ℕ × ℕ)) : Prop :=
  Agree o d none true true ∧
    ∀ p ∈ ps, Agree o d (some p) (x p.1) (x p.2)

variable (x : ℕ → Bool) (o : Obs → Bool) (s : ℕ → ℕ)

def store : Ordinary → ℕ
  | none => 1
  | some (.inl (.inl i)) => (x i).toNat
  | some (.inl (.inr i)) => s i
  | some (.inr a) => (!o a).toNat

def total : Term → ℕ := Sum.elim (fun a => (o a).toNat) (store x o s)

theorem covered_total (a : Obs) :
    ∑ t ∈ (cover a).toFinset, total x o s t = 1 := by
  rw [covered]
  change (o a).toNat + (!o a).toNat = 1
  cases o a <;> rfl

theorem bound_total (a : Obs) {b : Ordinary} (h : Clean b)
    (e : (o a).toNat = store x o s b) : Holds (total x o s) (bindTo a b) :=
  (bound_to _ a b (h a)).mpr ⟨(covered _ _).mp (covered_total x o s a),e⟩

theorem block_total {d : Bool} {a : Option (ℕ × ℕ)} {p q : Ordinary} {b c : Bool}
    (hp : Clean p) (hq : Clean q)
    (ep : store x o s p = b.toNat) (eq : store x o s q = c.toNat)
    (h : Agree o d a b c) : Holds (total x o s) (block d a p q) := by
  rw [block,append,append,append]
  refine ⟨⟨⟨bound_total x o s _ hp (by rw [h.1, ep]),
    bound_total x o s _ hq (by rw [h.2.1,eq])⟩,
    bound_total x o s _ hq (by rw [h.2.2,eq])⟩, ?_⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  exact covered_total _ _ _ _

theorem links_total {d : Bool} {ps : List (ℕ × ℕ)} (h : Aligned x o d ps) :
    Holds (total x o s) (links d ps) := by
  rw [links_split]
  refine ⟨block_total _ _ _ clean_unit clean_unit rfl rfl h.1, ?_⟩
  intro p hp
  exact block_total _ _ _ (clean_wire p.1) (clean_wire p.2) rfl rfl (h.2 p hp)

def values (o : Obs → Bool) (r : Ordinary → Bool) : Term → ℕ :=
  fun t => (Sum.elim o r t).toNat

/-- Selectors not used by any test can be reset. Every selector that
does occur is already binary because the entire sum equals one. -/
theorem booleanize {e : Instructions} (h : Exact e (total x o s)) :
    Exact e (values o (fun b => decide (store x o s b = 1))) := by
  intro l hl
  refine Eq.trans ?_ (h l hl)
  apply sum_congr rfl
  intro t ht
  have ht' : total x o s t ≤ 1 :=
    (single_le_sum (f := total x o s) (fun _ _ => Nat.zero_le _) ht).trans_eq (h l hl)
  rcases t with a|b
  · rfl
  · change store x o s b ≤ 1 at ht'
    change (decide (store x o s b = 1)).toNat = store x o s b
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht' with e|e <;> simp [e]

theorem ordinary_bits {e : Instructions} (ck : Checks e.1 x)
    (u : o (.inl false) = x (marker .u)) (v : o (.inl true) = x (marker .v))
    (h : Aligned x o false e.2.1) (k : Aligned x o true e.2.2) :
    ∃ r : Ordinary → Bool, Exact e (values o r) := by
  obtain ⟨s,hs,hs'⟩ := ck
  refine ⟨_, booleanize x o s ?_⟩
  change Holds _ (equations e)
  rw [equations,append,append,append,append,append]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,bound_total _ _ _ _ (clean_wire _) (by rw [u]; rfl)⟩,
    bound_total _ _ _ _ (clean_wire _) (by rw [v]; rfl)⟩,
    links_total _ _ _ h⟩,links_total _ _ _ k⟩
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl
    · simp [total,unitBit,store]
    · rw [selected]
      exact hs
  · intro l hl
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
    rw [argument_sum]
    exact hs' q hq

variable {n : ℕ} [NeZero n] {e : Instructions}

/-- The two variants of a physical array are read at neighboring
coordinates. Direction false changes only the first coordinate. -/
def shiftSample (u v : Fin n → Bool) (a : Bool → PairName → Fin n → Fin n → Bool)
    (i j : Fin n) : Obs → Bool
  | .inl false => u i
  | .inl true => v j
  | .inr (d,p,false) => a d p i j
  | .inr (false,p,true) => a false p (i-1) j
  | .inr (true,p,true) => a true p i (j-1)

structure Filling (e : Instructions) (n : ℕ) [NeZero n] where
  u : Fin n → Bool
  v : Fin n → Bool
  hu : u 1 = true
  hv : v 1 = true
  a : Bool → PairName → Fin n → Fin n → Bool
  r : Fin n → Fin n → Ordinary → Bool
  tests : ∀ i j, Exact e (values (shiftSample u v a i j) (r i j))

theorem singleton_move {f g : Fin n → Bool}
    (h : (Masks.singletons 1).Arrow (fun i => value (f i)) (fun i => value (g i))) :
    ∀ i, g i = f (i-1) := by
  obtain ⟨T,ht⟩ := (Masks.singletons (1 : Fin n)).realize
  have he := (ht h).symm.trans (ht (Masks.slide 1 h.src))
  exact fun i => value_eq.mp (congrFun he i)

namespace AssignmentData

variable (Z : Assignment (Fin n) (Fin n) e)

/-- The base for a continuation is the target of its original arrow. -/
def base (_d : Bool) : PairName → Fin n → Fin n → Bool
  | (none,_) => fun _ _ => true
  | (some p,false) => fun i j => Z.x i j p.1
  | (some p,true) => fun i j => Z.x i j p.2

theorem horizontal (hx : Z.X = Masks.singletons 1) (i j : Fin n) :
    Aligned (Z.x i j) (shiftSample Z.u Z.v (base Z) i j) false e.2.1 := by
  refine ⟨⟨rfl,rfl,rfl⟩, ?_⟩
  intro p hp
  have h := Z.along p hp j
  rw [hx] at h
  exact ⟨rfl, (singleton_move h i).symm, rfl⟩

theorem vertical (hy : Z.Y = Masks.singletons 1) (i j : Fin n) :
    Aligned (Z.x i j) (shiftSample Z.u Z.v (base Z) i j) true e.2.2 := by
  refine ⟨⟨rfl,rfl,rfl⟩, ?_⟩
  intro p hp
  have h := Z.across p hp i
  rw [hy] at h
  exact ⟨rfl, (singleton_move h j).symm, rfl⟩

theorem fill (hx : Z.X = Masks.singletons 1) (hy : Z.Y = Masks.singletons 1)
    (hu : Z.u 1 = true) (hv : Z.v 1 = true) : Nonempty (Filling e n) := by
  have h (i j : Fin n) := ordinary_bits (Z.x i j) (shiftSample Z.u Z.v (base Z) i j)
    (Z.localTest i j) (Z.markedU i j).symm (Z.markedV i j).symm
    (horizontal Z hx i j) (vertical Z hy i j)
  choose r hr using h
  exact ⟨⟨Z.u,Z.v,hu,hv,base Z,r,hr⟩⟩

end AssignmentData

theorem filling_of_halts {k : ℕ} (h : CodeCompletion.Halts k) :
    ∃ (n : ℕ) (_ : NeZero n), 2 ≤ n ∧ Nonempty (Filling (instructions k) n) := by
  obtain ⟨n, inst, hn, Z, hx, hy, hu, hv⟩ := special_instructions h
  exact ⟨n, inst, hn, AssignmentData.fill Z hx hy hu hv⟩

end CodeCompletion.Clock.Post.Effective.Links
