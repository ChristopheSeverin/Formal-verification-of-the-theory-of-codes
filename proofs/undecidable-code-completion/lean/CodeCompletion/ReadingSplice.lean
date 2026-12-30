module

public import CodeCompletion.ReadingProbes

/-!
# Comparing a splice with a rigid reading

One identity covers replacement on either side of the join. The only
length requirement on the rigid reading is that its fixed delays fit in
the available turns. The join can be inside the entering generator,
inside a rigid turn or inside the departing generator.
-/

@[expose] public section
namespace CodeCompletion.Reading
open SmallestNoncompletable InformationTheory ThreeWordCodes

variable {α P : Type*} {M : Set (List α)} {x y w : List α}

/-- A cycle in local direction, measured after spelling the edges. -/
structure Turn (α P : Type*) where
  word : List α
  first : P → List α
  last : P → List α
  split : ∀ h, word = first h ++ last h
  early : ∀ h, (first h).length < word.length
  distinct : Function.Injective fun h => (first h).length

namespace Turn

variable (T : Turn α P) (h r : P) (e p d f : ℕ)

def atPhase := T.last r ++ T.first r
def enter (x : List α) := x ++ wordPow T.word e ++ T.first h
def leave (y : List α) := T.last h ++ wordPow T.word p ++ y

theorem atPhase_length : (T.atPhase r).length = T.word.length := by
  rw [atPhase,T.split r,List.length_append,List.length_append,Nat.add_comm]

theorem enter_length (x : List α) :
    (T.enter h e x).length = x.length + e * T.word.length + (T.first h).length := by
  simp only [enter,List.length_append,pow_length]

theorem occurrence (x y : List α) :
    T.enter h e x ++ T.leave h p y = x ++ wordPow T.word (e+p+1) ++ y := by
  rw [show e+p+1 = e+1+p by omega,wordPow_add,wordPow_succ]
  unfold enter leave
  have key := T.split h
  simp only [List.append_assoc]
  rw [← List.append_assoc (T.first h), ← key]

theorem insert (x y : List α) (n : ℕ) :
    T.enter r d x ++ wordPow (T.atPhase r) n ++ T.leave r f y =
      x ++ wordPow T.word (d+n+f+1) ++ y := by
  rw [← T.occurrence r (d+n) f]
  unfold enter atPhase
  rw [wordPow_add, List.append_assoc _ (T.first r), ← rotate_power,
    ← T.split r]
  simp only [List.append_assoc]

/-- A final generator starts strictly before the cycle. -/
def Entering (M : Set (List α)) (x : List α) : Prop :=
  ∃ z u, z ∈ Products M ∧ u ∈ M ∧ z ++ u = T.enter r d x ∧ z.length < x.length

/-- An initial generator extends at least to the next origin. -/
def Leaving (M : Set (List α)) (y : List α) : Prop :=
  ∃ v t, v ∈ M ∧ t ∈ Products M ∧ v ++ t = T.leave r f y ∧
    (T.last r).length + f * T.word.length ≤ v.length

theorem leaving_of_generator (hy : T.leave r f y ∈ M) : T.Leaving r f M y :=
  ⟨_,[],hy,nil_mem_star _,List.append_nil _,by simp [leave,pow_length]⟩

private theorem residue (hne : h ≠ r) (x : List α) :
    ((T.enter h e x).length - x.length) % T.word.length ≠
    ((T.enter r d x).length - x.length) % T.word.length := by
  intro he
  simp only [enter_length, Nat.add_assoc, Nat.add_sub_cancel_left,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (T.early _)] at he
  exact hne (T.distinct he)

/-- Splice at h and read instead at r. A fixed entering delay d or
departing delay f need not be smaller than its counterpart at h. -/
theorem compare (hne : h ≠ r) (hfit : d + f ≤ e + p)
    (hx : T.enter r d x ∈ Products M) (hu : T.atPhase r ∈ M)
    (hy : T.leave r f y ∈ Products M)
    (left : d < e ∨ T.Entering r d M x) (right : f < p ∨ T.Leaving r f M y) :
    Crosses M (T.enter h e x ++ T.leave h p y) (T.enter h e x).length := by
  let n := e+p-(d+f)
  have hn : d+n+f = e+p := by unfold n; omega
  have he : T.enter h e x ++ T.leave h p y =
      T.enter r d x ++ wordPow (T.atPhase r) n ++ T.leave r f y := by
    rw [T.occurrence, T.insert, hn]
  have early := T.early h
  have early' := T.early r
  have len := T.enter_length h e x
  have len' := T.enter_length r d x
  have lo : x.length ≤ (T.enter h e x).length := by omega
  have lo' : x.length ≤ (T.enter r d x).length := by omega
  have hi : (T.enter h e x).length < x.length + (e+1)*T.word.length := by
    rw [Nat.succ_mul]
    omega
  have off : ∀ k, (T.enter h e x).length ≠
      (T.enter r d x).length + k * (T.atPhase r).length := by
    intro k hk
    apply T.residue h r e d hne x
    rw [hk, T.atPhase_length,
      Nat.add_comm (T.enter r d x).length,Nat.add_sub_assoc lo', Nat.mul_add_mod_self_right]
  rw [he]
  by_cases hl : (T.enter h e x).length < (T.enter r d x).length
  · rcases left with hlt | ⟨z,u,hz,hg,hz',hl'⟩
    · have h := Nat.mul_le_mul_right T.word.length (show d+1 ≤ e by omega)
      rw [Nat.succ_mul] at h
      omega
    · refine ⟨z.length,u,⟨z,_,hz,hg,append_mem_star (pow_readable hu n) hy,?_,rfl⟩,
        by omega,?_⟩
      · rw [hz',List.append_assoc]
      · rw [← List.length_append,hz']
        exact hl
  by_cases hr : (T.enter h e x).length <
      (T.enter r d x).length + n * (T.atPhase r).length
  · refine rigid_crosses hx hu hy rfl (by omega) hr ?_
    intro hmod
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hmod
    rw [Nat.mul_comm] at hk
    exact off k (by omega)
  have hlo : (T.enter r d x).length + n * (T.atPhase r).length <
      (T.enter h e x).length := by have := off n; omega
  have hm := Nat.add_mul d n T.word.length
  rw [T.atPhase_length] at hlo
  rcases right with hgt | ⟨v,t,hv,ht,hv',hle⟩
  · have := Nat.mul_le_mul_right T.word.length (show e+1 ≤ d+n by omega)
    omega
  · let z := T.enter r d x ++ wordPow (T.atPhase r) n
    have hz : z.length = (T.enter r d x).length + n * T.word.length := by
      unfold z
      rw [List.length_append, pow_length,T.atPhase_length]
    refine ⟨z.length,v,⟨z,t,append_mem_star hx (pow_readable hu n),hv,ht,?_,rfl⟩,
      by omega,?_⟩
    · rw [List.append_assoc z, hv']
    have hn' := Nat.mul_le_mul_right T.word.length (show e+1 ≤ d+n+f+1 by omega)
    rw [Nat.succ_mul (d+n+f),Nat.add_mul (d+n)] at hn'
    have hsplit : T.word.length = (T.first r).length + (T.last r).length := by
      rw [T.split r,List.length_append]
    omega


/-- The origin has empty shortest return arc. Attach the probe directly
there, taking one fewer complete turn in the alternative reading. -/
theorem origin_compare (hzero : T.first h = []) (hd : d < e) (hne : y ≠ [])
    (hx : T.enter r d x ∈ Products M) (hu : T.atPhase r ∈ M)
    (hy : T.last r ++ y ∈ M) :
    Crosses M (T.enter h e x ++ y) (T.enter h e x).length := by
  let n := e-(d+1)
  have he : T.enter h e x ++ y =
      (T.enter r d x ++ wordPow (T.atPhase r) n) ++ (T.last r ++ y) := by
    have := T.insert r d 0 x y n
    rw [show d+n+0+1 = e by unfold n;omega] at this
    simpa [enter,leave,hzero] using this.symm
  let z := T.enter r d x ++ wordPow (T.atPhase r) n
  have he' : (T.enter h e x).length = z.length + (T.last r).length := by
    have hlen := congrArg List.length he
    change (T.enter h e x ++ y).length = (z ++ (T.last r ++ y)).length at hlen
    simp only [List.length_append] at hlen
    omega
  have hsplit : T.word.length = (T.first r).length + (T.last r).length := by
    rw [T.split r,List.length_append]
  have := T.early r
  have := List.length_pos_iff.mpr hne
  exact ⟨z.length,_,⟨z,[],append_mem_star hx (pow_readable hu n),hy,
    nil_mem_star _,by rw [List.append_nil]; exact he,rfl⟩,
    by omega,by rw [List.length_append (as := T.last r)]; omega⟩

/-- Two readable sides with a proposed splice cannot coexist with the
prescribed rigid reading at a distinct phase. -/
theorem splice_eq (hM : IsUniquelyDecodable M) (hfit : d + f ≤ e + p)
    (hx : T.enter r d x ∈ Products M) (hu : T.atPhase r ∈ M)
    (hy : T.leave r f y ∈ Products M)
    (left : d < e ∨ T.Entering r d M x) (right : f < p ∨ T.Leaving r f M y)
    (hs : T.enter h e x ∈ Products M) (ht : T.leave h p y ∈ Products M) : h = r := by
  by_contra hne
  exact (T.compare h r e p d f hne hfit hx hu hy left right).not_cut hM
    ⟨_,_,hs,ht,rfl,rfl⟩

end Turn

namespace Phase

open Kind
variable {I H J G V : Type*} (inc : I → H → Prop)
variable (T : Turn α (Phase I H))

/-- Word obligations common to all the entry-probe comparisons, on
either cycle. At the origin the probe word consists of its edge alone. -/
structure ProbeWords (M : Set (List α)) : Prop where
  start : T.first origin = []
  turns : ∀ r, Rigid r → T.atPhase r ∈ M
  exits : ∀ D, Probe inc D → ∃ y : List α, y ≠ [] ∧ y ∈ M ∧
    ∀ r, r ∈ D → r ≠ origin → T.last r ++ y ∈ M

/-- Each rigid phase of this row can be reached with less than e turns.
Only one entry reading per rigid phase is required. -/
def Reaches (M : Set (List α)) (k : Kind) (i : I) (x : List α) (e : ℕ) : Prop :=
  ∀ r, On inc k i r → Rigid r → ∃ d < e, T.enter r d x ∈ Products M

theorem rigid_ne_origin {r : Phase I H} (hr : Rigid r) : r ≠ origin := by
  rintro rfl
  exact hr

/-- The specified probe supplies a single readable replacement suffix
and an actual straddling generator. This works even at the origin. -/
theorem probe_obstruction (words : ProbeWords inc T M)
    {k : Kind} {i : I} {e : ℕ} (reach : Reaches inc T M k i x e)
    {h : Phase I H} (hn : ¬ On inc k i h) :
    ∃ z, z ∈ Products M ∧ Crosses M (T.enter h e x ++ z) (T.enter h e x).length := by
  obtain ⟨r,hr,hg,hd⟩ := through_separates inc h i k hn
  obtain ⟨d,hde,hx⟩ := reach r hr hg
  have hu := words.turns r hg
  obtain ⟨y,hne,hy,hw⟩ := words.exits _ (through_probe inc h)
  have hr' := hw r hd (rigid_ne_origin hg)
  by_cases hh : h = origin
  · subst h
    exact ⟨y,mem_star_of_mem hy,T.origin_compare origin r e d words.start hde hne hx hu hr'⟩
  have hleft : T.leave h 0 y ∈ M := by simpa [Turn.leave] using hw h (through_mem inc h) hh
  have hright : T.leave r 0 y ∈ M := by simpa [Turn.leave] using hr'
  have hneq : h ≠ r := fun e => hn (e.symm ▸ hr)
  exact ⟨_,mem_star_of_mem hleft,T.compare h r e 0 d 0 hneq (by omega)
    hx hu (mem_star_of_mem hright) (.inl hde) (.inr (T.leaving_of_generator r 0 hright))⟩

theorem entry_row (hM : IsUniquelyDecodable M) (words : ProbeWords inc T M)
    {k : Kind} {i : I} {e : ℕ} (reach : Reaches inc T M k i x e)
    {h : Phase I H} (hx : T.enter h e x ∈ Products M) : On inc k i h := by
  by_contra hn
  obtain ⟨z,hz,hb⟩ := probe_obstruction inc T words reach hn
  exact hb.not_cut hM ⟨_,_,hx,hz,rfl,rfl⟩

/-- An outer-site replacement with the same middle text produces the
paired obstruction at the retained inner cut. -/
theorem wrong_pair (words : ProbeWords inc T M)
    {k : Kind} {i : I} {e : ℕ} (reach : Reaches inc T M k i x e)
    {h : Phase I H} (hn : ¬ On inc k i h) {s u q p : List α}
    (hs : s ∈ Products M) (he : s ++ u = T.enter h e x) :
    PairObstruction M (p ++ u ++ q) p.length (p ++ u).length := by
  obtain ⟨z,hz,hb⟩ := probe_obstruction inc T words reach hn
  exact ⟨p,u,q,s,z,rfl,rfl,rfl,hs,hz,by rw [he]; exact hb⟩


/-- The transfer through any eligible phase can be paired with the transfer
through a rigid phase in the same row. Only the latter must end with a
generator starting strictly before the inner segment. -/
def Transfers (M : Set (List α)) (D : ℕ) : Prop :=
  ∀ k i w r, On inc k i w → On inc k i r → Rigid r →
    ∃ (z : List α) (e d : ℕ), d ≤ D ∧ T.enter w e z ∈ Products M ∧ T.Entering r d M z

theorem transfer_compare (hM : IsUniquelyDecodable M) (words : ProbeWords inc T M)
    {D p f : ℕ} (ht : Transfers inc T M D)
    {k : Kind} {i : I} {w r : Phase I H} (hw : On inc k i w)
    (hr : On inc k i r) (hg : Rigid r) (hp : D + f < p)
    (tail : T.leave w p y ∈ Products M) (alt : T.leave r f y ∈ Products M) : w = r := by
  obtain ⟨z,e,d,hd,hs,hz⟩ := ht k i w r hw hr hg
  have hx : T.enter r d z ∈ Products M := by
    obtain ⟨v,u,hv,hu,he,_⟩ := hz
    rw [← he]
    exact append_mem_star hv (mem_star_of_mem hu)
  exact T.splice_eq w r e p d f hM (by omega) hx (words.turns _ hg) alt
    (.inr hz) (.inl (by omega)) hs tail

/-- The generator attached to a chosen probe. -/
def ProbeExit (M : Set (List α)) (D : Set (Phase I H)) (y : List α) : Prop :=
  ∀ r, r ∈ D → r ≠ origin → T.last r ++ y ∈ M

/-- In a signal test the rigid comparisons needed by the combinatorial
argument follow from transfer and probe words. -/
theorem order_phase (hM : IsUniquelyDecodable M) (words : ProbeWords inc T M)
    {D p e : ℕ} (ht : Transfers inc T M D) (sep : Separated inc)
    {i : I} {h : H} (hi : inc i h) (reach : Reaches inc T M ordinary i x e)
    (probe : ProbeExit T M (through inc (signal h)) y)
    {w : Phase I H} (left : T.enter w e x ∈ Products M)
    (right : T.leave w p y ∈ Products M) (hp : D < p) : w = signal h := by
  apply force_signal inc w i sep h hi (entry_row inc T hM words reach left)
  intro k j r hw hr hg hd
  refine transfer_compare inc T hM words ht hw hr hg (f := 0) hp right ?_
  simpa [Turn.leave] using mem_star_of_mem (probe r hd (rigid_ne_origin hg))

/-- The outer substitution only changes the text before the outer cut.
The retained cut therefore satisfies the row condition for every
substitute that admits the same middle text. -/
theorem outer_phase (hM : IsUniquelyDecodable M) (words : ProbeWords inc T M)
    (outer : I → V → Prop) (π : V → H)
    (hv : Variants inc outer π)
    (sep : ∀ v h, π v ≠ h → ∃ j, outer j v ∧ ¬inc j h)
    {i : I} {h : H} (hi : inc i h) {p : Phase I V} (hp : On outer ordinary i p)
    {u : List α} (hu : u ∈ Products M)
    (sub : ∀ k j, On outer k j p → ∃ s z e, s ∈ Products M ∧
      s ++ u = T.enter (signal h) e z ∧ Reaches inc T M k j z e) :
    ∃! v, outer i v ∧ π v = h ∧ p = signal v := by
  apply force_outer inc i outer π hv sep hi hp
  intro k j hj
  obtain ⟨s,z,e,hs,he,hr⟩ := sub k j hj
  exact entry_row inc T hM words hr (by rw [← he]; exact append_mem_star hs hu)

end Phase

namespace Turn

variable {Q : Type*} (T : Turn α P) (U : Turn α Q)

/-- A delayed contact, with local words on each side. -/
def tail (r : P) (d : ℕ) := T.last r ++ wordPow T.word d

def contact (r : P) (d : ℕ) (s : Q) (f : ℕ) (x : List α) :=
  T.tail r d ++ x ++ (U.tail s f).reverse

theorem contact_reverse {r : P} {d : ℕ} {s : Q} {f : ℕ}
    (hc : T.contact U r d s f x ∈ M) : U.contact T s f r d x.reverse ∈ backward M := by
  change (U.contact T s f r d x.reverse).reverse ∈ M
  simpa [contact] using hc

/-- Reach a phase, turn at it and leave the last f turns for the contact. -/
theorem reserve {r : P} {e f k : ℕ} (h : e+f < k)
    (hx : T.enter r e x ∈ Products M) (hu : T.atPhase r ∈ M) :
    ∃ z, z ∈ Products M ∧ x ++ wordPow T.word k = z ++ T.tail r f := by
  let n := k - (e+f+1)
  have he := T.insert r e f x [] n
  rw [show e+n+f+1 = k by unfold n;omega] at he
  exact ⟨_,append_mem_star hx (pow_readable hu n),by simpa [tail,leave] using he.symm⟩

/-- Assemble the remaining local suffix from a contact and the opposite
entry. The reversed direction has the same statement over the other code. -/
theorem contact_suffix {r : P} {d : ℕ} {s : Q} {f e k : ℕ}
    (hc : T.contact U r d s f x ∈ M) (hy : U.enter s e y ∈ Products (backward M))
    (hu : U.atPhase s ∈ backward M) (h : e+f < k) :
    T.leave r d (x ++ (y ++ wordPow U.word k).reverse) ∈ Products M := by
  obtain ⟨z,hz,he⟩ := U.reserve h hy hu
  simpa [contact,tail,leave,he] using
    append_mem_star (mem_star_of_mem hc) (backward_products.mp hz)

end Turn


namespace Phase

open Kind
variable {I H J G : Type*}
variable (inc : I → H → Prop) (other : J → G → Prop)
variable (T : Turn α (Phase I H)) (U : Turn α (Phase J G))

def Contacts (M : Set (List α)) (x : List α) (i : I) (j : J) : Prop :=
  ∀ r d s, Contact i j r d s → T.contact U r d s 0 x ∈ M

theorem Contact.delay {i : I} {j : J} {r : Phase I H} {d : ℕ} {s : Phase J G}
    (hc : Contact i j r d s) : d ≤ 1 := by
  cases hc <;> decide

/-- Left central cuts. Only the opposite entry and the prescribed contacts
are used to constrain a retained right suffix. -/
theorem left_phase (hM : IsUniquelyDecodable M) (words : ProbeWords inc T M)
    (rev : ProbeWords other U (backward M))
    {i : I} {j : J} {D e p k : ℕ} {z : List α} (ht : Transfers inc T M D)
    (contacts : Contacts T U M x i j) (here : Reaches inc T M ordinary i z e)
    (there : Reaches other U (backward M) ordinary j y k)
    {w : Phase I H} (left : T.enter w e z ∈ Products M)
    (right : T.leave w p (x ++ (y ++ wordPow U.word k).reverse) ∈ Products M)
    (hp : D + 1 < p) : ∃ h, w = signal h ∧ inc i h := by
  apply central_left inc w i other j (entry_row inc T hM words here left)
  intro k' u d v hw hu hv hc
  obtain ⟨gu,gv⟩ := hc.rigid i j
  obtain ⟨l,hl,hy⟩ := there v hv gv
  have hd := hc.delay
  exact transfer_compare inc T hM words ht hw hu gu (by omega) right
    (T.contact_suffix U (contacts u d v hc) hy (rev.turns v gv) (by omega))

/-- Right central cuts. The opposite entry leaves a turn for the delayed
contact. Consequently its reach bound is k − 1. -/
theorem right_phase (hM : IsUniquelyDecodable M) (words : ProbeWords inc T M)
    (rev : ProbeWords other U (backward M))
    {i : I} {j : J} {D e p k : ℕ} {z : List α} (ht : Transfers other U (backward M) D)
    (contacts : Contacts T U M x i j) (here : Reaches other U (backward M) ordinary j z e)
    (there : Reaches inc T M ordinary i y (k-1))
    {w : Phase J G} (left : U.enter w e z ∈ Products (backward M))
    (right : U.leave w p (x.reverse ++ (y ++ wordPow T.word k).reverse) ∈ Products (backward M))
    (hp : D < p) : ∃ g, w = signal g ∧ other j g := by
  apply central_right inc i other j (entry_row other U (backward_code hM) rev here left)
  intro l u d r hw hu hr hc
  obtain ⟨gu,gr⟩ := hc.rigid i j
  obtain ⟨m,hm,hy⟩ := there u hu gu
  have hd := hc.delay
  refine transfer_compare other U (backward_code hM) rev ht hw hr gr (f := 0) hp right ?_
  refine U.contact_suffix T (T.contact_reverse U (contacts u d r hc)) ?_ ?_ (e := m) (by omega)
  · rwa [backward_twice]
  · rw [backward_twice]
    exact words.turns u gu

end Phase

/-- Locate a position strictly before the end of a power by splitting
one copy. This lemma is applied before encoding, at an edge boundary. -/
theorem split_turn {c s t : List ℕ} {k : ℕ} (he : wordPow c (k+1) = s ++ t)
    (ht : t ≠ []) : ∃ e p u v, k = e+p ∧ c = u ++ v ∧ v ≠ [] ∧
      s = wordPow c e ++ u ∧ t = v ++ wordPow c p := by
  induction k generalizing s with
  | zero =>
    rw [wordPow_one] at he
    exact ⟨0,0,s,t,rfl,he,ht,rfl,(List.append_nil _).symm⟩
  | succ k ih =>
    rw [wordPow_succ' c (k+1)] at he
    rcases List.append_eq_append_iff.mp he with ⟨u,rfl,hu⟩ | ⟨v,hv,rfl⟩
    · obtain ⟨e,p,l,m,hep,hm,hn,hu',ht'⟩ := ih hu
      exact ⟨e+1,p,l,m,by omega,hm,hn,by rw [hu',wordPow_succ',List.append_assoc],ht'⟩
    · by_cases hn : v = []
      · subst v
        simp at hv
        subst c
        obtain ⟨e,p,l,m,hep,hm,hn,hu',ht'⟩ :=
          ih (s := []) (by simp)
        exact ⟨e+1,p,l,m,by omega,hm,hn,by rw [wordPow_succ',List.append_assoc,
          ← hu',List.append_nil],ht'⟩
      exact ⟨0,k+1,s,v,by omega,hv,hn,rfl,rfl⟩

namespace Turn

variable (T : Turn α P)

/-- Every proper edge prefix of one cycle ends at a named phase. -/
def Spells (a b : α) (c : List ℕ) : Prop :=
  encode a b c = T.word ∧ ∀ u v, c = u ++ v → v ≠ [] →
    ∃ r, encode a b u = T.first r ∧ encode a b v = T.last r

theorem spell_pow (a b : α) (c : List ℕ) (n : ℕ) :
    encode a b (wordPow c n) = wordPow (encode a b c) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordPow_succ, encode_append,ih,wordPow_succ]

def NamedCuts (M : Set (List α)) (x y : List α) (k : ℕ) : Prop :=
  ∀ j, Cut M (x ++ wordPow T.word (k+1) ++ y) j →
    x.length ≤ j → j < x.length + (k+1) * T.word.length →
    ∃ r e p, k = e+p ∧ j = (T.enter r e x).length

theorem named {a b : α} {c : List ℕ} {k : ℕ} (h : T.Spells a b c)
    (align : ∀ j, Cut M (x ++ wordPow T.word (k+1) ++ y) j →
      x.length ≤ j → j ≤ x.length + (k+1)*T.word.length →
      ∃ s t, wordPow c (k+1) = s ++ t ∧ x.length + (encode a b s).length = j) :
    T.NamedCuts M x y k := by
  intro j hc lo hi
  obtain ⟨s,t,he,hlen⟩ := align j hc lo hi.le
  have hn : t ≠ [] := by
    intro ht
    rw [ht,List.append_nil] at he
    rw [← he,spell_pow,h.1,pow_length] at hlen
    omega
  obtain ⟨e,p,u,v,hk,hc,hn,hs,_⟩ := split_turn he hn
  obtain ⟨r,hu,_⟩ := h.2 u v hc hn
  refine ⟨r,e,p,hk,?_⟩
  rw [← hlen,hs,encode_append,spell_pow,h.1,hu,enter,List.length_append,
    List.length_append,List.length_append,Nat.add_assoc]

end Turn


namespace Phase

open Kind
variable {I H : Type*} (inc : I → H → Prop) (T : Turn α (Phase I H))

/-- The order forced by one concrete padded signal test. NamedCuts is a
condition on edge alignment alone. The phase exclusions are obtained from
the prescribed entry, transfer and probe readings. E and F buffer the
interior run of n complete turns. -/
theorem order_from_test (hM : IsUniquelyDecodable M) (words : ProbeWords inc T M)
    {B D E F n : ℕ} (bound : ∀ v ∈ M, v.length ≤ B)
    (ht : Transfers inc T M D) (sep : Separated inc)
    {i : I} {h : H} (hi : inc i h) (reach : Reaches inc T M ordinary i x E)
    (probe : ProbeExit T M (through inc (signal h)) y)
    (hd : D < F) (hl : 2*B < n * T.word.length)
    (test : x ++ wordPow T.word (E+n+F+1) ++ y ∈ Products M)
    (named : T.NamedCuts M x y (E+n+F)) :
    ∃! m, 0 < m ∧ wordPow (T.atPhase (signal h)) m ∈ M := by
  let r : Phase I H := signal h
  have hw : T.enter r E x ++ wordPow (T.atPhase r) n ++ T.leave r F y ∈ Products M := by
    rwa [T.insert]
  refine signal_order hM bound hw (by rwa [T.atPhase_length]) ?_
  intro j hc lo up
  rw [T.insert] at hc
  rw [T.atPhase_length, T.enter_length] at up
  rw [T.enter_length] at lo
  have h₀ : x.length ≤ j := by omega
  have ht' := T.early r
  have split := Nat.add_mul E n T.word.length
  have h₁ : j < x.length + (E+n+F+1) * T.word.length := by
    have := Nat.mul_le_mul_right T.word.length (show E+n+1 ≤ E+n+F+1 by omega)
    rw [Nat.succ_mul (E+n)] at this
    omega
  obtain ⟨s,e,p,k,hj⟩ := named j hc h₀ h₁
  have hlen := T.enter_length s e x
  have he : E ≤ e := by
    by_contra! hle
    have := Nat.mul_le_mul_right T.word.length (show e+1 ≤ E by omega)
    rw [Nat.succ_mul] at this
    have := T.early s
    omega
  have he' : e ≤ E+n := by
    by_contra! hgt
    have := Nat.mul_le_mul_right T.word.length (show E+n+1 ≤ e by omega)
    rw [Nat.succ_mul] at this
    omega
  have hcut : Cut M (T.enter s e x ++ T.leave s p y) (T.enter s e x).length := by
    rw [T.occurrence, ← k, ← hj]
    exact hc
  have reach' : Reaches inc T M ordinary i x e := by
    intro v hv hg
    obtain ⟨d,hde,hd⟩ := reach v hv hg
    exact ⟨d,hde.trans_le he,hd⟩
  have hs : s = r := order_phase inc T hM words ht sep hi reach' probe
    hcut.of_append.1 hcut.of_append.2 (by omega)
  subst s
  refine ⟨e-E,by omega,?_⟩
  rw [T.atPhase_length,T.enter_length]
  have h := Nat.add_mul E (e-E) T.word.length
  rw [Nat.add_sub_of_le he] at h
  omega

end Phase

namespace Turn

variable (T : Turn α P) {a b : α} {c : List ℕ} {k r : ℕ}

/-- The full cycle power as an alignment window. -/
def powerWindow (h : T.Spells a b c) (x y : List α) (k : ℕ) :
    Window a b (x ++ wordPow T.word (k+1) ++ y) :=
  ⟨x,y,wordPow c (k+1),by rw [spell_pow,h.1]⟩

theorem named_of_window (h : T.Spells a b c)
    (ha : (T.powerWindow h x y k).Aligned M) : T.NamedCuts M x y k := by
  apply T.named h
  intro j hc lo hi
  apply ha _ hc lo
  change j ≤ x.length + (encode a b (wordPow c (k+1))).length
  rwa [spell_pow,h.1,pow_length]

theorem named_left (h : T.Spells a b c)
    (guard : Guards M a b r) (hM : IsUniquelyDecodable M)
    (extend : Extendible M a b x (wordPow c (k+1))) : T.NamedCuts M x y k :=
  T.named_of_window h ((T.powerWindow h x y k).align guard hM extend)

theorem named_right (h : T.Spells a b c)
    (guard : Guards M a b r) (hM : IsUniquelyDecodable M)
    (extend : Extendible M a b y.reverse (wordPow c (k+1)).reverse) :
    T.NamedCuts (backward M) x y k :=
  T.named_of_window h ((T.powerWindow h x y k).align_backward guard hM extend)

/-- A named cut exists after at least E turns and with at least F full
turns remaining. Only the gap between the two bounds depends on generator
lengths. -/
theorem deep {B E F n : ℕ} (bound : ∀ v ∈ M, v.length ≤ B)
    (long : B < n * T.word.length)
    (test : x ++ wordPow T.word (E+n+F+1) ++ y ∈ Products M)
    (ha : T.NamedCuts M x y (E+n+F)) :
    ∃ r e p, E+n+F = e+p ∧ E ≤ e ∧ F ≤ p ∧
      T.enter r e x ∈ Products M ∧ T.leave r p y ∈ Products M := by
  have add := Nat.add_mul E n T.word.length
  have less := Nat.mul_le_mul_right T.word.length (show E+n ≤ E+n+F+1 by omega)
  obtain ⟨i,u,hu,lo,hi⟩ := block_at test (j := x.length + E*T.word.length)
    (by simp only [List.length_append,pow_length]; omega)
  have := bound _ hu.mem
  obtain ⟨r,e,p,he,hj⟩ := ha _ hu.right (by omega) (by omega)
  have hl := T.enter_length r e x
  have hlow : E ≤ e := by
    by_contra! hle
    have := Nat.mul_le_mul_right T.word.length (show e+1 ≤ E by omega)
    rw [Nat.succ_mul] at this
    have := T.early r
    omega
  have hupp : F ≤ p := by
    by_contra! hp
    have := Nat.mul_le_mul_right T.word.length (show E+n ≤ e by omega)
    omega
  have hc : Cut M (T.enter r e x ++ T.leave r p y) (T.enter r e x).length := by
    rw [T.occurrence, ← he, ← hj]
    exact hu.right
  exact ⟨r,e,p,he,hlow,hupp,hc.of_append⟩

end Turn
end CodeCompletion.Reading
