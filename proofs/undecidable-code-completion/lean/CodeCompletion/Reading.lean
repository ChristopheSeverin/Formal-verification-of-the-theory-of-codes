module

public import SmallestNoncompletable.Complete
public import ThreeWordCodes.Powers

/-!
# Cuts, synchronization and binary alignment

The letters named zero and one in the manuscript are parameters a and b.
Alignment requires a readable extension of the prefix through the current
edge. The rest of the test need not admit an aligned factorization.
-/

@[expose] public section
namespace CodeCompletion.Reading

open SmallestNoncompletable InformationTheory ThreeWordCodes

abbrev Products {α : Type*} (M : Set (List α)) := SmallestNoncompletable.Star M

variable {α : Type*} {M : Set (List α)} {w x y u v : List α} {i j : ℕ}

/-- A position at which the two pieces separately admit readings. -/
def Cut (M : Set (List α)) (w : List α) (i : ℕ) : Prop :=
  ∃ x y, x ∈ Products M ∧ y ∈ Products M ∧ w = x ++ y ∧ x.length = i

/-- A generator occurs in a reading of w, starting at offset i. -/
def Block (M : Set (List α)) (w u : List α) (i : ℕ) : Prop :=
  ∃ x y, x ∈ Products M ∧ u ∈ M ∧ y ∈ Products M ∧ w = x ++ u ++ y ∧ x.length = i

theorem Block.left (h : Block M w u i) : Cut M w i := by
  obtain ⟨x, y, hx, hu, hy, rfl, rfl⟩ := h
  exact ⟨x, u ++ y, hx, append_mem_star (mem_star_of_mem hu) hy, List.append_assoc .., rfl⟩

theorem Block.right (h : Block M w u i) : Cut M w (i + u.length) := by
  obtain ⟨x, y, hx, hu, hy, rfl, rfl⟩ := h
  exact ⟨x ++ u, y, append_mem_star hx (mem_star_of_mem hu), hy, rfl, List.length_append⟩

/-- A cut cannot be strictly inside a block from another reading of the same word. -/
theorem Block.no_crossing (h : Block M w u i) (hM : IsUniquelyDecodable M)
    (hc : Cut M w j) (hlt : i < j) (hgt : j < i + u.length) : False := by
  obtain ⟨_, _, ⟨P, hP, rfl⟩, hu, ⟨Q, hQ, rfl⟩, hw, rfl⟩ := h
  obtain ⟨_, _, ⟨R, hR, rfl⟩, ⟨S, hS, rfl⟩, hw', rfl⟩ := hc
  have he : P ++ u :: Q = R ++ S := by
    refine hM _ _ ?_ ?_ ?_
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hP _ hz
      rcases List.mem_cons.mp hz with rfl | hz
      exacts [hu, hQ _ hz]
    · exact fun z hz => (List.mem_append.mp hz).elim (hR z) (hS z)
    · simpa only [List.flatten_append, List.flatten_cons, List.append_assoc] using
        hw.symm.trans hw'
  rcases List.append_eq_append_iff.mp he with ⟨t, rfl, ht⟩ | ⟨t, rfl, _⟩
  · cases t with
    | nil => simp at hlt
    | cons l t =>
      have e := (List.cons.inj ht).1
      subst l
      simp only [List.flatten_append, List.flatten_cons, List.length_append] at hgt
      omega
  · simp only [List.flatten_append, List.length_append] at hlt
    omega

/-- An alternative prescribed block through the join excludes the combination
of the proposed readable pieces, even when either is a new splice. -/
theorem splice_forbidden (hM : IsUniquelyDecodable M) (hx : x ∈ Products M)
    (hy : y ∈ Products M) (hb : Block M (x ++ y) u i)
    (h₁ : i < x.length) (h₂ : x.length < i + u.length) : False :=
  hb.no_crossing hM ⟨x, y, hx, hy, rfl, rfl⟩ h₁ h₂

/-- The family of all tests can use the same padding bound. -/
theorem uniform_padding (hM : IsMaximalCode M) (hf : M.Finite)
    {a b : α} (hab : a ≠ b) (hb : [b] ∈ M) :
    ∃ B, (∀ u ∈ M, u.length ≤ B) ∧ ∀ N ≥ B, ∀ w : List α,
      List.replicate N b ++ w ++ List.replicate N b ∈ Products M := by
  classical
  let B := hf.toFinset.sup List.length + 1
  have bound : ∀ u ∈ M, u.length ≤ B := by
    intro u hu
    exact Nat.le_succ_of_le (Finset.le_sup (f := List.length) (hf.mem_toFinset.mpr hu))
  refine ⟨B, bound, fun N hN w => ?_⟩
  exact sync_of_maximal hM hab hb (Nat.le_trans (Nat.succ_pos _) hN)
    (fun u hu => (bound u hu).trans hN) w


/-- Edge number n is written as zero, n ones, zero. -/
def edge (a b : α) (n : ℕ) := [a] ++ List.replicate n b ++ [a]

def encode (a b : α) (path : List ℕ) := path.flatMap (edge a b)

theorem edge_reverse (a b : α) (n : ℕ) : (edge a b n).reverse = edge a b n := by
  simp [edge]

theorem encode_append (a b : α) (p q : List ℕ) :
    encode a b (p ++ q) = encode a b p ++ encode a b q := by
  simp [encode]

theorem encode_reverse (a b : α) (p : List ℕ) :
    encode a b p.reverse = (encode a b p).reverse := by
  induction p with
  | nil => rfl
  | cons n p ih =>
    rw [List.reverse_cons, encode_append, ih]
    change _ ++ (edge _ _ _ ++ []) = (edge _ _ _ ++ encode _ _ _).reverse
    rw [List.append_nil, List.reverse_append, edge_reverse]

variable {a b : α} {r : ℕ}

/-- The three auxiliary words used by the alignment argument. -/
structure Guards (M : Set (List α)) (a b : α) (r : ℕ) : Prop where
  positive : 0 < r
  one : [b] ∈ M
  pair : [a, a] ∈ M
  terminal : a :: List.replicate r b ∈ M

/-- A product ending just before a zero cannot also be read up to and
including it. The terminal guard would cross a cut. -/
theorem Guards.no_final_zero (g : Guards M a b r) (hM : IsUniquelyDecodable M)
    (hx : x ∈ Products M) (hxa : x ++ [a] ∈ Products M) : False := by
  have hb : Block M ((x ++ [a]) ++ List.replicate r b)
      (a :: List.replicate r b) x.length :=
    ⟨x, [], hx, g.terminal, nil_mem_star _, by simp, rfl⟩
  apply splice_forbidden hM hxa (replicate_letter_mem_star g.one r) hb
  · simp
  · have := g.positive
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega

/-- An internal cut followed by m remaining ones and a zero displaces
the reading by one zero at each subsequent edge join. -/
theorem Guards.no_unaligned_suffix (g : Guards M a b r) (hM : IsUniquelyDecodable M)
    (hx : x ∈ Products M) (m : ℕ) (p : List ℕ) :
    x ++ List.replicate m b ++ [a] ++ encode a b p ∉ Products M := by
  induction p generalizing x m with
  | nil =>
    simpa [encode] using g.no_final_zero hM
      (append_mem_star hx (replicate_letter_mem_star g.one m))
  | cons k p ih =>
    have hp := append_mem_star
      (append_mem_star hx (replicate_letter_mem_star g.one m)) (mem_star_of_mem g.pair)
    simpa only [encode, List.flatMap_cons, edge, List.append_assoc, List.cons_append,
      List.nil_append] using ih hp k

/-- The extension of a prefix may depend on the edge under consideration. -/
theorem Guards.no_internal_cut (g : Guards M a b r) (hM : IsUniquelyDecodable M)
    (p : List ℕ) (k : ℕ) (he : x ++ edge a b k ++ encode a b p ∈ Products M)
    (hlo : 0 < i) (hhi : i < (edge a b k).length) :
    x ++ (edge a b k).take i ∉ Products M := by
  intro hc
  have hi : i ≤ k + 1 := by simp [edge] at hhi; omega
  have ed : (edge a b k).drop i = List.replicate (k - (i-1)) b ++ [a] := by
    cases i with
    | zero => omega
    | succ i =>
      change (List.replicate k b ++ [a]).drop i = _
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
      simp
  apply g.no_unaligned_suffix hM hc (k - (i-1)) p
  rw [List.append_assoc (x ++ _), ← ed, List.append_assoc x, List.take_append_drop]
  exact he

/-- Every intermediate edge prefix of a tested segment admits a continuation. -/
def Extendible (M : Set (List α)) (a b : α) (x : List α) (p : List ℕ) : Prop :=
  ∀ s n t, p = s ++ n :: t → ∃ q, x ++ encode a b s ++ edge a b n ++ encode a b q ∈ Products M

/-- Full alignment in the tested interval, without any condition on its suffix. -/
theorem Guards.alignment (g : Guards M a b r) (hM : IsUniquelyDecodable M)
    {p : List ℕ} (he : Extendible M a b x p) (hi : i ≤ (encode a b p).length)
    (hc : x ++ (encode a b p).take i ∈ Products M) :
    ∃ s t, p = s ++ t ∧ (encode a b s).length = i := by
  induction p generalizing x i with
  | nil =>
    simp [encode] at hi
    exact ⟨[], [], rfl, hi.symm⟩
  | cons n p ih =>
    have en : encode a b (n :: p) = edge a b n ++ encode a b p := rfl
    rw [en] at hc hi
    by_cases h0 : i = 0
    · exact ⟨[], n :: p, rfl, h0.symm⟩
    by_cases hl : i < (edge a b n).length
    · obtain ⟨q, hq⟩ := he [] n p rfl
      have hq' : x ++ edge a b n ++ encode a b q ∈ Products M := by simpa [encode] using hq
      rw [List.take_append_of_le_length hl.le] at hc
      exact (g.no_internal_cut hM q n hq' (Nat.pos_of_ne_zero h0) hl hc).elim
    have hei : Extendible M a b (x ++ edge a b n) p := by
      intro s k t hst
      obtain ⟨q, hq⟩ := he (n :: s) k t (by simp [hst])
      exact ⟨q, by simpa [encode] using hq⟩
    rw [List.take_append, List.take_of_length_le (Nat.le_of_not_gt hl),
      ← List.append_assoc] at hc
    rw [List.length_append] at hi
    obtain ⟨s,t,hs,ei⟩ := ih hei (by omega) hc
    refine ⟨n :: s, t, by simp [hs], ?_⟩
    change (edge a b n ++ encode a b s).length = i
    rw [List.length_append]
    omega


theorem Cut.take (hc : Cut M w i) : w.take i ∈ Products M := by
  obtain ⟨x, y, hx, _, rfl, rfl⟩ := hc
  rwa [List.take_append_length]

theorem Cut.drop (hc : Cut M w i) : w.drop i ∈ Products M := by
  obtain ⟨x, y, _, hy, rfl, rfl⟩ := hc
  rwa [List.drop_left]

theorem Cut.of_append (hc : Cut M (x ++ y) x.length) : x ∈ Products M ∧ y ∈ Products M := by
  exact ⟨by simpa using hc.take, by simpa using hc.drop⟩

theorem Guards.align_segment (g : Guards M a b r) (hM : IsUniquelyDecodable M)
    {p : List ℕ} (he : Extendible M a b x p)
    (hc : Cut M (x ++ encode a b p ++ y) i)
    (lo : x.length ≤ i) (hi : i ≤ x.length + (encode a b p).length) :
    ∃ s t, p = s ++ t ∧ x.length + (encode a b s).length = i := by
  have hp := hc.take
  rw [List.take_append_of_le_length (by simpa using hi), List.take_append,
    List.take_of_length_le lo] at hp
  obtain ⟨s,t,hs,ei⟩ := g.alignment hM he (by omega) hp
  exact ⟨s,t,hs, by omega⟩

theorem Extendible.of_product {p q : List ℕ}
    (h : x ++ encode a b p ++ encode a b q ∈ Products M) : Extendible M a b x p := by
  rintro s n t rfl
  refine ⟨t ++ q, ?_⟩
  simpa [encode] using h

/-- This covers in particular the test segment lying in a longer prescribed
path product, with arbitrary readable padding on the left. -/
theorem Extendible.of_path {p q : List ℕ} (hx : x ∈ Products M)
    (h : encode a b (p ++ q) ∈ Products M) : Extendible M a b x p := by
  apply Extendible.of_product (q := q)
  rw [List.append_assoc, ← encode_append]
  exact append_mem_star hx h

/-- Reversal of the full code. -/
def backward (M : Set (List α)) : Set (List α) := {u | u.reverse ∈ M}

private theorem back_list {l : List (List α)} (hl : ∀ u ∈ l, u ∈ backward M) :
    ∀ v ∈ (l.map List.reverse).reverse, v ∈ M := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
  exact hl _ hu

theorem backward_code (hM : IsUniquelyDecodable M) :
    IsUniquelyDecodable (backward M) := by
  intro l m hl hm he
  have h := hM _ _ (back_list hl) (back_list hm) (by
    simpa [List.reverse_flatten] using congrArg List.reverse he)
  simpa [List.map_reverse, Function.comp_def] using
    congrArg (fun t => t.reverse.map List.reverse) h

theorem backward_products : w ∈ Products (backward M) ↔ w.reverse ∈ Products M := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, back_list hl, by simp [List.reverse_flatten]⟩
  rintro ⟨l, hl, he⟩
  refine ⟨(l.map List.reverse).reverse, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    change u.reverse.reverse ∈ M
    simpa using hl u hu
  · simpa [List.reverse_flatten] using congrArg List.reverse he

theorem backward_path {p : List ℕ} :
    encode a b p ∈ Products (backward M) ↔ encode a b p.reverse ∈ Products M := by
  rw [backward_products, encode_reverse]

/-- Every letter position in a product belongs to a generator. -/
theorem block_at (hw : w ∈ Products M) (hj : j < w.length) :
    ∃ i u, Block M w u i ∧ i ≤ j ∧ j < i + u.length := by
  obtain ⟨l, hl, rfl⟩ := hw
  induction l generalizing j with
  | nil => simp at hj
  | cons u l ih =>
    have hu := hl u List.mem_cons_self
    have hl' : ∀ v ∈ l, v ∈ M := fun v hv => hl v (List.mem_cons_of_mem u hv)
    rw [List.flatten_cons, List.length_append] at hj
    by_cases h : j < u.length
    · exact ⟨0, u, ⟨[], l.flatten, nil_mem_star _, hu, ⟨l, hl', rfl⟩,
        by simp, rfl⟩, Nat.zero_le _, by simpa⟩
    obtain ⟨i, v, ⟨x,y,hx,hv,hy,hw,rfl⟩,hi,hj⟩ := ih (j := j - u.length) hl' (by omega)
    exact ⟨u.length + x.length, v,
      ⟨u ++ x, y, append_mem_star (mem_star_of_mem hu) hx, hv, hy,
        by simp [hw], List.length_append⟩, by omega, by omega⟩

theorem Block.mem (h : Block M w u i) : u ∈ M := by
  obtain ⟨_,_,_,hu,_⟩ := h
  exact hu

theorem Block.identify (h : Block M w u i) (he : w = x ++ v ++ y)
    (hx : x.length = i) (hu : v.length = u.length) : v = u := by
  obtain ⟨p,q,_,_,_,hw,hp⟩ := h
  have e := he.symm.trans hw
  rw [List.append_assoc, List.append_assoc p] at e
  exact ((List.append_eq_append_iff_of_size_eq_left hu).mp
    ((List.append_eq_append_iff_of_size_eq_left (hx.trans hp.symm)).mp e).2).1

theorem Block.coincide (hM : IsUniquelyDecodable M) {k : ℕ}
    (hu : Block M w u i) (hv : Block M w v j)
    (hli : i ≤ k) (hhi : k < i + u.length) (hlj : j ≤ k) (hhj : k < j + v.length) :
    i = j ∧ u = v := by
  have hij : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hu.no_crossing hM hv.left hij (by omega)).elim
    · exact hij
    · exact (hv.no_crossing hM hu.left hij (by omega)).elim
  have huv : u.length = v.length := by
    rcases lt_trichotomy u.length v.length with huv | huv | huv
    · exact (hv.no_crossing hM hu.right (by omega) (by omega)).elim
    · exact huv
    · exact (hu.no_crossing hM hv.right (by omega) (by omega)).elim
  obtain ⟨x,y,_,_,_,hw,hx⟩ := hu
  exact ⟨hij, hv.identify hw (hx.trans hij) huv⟩


/-- Two cuts in a uniquely decoded word extract the intervening product.
All four hypotheses are needed in general, since a code need not be prefix-free. -/
theorem between_cuts (hM : IsUniquelyDecodable M) (hx : x ∈ Products M)
    (hy : y ∈ Products M) (hxu : x ++ u ∈ Products M) (huy : u ++ y ∈ Products M) :
    u ∈ Products M := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨s,hs,rfl⟩ := hy
  obtain ⟨q,hq,hq'⟩ := hxu
  obtain ⟨r,hr,hr'⟩ := huy
  have he : p ++ r = q ++ s := hM _ _
    (fun z hz => (List.mem_append.mp hz).elim (hp z) (hr z))
    (fun z hz => (List.mem_append.mp hz).elim (hq z) (hs z))
    (by rw [List.flatten_append, List.flatten_append, hq', hr', List.append_assoc])
  rcases List.append_eq_append_iff.mp he with ⟨t, rfl, _⟩ | ⟨t, rfl, _⟩
  · rw [List.flatten_append, List.append_cancel_left_eq] at hq'
    exact ⟨t, fun z hz => hq z (List.mem_append_right _ hz), hq'⟩
  · have hl := congrArg List.length hq'
    simp only [List.flatten_append, List.length_append] at hl
    have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hu]
    exact nil_mem_star _

theorem pow_length (u : List α) (n : ℕ) : (wordPow u n).length = n * u.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [wordPow_succ, List.length_append, ih, Nat.succ_mul]

theorem pow_flatten (u : List α) (n : ℕ) :
    (List.replicate n u).flatten = wordPow u n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih, wordPow_succ']

theorem pow_readable (hu : u ∈ M) (n : ℕ) : wordPow u n ∈ Products M :=
  ⟨_, fun _ hz => (List.eq_of_mem_replicate hz).symm ▸ hu, pow_flatten u n⟩

/-- Two generator powers of the same word have the same exponent. -/
theorem order_unique (hM : IsUniquelyDecodable M) {m n : ℕ}
    (hm : wordPow u m ∈ M) (hn : wordPow u n ∈ M) : m = n := by
  have h : List.replicate m (wordPow u n) = List.replicate n (wordPow u m) := by
    refine hM _ _ ?_ ?_ ?_
    · intro z hz
      rwa [List.eq_of_mem_replicate hz]
    · intro z hz
      rwa [List.eq_of_mem_replicate hz]
    · rw [pow_flatten, pow_flatten, wordPow_mul, wordPow_mul, Nat.mul_comm]
  simpa only [List.length_replicate] using congrArg List.length h

theorem rigid_order (hM : IsUniquelyDecodable M) {n : ℕ}
    (hu : u ∈ M) (hn : wordPow u n ∈ M) : n = 1 :=
  order_unique hM hn (by rwa [wordPow_one])

/-- Once a sufficiently long window of an inner test is cut at a single
phase, two consecutive cuts exhibit its order. The window can start and
finish arbitrarily far inside the test. -/
theorem signal_order (hM : IsUniquelyDecodable M) {B n : ℕ}
    (bound : ∀ v ∈ M, v.length ≤ B)
    (hw : x ++ wordPow u n ++ y ∈ Products M) (long : 2 * B < n * u.length)
    (phase : ∀ i, Cut M (x ++ wordPow u n ++ y) i → x.length ≤ i →
      i ≤ x.length + n * u.length → ∃ k ≤ n, i = x.length + k * u.length) :
    ∃! m, 0 < m ∧ wordPow u m ∈ M := by
  obtain ⟨i,v,hv,ilo,ihi⟩ := block_at hw (j := x.length + B)
    (by simp only [List.length_append, pow_length]; omega)
  have := bound v hv.mem
  obtain ⟨a, _, ha⟩ := phase _ hv.left (by omega) (by omega)
  obtain ⟨b, hb, h⟩ := phase _ hv.right (by omega) (by omega)
  have hab : a < b := by
    by_contra! hle
    have := Nat.mul_le_mul_right u.length hle
    omega
  have hl : (b - a) * u.length = v.length := by
    have h' := Nat.add_mul a (b - a) u.length
    rw [Nat.add_sub_of_le hab.le] at h'
    omega
  have eq : x ++ wordPow u n ++ y =
      (x ++ wordPow u a) ++ wordPow u (b-a) ++ (wordPow u (n-b) ++ y) := by
    simp only [List.append_assoc]
    rw [← List.append_assoc (wordPow u a), ← wordPow_add, Nat.add_sub_of_le hab.le,
      ← List.append_assoc (wordPow u b), ← wordPow_add, Nat.add_sub_of_le hb]
  have eg := hv.identify eq (by rw [List.length_append, pow_length, ha])
    (by rw [pow_length, hl])
  have hg : wordPow u (b-a) ∈ M := eg.symm ▸ hv.mem
  exact ⟨_, ⟨by omega, hg⟩, fun m hm => order_unique hM hm.2 hg⟩


/-- Locate a generator of a prescribed run at an arbitrary letter position. -/
theorem power_block (hx : x ∈ Products M) (hu : u ∈ M) (hy : y ∈ Products M)
    {n : ℕ} (lo : x.length ≤ j) (hi : j < x.length + n * u.length) :
    ∃ k < n, Block M (x ++ wordPow u n ++ y) u (x.length + k * u.length) ∧
      x.length + k * u.length ≤ j ∧ j < x.length + k * u.length + u.length := by
  induction n generalizing x with
  | zero => simp at hi; omega
  | succ n ih =>
    rw [wordPow_succ', ← List.append_assoc]
    by_cases h : j < x.length + u.length
    · refine ⟨0, Nat.succ_pos _, ?_, by simpa, by simpa⟩
      simp only [Nat.zero_mul, Nat.add_zero]
      exact ⟨x, _, hx, hu, append_mem_star (pow_readable hu n) hy, by simp, rfl⟩
    rw [Nat.succ_mul] at hi
    obtain ⟨k, hk, hb, hl, hr⟩ :=
      ih (append_mem_star hx (mem_star_of_mem hu)) (by rw [List.length_append]; omega)
        (by rw [List.length_append]; omega)
    refine ⟨k+1, Nat.succ_lt_succ hk, ?_⟩
    rw [show x.length + (k+1) * u.length = (x ++ u).length + k * u.length by
      rw [List.length_append, Nat.succ_mul]; omega]
    exact ⟨hb, hl, hr⟩

theorem rigid_cuts (hM : IsUniquelyDecodable M) (hx : x ∈ Products M)
    (hu : u ∈ M) (hy : y ∈ Products M) {n : ℕ}
    (hc : Cut M (x ++ wordPow u n ++ y) j)
    (lo : x.length ≤ j) (hi : j ≤ x.length + n * u.length) :
    ∃ k ≤ n, j = x.length + k * u.length := by
  rcases hi.eq_or_lt with he | h
  · exact ⟨n, le_rfl, he⟩
  obtain ⟨k,hk,hb,hl,hr⟩ := power_block hx hu hy lo h
  rcases hl.eq_or_lt with he | h'
  · exact ⟨k,hk.le,he.symm⟩
  · exact (hb.no_crossing hM hc h' hr).elim

/-- At each phase other than that of the repeated rigid turn, any proposed
splice to a readable continuation is impossible. Interchanging which of
the two pieces is prescribed gives the prefix substitution test. -/
theorem rigid_splice (hM : IsUniquelyDecodable M) (hx : x ∈ Products M)
    (hu : u ∈ M) (hy : y ∈ Products M) {s t : List α} {n : ℕ}
    (hs : s ∈ Products M) (ht : t ∈ Products M) (e : s ++ t = x ++ wordPow u n ++ y)
    (lo : x.length ≤ s.length) (hi : s.length ≤ x.length + n * u.length)
    (off : (s.length - x.length) % u.length ≠ 0) : False := by
  obtain ⟨k, _, hk⟩ := rigid_cuts hM hx hu hy ⟨s,t,hs,ht,e.symm,rfl⟩ lo hi
  exact off (by rw [hk, Nat.add_sub_cancel_left, Nat.mul_mod_left])

/-- Readability is preserved by cutting out the interval between a proposed
earlier splice and a later retained cut. -/
theorem retain_cut (hM : IsUniquelyDecodable M)
    {s : List α} (hs : s ∈ Products M) (hx : x ∈ Products M)
    (hy : y ∈ Products M) (hxu : x ++ u ∈ Products M) (huy : u ++ y ∈ Products M) :
    Cut M (s ++ u ++ y) (s.length + u.length) :=
  ⟨s ++ u, y, append_mem_star hs (between_cuts hM hx hy hxu huy), hy, rfl,
    List.length_append⟩

end CodeCompletion.Reading
