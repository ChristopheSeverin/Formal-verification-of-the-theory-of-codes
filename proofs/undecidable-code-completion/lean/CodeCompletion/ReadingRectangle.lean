module

public import CodeCompletion.Reading

/-!
# From cuts in the central tests to exact-one equations

A side of a test is recorded in its local direction. The same proofs apply to
the right of the connector by reading over the reversed code. The hypotheses
on the tests are stated explicitly: an entry can be prolonged at a designated
outer phase, the signal orders have been obtained, and the two designated
cuts exist on each side of the sufficiently long tests.

A summand is indexed by the two signals and the two mask residues. For
uniqueness we prolong just two competing readings to common lengths. This
avoids a choice of uniform representatives for all the mask and matrix entries.
-/

@[expose] public section
namespace CodeCompletion.Reading

open SmallestNoncompletable InformationTheory ThreeWordCodes

variable {α H G : Type*} {M : Set (List α)} {x y w : List α}

/-- A test row in local coordinates. The front ends just after the transfer
edge. A source starts at the outer copy of a signal, with a variable delay.
The two arcs to and from the inner signal concatenate to one turn. -/
structure Row (α H : Type*) where
  front : ℕ → List α
  source : H → ℕ → List α
  turn : List α
  first : H → List α
  last : H → List α
  split : ∀ h, turn = first h ++ last h
  early : ∀ h, (first h).length < turn.length
  distinct : Function.Injective fun h => (first h).length
  order : H → ℕ
  positive : ∀ h, 0 < order h

namespace Row

variable (S : Row α H)

def cycle (h : H) := S.last h ++ S.first h

def path (N k : ℕ) := S.front N ++ wordPow S.turn (k+1)

def start (N : ℕ) (h : H) (e : ℕ) :=
  S.front N ++ S.first h ++ wordPow (S.cycle h) e

def finish (h : H) (p : ℕ) := wordPow (S.cycle h) p ++ S.last h

/-- State the mask using actual transfer witnesses. -/
def Mask (M : Set (List α)) (h : H) (c : ℕ) : Prop :=
  ∃ d e, e % S.order h = c ∧
    S.source h d ++ S.first h ++ wordPow (S.cycle h) e ∈ Products M

/-- The order powers are generators. The entry and outer turns can
precede any fixed source once the front is sufficiently long. -/
structure Prepared (M : Set (List α)) : Prop where
  generator : ∀ h, wordPow (S.cycle h) (S.order h) ∈ M
  entry : ∀ h d, ∃ B, ∀ N ≥ B, ∃ z, z ∈ Products M ∧ S.front N = z ++ S.source h d

theorem cycle_length (h : H) : (S.cycle h).length = S.turn.length := by
  rw [S.split h, cycle, List.length_append, List.length_append, Nat.add_comm]

theorem path_split (N : ℕ) (h : H) (e p : ℕ) :
    S.path N (e+p) = S.start N h e ++ S.finish h p := by
  unfold path start finish cycle
  rw [S.split h, wordPow_succ, ← List.append_assoc (wordPow _ (e+p)),
    rotate_power, wordPow_add]
  simp only [List.append_assoc]

theorem path_run (N : ℕ) (h : H) (e v p : ℕ) :
    S.path N (e + S.order h * v + p) = S.start N h e ++
      wordPow (wordPow (S.cycle h) (S.order h)) v ++ S.finish h p := by
  rw [S.path_split N h, wordPow_mul]
  simp only [start, wordPow_add, List.append_assoc]

/-- At the two retained cuts the text is known, but their surrounding
generators and the distance between the cuts need not be known. -/
def Exposed (M : Set (List α)) (N k : ℕ) (y : List α) : Prop :=
  ∃ h d e p z, k = e + p ∧ S.front N = z ++ S.source h d ∧
    Cut M (S.path N k ++ y) z.length ∧
    Cut M (S.path N k ++ y) (S.start N h e).length

theorem extract (hM : IsUniquelyDecodable M) {N k : ℕ} (ht : S.Exposed M N k y) :
    ∃ h e p, k = e + p ∧ S.Mask M h (e % S.order h) ∧
      S.start N h e ∈ Products M ∧ S.finish h p ++ y ∈ Products M := by
  obtain ⟨h,d,e,p,z,rfl,hz,h₁,h₂⟩ := ht
  rw [S.path_split N h, List.append_assoc] at h₁ h₂
  obtain ⟨hs,hf⟩ := h₂.of_append
  refine ⟨h,e,p,rfl,⟨d,e,rfl,?_⟩,hs,hf⟩
  have he : S.start N h e = z ++
      (S.source h d ++ S.first h ++ wordPow (S.cycle h) e) := by
    simp [start,hz]
  rw [he, List.append_assoc] at h₁
  rw [he] at hs
  exact between_cuts hM h₁.of_append.1 hf hs h₁.of_append.2

/-- A signal together with a normalized mask residue. -/
abbrev Choice := (h : H) × Fin (S.order h)

/-- The generator covering a fixed position records the signal phase and
the residue of its turn number. -/
def Tracks (M : Set (List α)) (N E : ℕ) (r : S.Choice) (w : List α) : Prop :=
  ∃ i j u, i % S.order r.1 = r.2.val ∧
    j = (S.front N).length + (S.first r.1).length + i * S.turn.length ∧
    Block M w u j ∧ j ≤ (S.front N).length + E * S.turn.length ∧
    (S.front N).length + E * S.turn.length < j + u.length

theorem tracks_unique (hM : IsUniquelyDecodable M) {N E : ℕ} {a b : S.Choice}
    (ha : S.Tracks M N E a w) (hb : S.Tracks M N E b w) : a = b := by
  obtain ⟨h,c⟩ := a
  obtain ⟨g,d⟩ := b
  obtain ⟨i,j,u,hi,rfl,hu,hu₁,hu₂⟩ := ha
  obtain ⟨k,l,v,hk,rfl,hv,hv₁,hv₂⟩ := hb
  have he := (Block.coincide hM hu hv hu₁ hu₂ hv₁ hv₂).1
  change (S.front N).length + (S.first h).length + i * S.turn.length =
    (S.front N).length + (S.first g).length + k * S.turn.length at he
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_cancel_iff] at he
  have hf := congrArg (· % S.turn.length) he
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (S.early _)] at hf
  have h' := S.distinct hf
  subst g
  have ht := Nat.lt_of_le_of_lt (Nat.zero_le _) (S.early h)
  have ik : i = k := Nat.eq_of_mul_eq_mul_right ht (Nat.add_left_cancel he)
  subst k
  have cd : c = d := Fin.ext (hi.symm.trans hk)
  subst d
  rfl


/-- A mask witness can be used at every sufficiently large compatible
length. It then supports the prescribed signal blocks across turn E. -/
theorem prolong (hs : S.Prepared M) (a : S.Choice) (p : ℕ)
    (ha : S.Mask M a.1 a.2) :
    ∃ B, ∀ N E K : ℕ, B ≤ N → B ≤ E → E + B < K →
      K % S.order a.1 = (a.2.val + p) % S.order a.1 →
      ∀ y, S.finish a.1 p ++ y ∈ Products M →
        S.path N K ++ y ∈ Products M ∧ S.Tracks M N E a (S.path N K ++ y) := by
  obtain ⟨h,c⟩ := a
  obtain ⟨d,e,he,hde⟩ := ha
  obtain ⟨b,hb⟩ := hs.entry h d
  refine ⟨b+e+p+1, ?_⟩
  intro N E K hn hE hK hmod y hy
  change K % S.order h = (c.val + p) % S.order h at hmod
  change e % S.order h = c.val at he
  rw [← he, Nat.mod_add_mod] at hmod
  have hk : ∃ v, K = e + S.order h * v + p := by
    refine ⟨K / S.order h - (e+p) / S.order h, ?_⟩
    rw [Nat.mul_sub]
    have h₁ := Nat.mod_add_div K (S.order h)
    have h₂ := Nat.mod_add_div (e+p) (S.order h)
    omega
  obtain ⟨v,rfl⟩ := hk
  obtain ⟨z,hz,hz'⟩ := hb N (by omega)
  have hw : S.start N h e ∈ Products M := by
    simpa [start,hz'] using append_mem_star hz hde
  have hlen : (S.start N h e).length =
      (S.front N).length + (S.first h).length + e * S.turn.length := by
    simp only [start, List.length_append, pow_length, S.cycle_length]
  have hlen' : (wordPow (S.cycle h) (S.order h)).length = S.order h * S.turn.length := by
    rw [pow_length, S.cycle_length]
  have hlo : (S.start N h e).length ≤ (S.front N).length + E * S.turn.length := by
    have := Nat.mul_le_mul_right S.turn.length (show e + 1 ≤ E by omega)
    rw [Nat.succ_mul] at this
    have := S.early h
    omega
  have hhi : (S.front N).length + E * S.turn.length <
      (S.start N h e).length + v * (wordPow (S.cycle h) (S.order h)).length := by
    have hpos := Nat.lt_of_le_of_lt (Nat.zero_le _) (S.early h)
    have hlt : E < e + v * S.order h := by rw [Nat.mul_comm]; omega
    have := Nat.mul_lt_mul_of_pos_right hlt hpos
    rw [Nat.add_mul, Nat.mul_assoc] at this
    rw [hlen, hlen']
    omega
  have hg := hs.generator h
  obtain ⟨k,_,hu,h₁,h₂⟩ := power_block hw hg hy hlo hhi
  rw [S.path_run, List.append_assoc _ (S.finish h p)]
  refine ⟨append_mem_star (append_mem_star hw (pow_readable hg v)) hy,
    e + k * S.order h, _, _, ?_, ?_, hu, h₁,h₂⟩
  · exact (Nat.add_mul_mod_self_right _ _ _).trans he
  · change (S.start N h e).length + k * (wordPow _ _).length =
      (S.front N).length + (S.first h).length + (e + k * S.order h) * S.turn.length
    rw [hlen, hlen', Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- Every prescribed transfer witnesses a mask residue. -/
theorem initial_mask {h : H} {d e : ℕ}
    (ht : S.source h d ++ S.first h ++ wordPow (S.cycle h) e ∈ M) :
    S.Mask M h (e % S.order h) :=
  ⟨d,e,rfl,mem_star_of_mem ht⟩

end Row


variable (L : Row α H) (R : Row α G)

/-- One individual summand in the expanded rectangular equation. The
congruences specify the two central residues without truncated subtraction. -/
def Contributes (M : Set (List α)) (x : List α) (k l : ℕ)
    (t : L.Choice × R.Choice) : Prop :=
  L.Mask M t.1.1 t.1.2 ∧ R.Mask (backward M) t.2.1 t.2.2 ∧
  ∃ p q, (t.1.2.val + p) % L.order t.1.1 = k % L.order t.1.1 ∧
    (t.2.2.val + q) % R.order t.2.1 = l % R.order t.2.1 ∧
    L.finish t.1.1 p ++ x ++ (R.finish t.2.1 q).reverse ∈ Products M

/-- At sufficiently large lengths both sides have the requisite pair of cuts. -/
def CentralTests (M : Set (List α)) (x : List α) : Prop :=
  ∃ b : ℕ, ∀ N k l : ℕ, b ≤ N → b ≤ k → b ≤ l →
    L.Exposed M N k (x ++ (R.path N l).reverse) ∧
    R.Exposed (backward M) N l (x.reverse ++ (L.path N k).reverse)

/-- Shifting every argument by a common multiple preserves all its residues. -/
theorem large_argument [Fintype H] (k B : ℕ) :
    ∃ K ≥ B, ∀ h, K % L.order h = k % L.order h := by
  classical
  let P := ∏ h, L.order h
  have hp : 0 < P := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
    (fun h _ => (L.positive h).ne'))
  refine ⟨k + P * B, ?_, ?_⟩
  · have := Nat.mul_le_mul_right B hp
    rw [Nat.one_mul] at this
    omega
  · intro h
    obtain ⟨q,hq⟩ : L.order h ∣ P :=
      Finset.dvd_prod_of_mem L.order (Finset.mem_univ h)
    rw [hq, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem exists_contributor [Fintype H] [Fintype G] (hM : IsUniquelyDecodable M)
    (tests : CentralTests L R M x) (k l : ℕ) :
    ∃ t, Contributes L R M x k l t := by
  obtain ⟨b,hb⟩ := tests
  obtain ⟨K,hK,ek⟩ := large_argument L k b
  obtain ⟨J,hJ,ej⟩ := large_argument R l b
  obtain ⟨lt,rt⟩ := hb b K J le_rfl hK hJ
  obtain ⟨h,e,p,rfl,hl,hs,hf⟩ := L.extract hM lt
  obtain ⟨g,f,q,rfl,hr,ht,hg⟩ := R.extract (backward_code hM) rt
  refine ⟨(⟨h,⟨e % L.order h,Nat.mod_lt _ (L.positive h)⟩⟩,
    ⟨g,⟨f % R.order g,Nat.mod_lt _ (R.positive g)⟩⟩),
    hl,hr,p,q, (Nat.mod_add_mod _ _ _).trans (ek h), (Nat.mod_add_mod _ _ _).trans (ej g), ?_⟩
  apply between_cuts hM hs (backward_products.mp ht)
  · simpa only [L.path_split b h, List.reverse_append, List.reverse_reverse, List.append_assoc]
      using backward_products.mp hg
  · simpa only [R.path_split b g, List.reverse_append, List.append_assoc] using hf

/-- An individual contribution supplies two tracks, at any common turn E
sufficiently far from the two ends of the inner segments. -/
theorem contributor_tracks (hL : L.Prepared M) (hR : R.Prepared (backward M))
    {k l : ℕ} {a : L.Choice × R.Choice} (ca : Contributes L R M x k l a) :
    ∃ B, ∀ N E K J : ℕ, B ≤ N → B ≤ E → E+B < K → E+B < J →
      (∀ h, K % L.order h = k % L.order h) → (∀ g, J % R.order g = l % R.order g) →
      L.Tracks M N E a.1 (L.path N K ++ (x ++ (R.path N J).reverse)) ∧
      R.Tracks (backward M) N E a.2 (R.path N J ++ (x.reverse ++ (L.path N K).reverse)) := by
  obtain ⟨hl,hr,p,q,hp,hq,hc⟩ := ca
  obtain ⟨b,hb⟩ := L.prolong hL a.1 p hl
  obtain ⟨d,hd⟩ := R.prolong hR a.2 q hr
  refine ⟨b+d, ?_⟩
  intro N E K J hn he hk hj ek ej
  have left := hb N E K (by omega) (by omega) (by omega) ((ek _).trans hp.symm)
  have right := hd N E J (by omega) (by omega) (by omega) ((ej _).trans hq.symm)
  constructor
  · apply (left _ _).2
    have hc' : R.finish a.2.1 q ++ (x.reverse ++ (L.finish a.1.1 p).reverse) ∈
        Products (backward M) := by
      rw [backward_products]
      simpa using hc
    simpa using backward_products.mp (right _ hc').1
  · apply (right _ _).2
    rw [backward_products]
    simpa using (left (x ++ (R.finish a.2.1 q).reverse) (by simpa using hc)).1

/-- The expanded equation (R) for one pair of rows. A signal and its mask
residue on each side are counted separately, not the witnesses realizing
the same residue pair. -/
theorem rectangle [Fintype H] [Fintype G] (hM : IsUniquelyDecodable M)
    (hL : L.Prepared M) (hR : R.Prepared (backward M))
    (tests : CentralTests L R M x) (k l : ℕ) :
    ∃! t, Contributes L R M x k l t := by
  obtain ⟨a,ha⟩ := exists_contributor L R hM tests k l
  refine ⟨a,ha,?_⟩
  intro b hb
  obtain ⟨c,hc⟩ := contributor_tracks L R hL hR ha
  obtain ⟨d,hd⟩ := contributor_tracks L R hL hR hb
  let E := c+d
  obtain ⟨K,hK,ek⟩ := large_argument L k (2*E+1)
  obtain ⟨J,hJ,ej⟩ := large_argument R l (2*E+1)
  obtain ⟨al,ar⟩ := hc E E K J (by omega) (by omega) (by omega) (by omega) ek ej
  obtain ⟨bl,br⟩ := hd E E K J (by omega) (by omega) (by omega) (by omega) ek ej
  exact Prod.ext (L.tracks_unique hM bl al) (R.tracks_unique (backward_code hM) br ar)


/-- The periodic binary matrix, represented by its support. -/
def MatrixEntry (M : Set (List α)) (x : List α) (h : H) (g : G) (s t : ℤ) : Prop :=
  ∃ p q : ℕ, (p : ℤ) % L.order h = s % L.order h ∧ (q : ℤ) % R.order g = t % R.order g ∧
    L.finish h p ++ x ++ (R.finish g q).reverse ∈ Products M

theorem prescribed_origin (h : H) (g : G)
    (hx : L.last h ++ x ++ (R.last g).reverse ∈ M) : MatrixEntry L R M x h g 0 0 := by
  refine ⟨0,0,rfl,rfl,?_⟩
  simpa [Row.finish] using mem_star_of_mem hx

def Summand (M : Set (List α)) (x : List α) (k l : ℤ) (t : L.Choice × R.Choice) : Prop :=
  L.Mask M t.1.1 t.1.2 ∧ R.Mask (backward M) t.2.1 t.2.2 ∧
    MatrixEntry L R M x t.1.1 t.2.1 (k - t.1.2.val) (l - t.2.2.val)

theorem natural_representative [Fintype H] (k : ℤ) :
    ∃ K : ℕ, ∀ h, (K : ℤ) % L.order h = k % L.order h := by
  classical
  let P := ∏ h, L.order h
  have hp : 0 < P := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
    (fun h _ => (L.positive h).ne'))
  refine ⟨(k % (P : ℤ)).toNat, fun h => ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have hd : L.order h ∣ P := Finset.dvd_prod_of_mem L.order (Finset.mem_univ h)
  exact Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr hd)

private theorem shift_iff {k : ℤ} {K n : ℕ} (hk : (K : ℤ) % n = k % n) (p c : ℕ) :
    (p : ℤ) % n = (k - c) % n ↔ (c+p) % n = K % n := by
  rw [← Int.natCast_inj, Int.natCast_emod, Int.natCast_emod, Int.natCast_add, hk,
    ← Int.emod_sub_cancel_right (m := (c:ℤ) + p) (c : ℤ), add_sub_cancel_left]

noncomputable def indicator (P : Prop) : ℕ := by
  classical
  exact if P then 1 else 0

/-- The integer-indexed equality with one term per pair of signal residues. -/
theorem rectangle_sum [Fintype H] [Fintype G] (hM : IsUniquelyDecodable M)
    (hL : L.Prepared M) (hR : R.Prepared (backward M))
    (tests : CentralTests L R M x) (k l : ℤ) :
    ∑ t, indicator (Summand L R M x k l t) = 1 := by
  classical
  obtain ⟨K,hK⟩ := natural_representative L k
  obtain ⟨J,hJ⟩ := natural_representative R l
  have eq : Summand L R M x k l = Contributes L R M x K J := by
    funext t
    simp only [Summand, MatrixEntry, Contributes, shift_iff (hK _), shift_iff (hJ _)]
  rw [eq]
  obtain ⟨a,ha,hu⟩ := rectangle L R hM hL hR tests K J
  rw [Finset.sum_eq_single a]
  · simp [indicator, ha]
  · intro b _ hb
    have := mt (hu b) hb
    simp [indicator, this]
  · simp

end CodeCompletion.Reading
