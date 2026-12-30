module

public import CodeCompletion.ReadingRectangle

/-!
# Local tests for extracting the rectangle

At each unwanted phase a prescribed continuation or a substituted prefix
admits a reading whose generator straddles the proposed cut. At a wrong
pair of outer and inner phases both ends can be replaced while keeping
the interval between the proposed cuts. Here these alternatives are
statements purely about prescribed words. We prove that they suffice for
extraction, including in the reversed local coordinates.
-/

@[expose] public section
namespace CodeCompletion.Reading
open SmallestNoncompletable InformationTheory ThreeWordCodes

variable {α H G : Type*} {M : Set (List α)} {x y w u v : List α} {i j B r : ℕ} {a b : α}

theorem Cut.reverse (hc : Cut M w i) : Cut (backward M) w.reverse (w.length-i) := by
  obtain ⟨x,y,hx,hy,rfl,rfl⟩ := hc
  exact ⟨y.reverse,x.reverse,backward_products.mpr (by simpa),
    backward_products.mpr (by simpa), List.reverse_append, by simp⟩

theorem backward_twice (M : Set (List α)) : backward (backward M) = M := by
  ext u
  simp [backward]

theorem backward_bound (bound : ∀ v ∈ M, v.length ≤ B) :
    ∀ v ∈ backward M, v.length ≤ B := by
  intro v hv
  simpa using bound v.reverse hv

/-- The window covers the encoded cycle edges under consideration. -/
structure Window (a b : α) (w : List α) where
  pre : List α
  post : List α
  edges : List ℕ
  join : w = pre ++ encode a b edges ++ post

namespace Window
variable (W : Window a b w)

def Site (i : ℕ) : Prop :=
  ∃ s t, W.edges = s ++ t ∧ W.pre.length + (encode a b s).length = i

def Aligned (M : Set (List α)) : Prop :=
  ∀ i, Cut M w i → W.pre.length ≤ i →
    i ≤ W.pre.length + (encode a b W.edges).length → W.Site i

theorem align (guard : Guards M a b r) (hM : IsUniquelyDecodable M)
    (he : Extendible M a b W.pre W.edges) : W.Aligned M := by
  intro i hc hlo hhi
  exact guard.align_segment hM he (W.join ▸ hc) hlo hhi

/-- In a right-hand window the continuation is in the global orientation.
One must not assume the terminal guard is present in the reversed code. -/
theorem align_backward (guard : Guards M a b r) (hM : IsUniquelyDecodable M)
    (he : Extendible M a b W.post.reverse W.edges.reverse) : W.Aligned (backward M) := by
  intro i hc hlo hhi
  have hc' := hc.reverse
  have e : w.reverse = W.post.reverse ++ encode a b W.edges.reverse ++ W.pre.reverse := by
    conv => lhs; rw [W.join]
    simp [encode_reverse]
  rw [backward_twice, e] at hc'
  have len : w.length = W.pre.length + (encode a b W.edges).length + W.post.length := by
    conv => lhs; rw [W.join]
    simp only [List.length_append]
  obtain ⟨s,t,hs,h⟩ := guard.align_segment hM he hc'
    (by rw [List.length_reverse]; omega)
    (by rw [encode_reverse, List.length_reverse, List.length_reverse]; omega)
  have he' : W.edges = t.reverse ++ s.reverse := by
    simpa using congrArg List.reverse hs
  rw [List.length_reverse] at h
  have hi : i ≤ w.length := by omega
  rw [he', encode_append, encode_reverse, encode_reverse, List.length_append,
    List.length_reverse,List.length_reverse] at len
  refine ⟨t.reverse,s.reverse,he',?_⟩
  rw [encode_reverse,List.length_reverse]
  omega

/-- No limit or compactness argument is needed to find a deep cut. -/
theorem site_cut (bound : ∀ v ∈ M, v.length ≤ B)
    (long : B < (encode a b W.edges).length) (align : W.Aligned M)
    (hw : w ∈ Products M) : ∃ i, W.Site i ∧ Cut M w i := by
  have len : w.length = W.pre.length + (encode a b W.edges).length + W.post.length := by
    conv => lhs; rw [W.join]
    simp only [List.length_append]
  obtain ⟨i,u,hu,hl,hr⟩ := block_at hw (j := W.pre.length) (by omega)
  have := bound u hu.mem
  exact ⟨_, align _ hu.right (by omega) (by omega), hu.right⟩

end Window

/-- A reading that crosses a specified position with one block. -/
def Crosses (M : Set (List α)) (w : List α) (i : ℕ) : Prop :=
  ∃ j u, Block M w u j ∧ j < i ∧ i < j + u.length

theorem Crosses.not_cut (hb : Crosses M w i) (hM : IsUniquelyDecodable M) :
    ¬ Cut M w i := by
  obtain ⟨_,_,hu,hl,hr⟩ := hb
  exact fun hc => hu.no_crossing hM hc hl hr

/-- A rigid turn with a misaligned join supplies such a reading. -/
theorem rigid_crosses (hx : x ∈ Products M) (hu : u ∈ M) (hy : y ∈ Products M)
    {n : ℕ} (e : w = x ++ wordPow u n ++ y) (lo : x.length ≤ i)
    (hi : i < x.length + n * u.length) (off : (i - x.length) % u.length ≠ 0) :
    Crosses M w i := by
  obtain ⟨k,_,hb,hl,hr⟩ := power_block hx hu hy lo hi
  rw [e]
  refine ⟨_,_,hb,hl.lt_of_ne ?_,hr⟩
  rintro rfl
  exact off (by simp)

/-- Either keep the prefix and extend along a probe, or keep the suffix
and switch to a different entry. -/
def Obstruction (M : Set (List α)) (w : List α) (i : ℕ) : Prop :=
  (∃ z, z ∈ Products M ∧ Crosses M (w.take i ++ z) i) ∨
  (∃ z, z ∈ Products M ∧ Crosses M (z ++ w.drop i) z.length)

theorem Obstruction.not_cut (ho : Obstruction M w i) (hM : IsUniquelyDecodable M) :
    ¬ Cut M w i := by
  intro hc
  rcases ho with ⟨z,hz,hb⟩ | ⟨z,hz,hb⟩
  · have h := hc.take
    obtain ⟨p,q,_,_,rfl,rfl⟩ := hc
    exact hb.not_cut hM ⟨_,_,h,hz,rfl,by simp⟩
  · exact hb.not_cut hM ⟨_,_,hz,hc.drop,rfl,rfl⟩

/-- A wrong outer copy may require changing both sides of the interval. -/
def PairObstruction (M : Set (List α)) (w : List α) (i j : ℕ) : Prop :=
  ∃ p u q s t, w = p ++ u ++ q ∧ p.length = i ∧ (p ++ u).length = j ∧
    s ∈ Products M ∧ t ∈ Products M ∧ Crosses M (s ++ u ++ t) (s ++ u).length

theorem PairObstruction.not_cuts (ho : PairObstruction M w i j)
    (hM : IsUniquelyDecodable M) (hi : Cut M w i) (hj : Cut M w j) : False := by
  obtain ⟨p,u,q,s,t,rfl,rfl,rfl,hs,ht,hb⟩ := ho
  rw [List.append_assoc] at hi
  have hu := between_cuts hM hi.of_append.1 hj.of_append.2 hj.of_append.1 hi.of_append.2
  exact hb.not_cut hM ⟨_,_,append_mem_star hs hu,ht,rfl,rfl⟩


/-- A signal test consists of a long readable word and an aligned window
of complete turns at the chosen signal. Away from the signal there are
explicit obstructions. -/
def SignalTest (M : Set (List α)) (a b : α) (B : ℕ) (u : List α) : Prop :=
  ∃ (w : List α) (W : Window a b w) (n : ℕ),
    w ∈ Products M ∧ W.Aligned M ∧ encode a b W.edges = wordPow u n ∧
    2 * B < n * u.length ∧
    ∀ i, W.Site i → Obstruction M w i ∨ ∃ k ≤ n, i = W.pre.length + k * u.length

theorem SignalTest.order (ht : SignalTest M a b B u) (hM : IsUniquelyDecodable M)
    (bound : ∀ v ∈ M, v.length ≤ B) :
    ∃! n, 0 < n ∧ wordPow u n ∈ M := by
  obtain ⟨w,W,n,hw,ha,he,hl,hr⟩ := ht
  have hw' : w = W.pre ++ wordPow u n ++ W.post := W.join.trans (by rw [he])
  apply signal_order hM bound (show W.pre ++ wordPow u n ++ W.post ∈ Products M by rwa [← hw']) hl
  intro i hc hlo hhi
  have hc' : Cut M w i := hw'.symm ▸ hc
  exact (hr i (ha _ hc' hlo (by rwa [he,pow_length]))).resolve_left
    (fun h => h.not_cut hM hc')

namespace Row

variable (S : Row α H)

/-- The inner window singles out a signal and the outer window then singles
out its designated copy. No cut is assumed at any of the candidate sites. -/
def Windows (M : Set (List α)) (a b : α) (B N k : ℕ) (y : List α) : Prop :=
  ∃ outer inner : Window a b (S.path N k ++ y),
    outer.Aligned M ∧ inner.Aligned M ∧
    B < (encode a b outer.edges).length ∧ B < (encode a b inner.edges).length ∧
    ∀ j, inner.Site j → Obstruction M (S.path N k ++ y) j ∨
      ∃ h e p, k = e + p ∧ (S.start N h e).length = j ∧
        ∀ i, outer.Site i → Obstruction M (S.path N k ++ y) i ∨
          PairObstruction M (S.path N k ++ y) i j ∨
          ∃ d z, S.front N = z ++ S.source h d ∧ z.length = i

theorem expose (hM : IsUniquelyDecodable M) (bound : ∀ v ∈ M, v.length ≤ B)
    {N k : ℕ} (ht : S.Windows M a b B N k y) (hw : S.path N k ++ y ∈ Products M) :
    S.Exposed M N k y := by
  obtain ⟨o,t,ho,ht,lo,lt,hr⟩ := ht
  obtain ⟨j,hj,hc⟩ := t.site_cut bound lt ht hw
  obtain ⟨h,e,p,hk,rfl,ho'⟩ := (hr j hj).resolve_left (fun h => h.not_cut hM hc)
  obtain ⟨i,hi,hd⟩ := o.site_cut bound lo ho hw
  obtain ⟨d,z,hz,rfl⟩ := ((ho' i hi).resolve_left
    (fun h => h.not_cut hM hd)).resolve_left (fun h => h.not_cuts hM hd hc)
  exact ⟨h,d,e,p,z,hk,hz,hd,hc⟩

/-- An entry followed by an arbitrary number of rigid outer turns is enough
to realize the front-prefix condition used by the counting argument. -/
theorem entry_of_turns (h : H) (z : ℕ → List α) (u : List α) (cost : ℕ)
    (hu : u ∈ M) (hz : ∀ N ≥ cost, z N ∈ Products M)
    (he : ∀ N d m, N = cost + d + m →
      S.front N = z N ++ wordPow u m ++ S.source h d) :
    ∀ d, ∃ B, ∀ N ≥ B, ∃ v, v ∈ Products M ∧ S.front N = v ++ S.source h d := by
  intro d
  refine ⟨cost+d, fun N hN => ?_⟩
  exact ⟨_,append_mem_star (hz N (by omega)) (pow_readable hu (N - (cost+d))),
    he _ _ _ (by omega)⟩

/-- Changing the orders has no effect on a test or its prescribed cut
positions. The selected orders enter only in the extracted equations. -/
def withOrders (n : H → ℕ) (hp : ∀ h, 0 < n h) : Row α H :=
  {S with order := n, positive := hp}

def Entries (M : Set (List α)) : Prop :=
  ∀ h d, ∃ B, ∀ N ≥ B, ∃ z, z ∈ Products M ∧ S.front N = z ++ S.source h d

theorem prepare (hM : IsUniquelyDecodable M) (bound : ∀ v ∈ M, v.length ≤ B)
    (entry : S.Entries M) (tests : ∀ h, SignalTest M a b B (S.cycle h)) :
    ∃ n hp, (S.withOrders n hp).Prepared M := by
  have hg (h : H) := ((tests h).order hM bound).exists
  choose n hn using hg
  exact ⟨n, fun h => (hn h).1, fun h => (hn h).2, entry⟩

end Row

variable (L : Row α H) (R : Row α G)

/-- Obligations on the central windows after all phase alternatives have
been specified. The two sides of the test are represented in local order. -/
def WindowTests (M : Set (List α)) (a b : α) (B : ℕ) (x : List α) : Prop :=
  ∃ c : ℕ, ∀ N k l : ℕ, c ≤ N → c ≤ k → c ≤ l →
    L.Windows M a b B N k (x ++ (R.path N l).reverse) ∧
    R.Windows (backward M) a b B N l (x.reverse ++ (L.path N k).reverse)

/-- Obtain the two pairs of cuts by synchronization and the local tests. -/
theorem central_of_windows (hM : IsMaximalCode M) (hab : a ≠ b) (hb : [b] ∈ M)
    (hB : 0 < B) (bound : ∀ v ∈ M, v.length ≤ B)
    (left : ∀ N, ∃ p, L.front N = List.replicate N b ++ p)
    (right : ∀ N, ∃ q, R.front N = List.replicate N b ++ q)
    (tests : WindowTests L R M a b B x) : CentralTests L R M x := by
  obtain ⟨c,hc⟩ := tests
  refine ⟨B+c,?_⟩
  intro N k l hN hk hl
  obtain ⟨hl,hr⟩ := hc N k l (by omega) (by omega) (by omega)
  obtain ⟨p,hp⟩ := left N
  obtain ⟨q,hq⟩ := right N
  have hw : L.path N k ++ (x ++ (R.path N l).reverse) ∈ Products M := by
    have := sync_of_maximal hM hab hb (N := N) (by omega)
      (fun v hv => (bound v hv).trans (by omega))
      (p ++ wordPow L.turn (k+1) ++ x ++ (q ++ wordPow R.turn (l+1)).reverse)
    simpa [Row.path,hp,hq] using this
  refine ⟨L.expose hM.1 bound hl hw, R.expose (backward_code hM.1)
    (backward_bound bound) hr ?_⟩
  rw [backward_products]
  simpa using hw

/-- Necessity for a pair of rows under the local word obligations. Orders
are inferred from the signal tests, with no supplied periodic solution. -/
theorem rectangle_of_tests [Fintype H] [Fintype G]
    (hM : IsMaximalCode M) (hab : a ≠ b) (hb : [b] ∈ M) (hB : 0 < B)
    (bound : ∀ v ∈ M, v.length ≤ B)
    (le : L.Entries M) (re : R.Entries (backward M))
    (ls : ∀ h, SignalTest M a b B (L.cycle h))
    (rs : ∀ g, SignalTest (backward M) a b B (R.cycle g))
    (left : ∀ N, ∃ p, L.front N = List.replicate N b ++ p)
    (right : ∀ N, ∃ q, R.front N = List.replicate N b ++ q)
    (tests : WindowTests L R M a b B x) :
    ∃ m hm n hn, (L.withOrders m hm).Prepared M ∧ (R.withOrders n hn).Prepared (backward M) ∧
      ∀ k l : ℤ, ∑ t, indicator (Summand (L.withOrders m hm) (R.withOrders n hn)
        M x k l t) = 1 := by
  obtain ⟨m,hm,hL⟩ := L.prepare hM.1 bound le ls
  obtain ⟨n,hn,hR⟩ := R.prepare (backward_code hM.1) (backward_bound bound) re rs
  have ht := central_of_windows L R hM hab hb hB bound left right tests
  exact ⟨m,hm,n,hn,hL,hR,rectangle_sum _ _ hM.1 hL hR ht⟩

end CodeCompletion.Reading
