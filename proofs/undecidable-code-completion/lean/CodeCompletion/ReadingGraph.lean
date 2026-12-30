module

public import CodeCompletion.ReadingSplice
public import CodeCompletion.Grid

/-!
# Finite windows in the spelled graph

The binary cut alignment test is applied in the global orientation.
Intervals, delays and masks are then described in local coordinates.
The middle run can be based at any phase, including a non-rigid signal.
-/

@[expose] public section
namespace CodeCompletion.Reading.Graph
open SmallestNoncompletable InformationTheory ThreeWordCodes Phase Kind

abbrev Text := List Bool
local notation "spelled" => encode false true

variable {P : Type} {M : Set Text} {x y w : Text}

/-- Specify the two arcs at each phase both before and after spelling. -/
structure Cycle (T : Turn Bool P) where
  raw : Turn ℕ P
  word : spelled raw.word = T.word
  first : ∀ r, spelled (raw.first r) = T.first r
  last : ∀ r, spelled (raw.last r) = T.last r
  names : ∀ u v, raw.word = u ++ v → v ≠ [] → ∃ r, u = raw.first r

/-- A readable extension on the global left suffices. For a test inspected
in reverse, this is a readable extension of the local suffix on its left. -/
def Ready (M : Set Text) (x u y : Text) : Prop :=
  (∃ r q, Guards M false true r ∧ x ++ u ++ spelled q ∈ Products M) ∨
  (∃ r q, Guards (backward M) false true r ∧ spelled q ++ u ++ y ∈ Products M)

theorem Ready.aligned (hM : IsUniquelyDecodable M) (W : Window false true w)
    (h : Ready M W.pre (spelled W.edges) W.post) : W.Aligned M := by
  rcases h with ⟨r,q,hg,hw⟩ | ⟨r,q,hg,hw⟩
  · exact W.align hg hM (Extendible.of_product hw)
  have he : W.post.reverse ++ spelled W.edges.reverse ++ spelled q.reverse ∈
      Products (backward M) := by
    rw [backward_products]
    simpa [ encode_reverse] using hw
  have ha := W.align_backward hg (backward_code hM) (Extendible.of_product he)
  rwa [backward_twice] at ha

theorem Ready.trim {u : Text} (h : Ready M x u y) (a c b : List ℕ)
    (e : u = spelled a ++ spelled c ++ spelled b) :
    Ready M (x ++ spelled a) (spelled c) (spelled b ++ y) := by
  subst u
  rcases h with ⟨r,q,hg,hw⟩ | ⟨r,q,hg,hw⟩
  · exact .inl ⟨r,b ++ q,hg,by simpa [ encode_append] using hw⟩
  · exact .inr ⟨r,q ++ a,hg,by simpa [ encode_append] using hw⟩

namespace Cycle

variable {T : Turn Bool P} (C : Cycle T)
variable (r : P) (E n F : ℕ)

theorem rotation : spelled (C.raw.atPhase r) = T.atPhase r := by
  rw [Turn.atPhase, encode_append]
  exact congrArg₂ List.append (C.last r) (C.first r)

theorem first_piece : spelled (C.raw.enter r E []) = wordPow T.word E ++ T.first r := by
  simp only [Turn.enter,List.nil_append,encode_append,Turn.spell_pow]
  rw [C.word, C.first]

theorem last_piece : spelled (C.raw.leave r F []) = T.last r ++ wordPow T.word F := by
  simp only [Turn.leave,List.append_nil,encode_append,Turn.spell_pow]
  rw [C.word, C.last]

/-- A window of n complete rotations starting after E turns and terminating
F turns before the final return arc has been consumed. -/
def middle (x y : Text) :
    Window false true (x ++ wordPow T.word (E+n+F+1) ++ y) where
  pre := T.enter r E x
  post := T.leave r F y
  edges := wordPow (C.raw.atPhase r) n
  join := by rw [Turn.spell_pow,C.rotation, T.insert]

theorem middle_length (x y : Text) :
    (spelled (C.middle r E n F x y).edges).length = n * T.word.length := by
  simp only [middle,Turn.spell_pow]
  rw [C.rotation,pow_length,T.atPhase_length]

theorem align (hM : IsUniquelyDecodable M)
    (h : Ready M x (wordPow T.word (E+n+F+1)) y) :
    (C.middle r E n F x y).Aligned M := by
  apply Ready.aligned hM
  have eq : wordPow T.word (E+n+F+1) =
      spelled (C.raw.enter r E []) ++ spelled (wordPow (C.raw.atPhase r) n) ++
      spelled (C.raw.leave r F []) := by
    rw [C.first_piece,C.last_piece,Turn.spell_pow,C.rotation]
    simpa [Turn.enter,Turn.leave] using (T.insert r E F [] [] n).symm
  have ht := h.trim _ _ _ eq
  rw [C.first_piece,C.last_piece] at ht
  simpa only [middle,Turn.enter,Turn.leave,List.append_assoc] using ht

theorem site {j : ℕ} (hj : (C.middle r E n F x y).Site j) :
    ∃ s e p, E+n+F = e+p ∧ E ≤ e ∧ F ≤ p ∧ j = (T.enter s e x).length := by
  obtain ⟨u,v,hu,hj⟩ := hj
  change (T.enter r E x).length + (spelled u).length = j at hj
  change wordPow (C.raw.atPhase r) n = u ++ v at hu
  let a := C.raw.enter r E []
  let b := C.raw.leave r F []
  have hfull : wordPow C.raw.word (E+n+F+1) = (a ++ u) ++ (v ++ b) := by
    have := (C.raw.insert r E F [] [] n).symm
    rw [hu] at this
    simpa only [a,b,List.nil_append,List.append_nil,List.append_assoc] using this
  have hlast : b ≠ [] := by
    intro he
    have hl := C.raw.early r
    have hr := congrArg List.length (C.raw.split r)
    rw [List.length_append] at hr
    simp [b,Turn.leave] at he
    rw [he.1] at hr
    simp at hr
    omega
  obtain ⟨e,p,l,m,hep,hm,hn,hpre,_⟩ := split_turn hfull (by simp [hlast])
  obtain ⟨s,rfl⟩ := C.names _ _ hm hn
  have hp := congrArg spelled hpre
  unfold a at hp
  rw [encode_append,encode_append,Turn.spell_pow, C.word,C.first_piece,C.first] at hp
  have hlen := congrArg List.length hp
  simp only [List.length_append,pow_length] at hlen
  have hbound : (spelled u).length ≤ n * T.word.length := by
    have h := C.middle_length r E n F x y
    change (spelled (wordPow (C.raw.atPhase r) n)).length = _ at h
    rw [hu,encode_append,List.length_append] at h
    omega
  have he : E ≤ e := by
    by_contra! h
    have := Nat.mul_le_mul_right T.word.length (show e+1 ≤ E by omega)
    rw [Nat.succ_mul] at this
    have := T.early s
    omega
  have hF : F ≤ p := by
    by_contra! h
    have := Nat.mul_le_mul_right T.word.length (show E+n+1 ≤ e by omega)
    rw [Nat.succ_mul,Nat.add_mul] at this
    have := T.early r
    omega
  rw [T.enter_length] at hj
  exact ⟨s,e,p,hep,he,hF,by rw [T.enter_length];omega⟩

end Cycle


variable {I H J G V : Type} {A : Grid.Axis I H}

def inc (A : Grid.Axis I H) (i : I) (h : H) := h ∈ A.row i

/-- One local half-graph. V indexes the used variants, π forgets the
variant. The base ends at the first return to the outer origin. -/
structure Side (A : Grid.Axis I H) (V : Type) where
  outer : I → V → Prop
  π : V → H
  copies : Variants (inc A) outer π
  separated : ∀ v h, π v ≠ h → ∃ j, outer j v ∧ ¬inc A j h
  used : ∀ h, ∃ i, inc A i h
  T : Turn Bool (Phase I H)
  P : Turn Bool (Phase I V)
  t : Cycle T
  p : Cycle P
  connector : Text
  nonempty : connector ≠ []
  delay : Phase I V → ℕ
  small : ∀ r, delay r ≤ 2
  base : Kind → I → ℕ → Text
  padded : ∀ i N, ∃ u, base ordinary i N = List.replicate N true ++ u
  source : H → Bool → ℕ → Text
  source_eq : ∀ i v, outer i v → ∀ d,
    source (π v) (A.variant i (π v)) d = P.leave (signal v) d connector

namespace Side

variable (S : Side A V)

def approach (k : Kind) (i : I) (N : ℕ) :=
  S.base k i N ++ wordPow S.P.word N ++ S.connector

def front (i : I) (N : ℕ) := S.approach ordinary i N

def axis : Grid.Side A where
  front := S.front
  source := S.source
  turn := S.T.word
  first h := S.T.first (signal h)
  last h := S.T.last (signal h)
  split h := S.T.split (signal h)
  early h := S.T.early (signal h)
  distinct := fun _ _ he => Phase.signal.inj (S.T.distinct he)
  padding i N := by
    obtain ⟨p,hp⟩ := S.padded i N
    exact ⟨p ++ wordPow S.P.word N ++ S.connector,by simp [front,approach,hp]⟩

/-- These are local prescriptions on generators. In the entry clause the
single initial arc is followed, when necessary, by one turn at its endpoint. -/
structure Words (M : Set Text) : Prop where
  innerWords : ProbeWords (inc A) S.T M
  outerWords : ProbeWords S.outer S.P M
  turns : ∀ r, S.P.atPhase r ∈ M
  rigid : ∀ h, A.rigid h → S.T.atPhase (signal h) ∈ M
  entries : ∀ k i r, On S.outer k i r → ∀ N, S.P.enter r 0 (S.base k i N) ∈ Products M
  transfer : ∀ r, r ≠ origin → S.T.enter (project S.π r) (S.delay r) (S.P.last r ++ S.connector) ∈ M

include S in
theorem sep : Separated (inc A) := by
  intro f h hne
  obtain ⟨i,hi⟩ := S.used f
  obtain ⟨v,⟨_,hv⟩,_⟩ := S.copies.copy i f hi
  obtain ⟨j,hj,hout⟩ := S.separated v h (by rwa [hv])
  exact ⟨j,hv ▸ S.copies.respects j v hj,hout⟩

theorem lifts {k : Kind} {i : I} {w : Phase I H} (hw : On (inc A) k i w) :
    ∃ r, On S.outer k i r ∧ project S.π r = w := by
  cases k with
  | ordinary =>
    rcases hw with rfl | rfl | rfl | ⟨h,rfl,hi⟩
    · exact ⟨m i,.inl rfl,rfl⟩
    · exact ⟨a i,.inr (.inl rfl),rfl⟩
    · exact ⟨beta i,.inr (.inr (.inl rfl)),rfl⟩
    obtain ⟨v,⟨ho,hv⟩,_⟩ := S.copies.copy i h hi
    exact ⟨signal v,(signal_in _ _ _).mpr ho,by simp [project,hv]⟩
  | triple =>
    rcases hw with rfl | rfl | rfl
    · exact ⟨m i,by simp [On,project]⟩
    · exact ⟨b i,by simp [On,project]⟩
    · exact ⟨z i,by simp [On,project]⟩
  | complement =>
    rcases hw with rfl | rfl
    · exact ⟨c i,by simp [On,project]⟩
    · exact ⟨a i,by simp [On,project]⟩
  | auxiliary =>
    rcases hw with rfl | rfl
    · exact ⟨beta i,by simp [On,project]⟩
    · exact ⟨f i,by simp [On,project]⟩

variable {N : ℕ} {k : Kind} {i : I}

theorem arrive (W : S.Words M) {r : Phase I V} (hr : On S.outer k i r) (N d : ℕ) :
    S.P.enter r d (S.base k i N) ∈ Products M := by
  have hw := append_mem_star (W.entries k i r hr N) (pow_readable (W.turns r) d)
  simpa [Turn.enter,Turn.atPhase, ← rotate_power, ← S.P.split r] using hw

theorem enter_transfer (W : S.Words M) (hN : 0 < N) {w : Phase I H}
    (hw : On (inc A) k i w) :
    ∃ d ≤ 2, S.T.Entering w d M (S.approach k i N) := by
  obtain ⟨r,hr,rfl⟩ := S.lifts hw
  obtain ⟨z,hz,he⟩ := S.P.reserve (f := 0) hN (W.entries k i r hr N) (W.turns r)
  have he' : S.approach k i N = z ++ (S.P.last r ++ S.connector) := by
    simp [approach,he,Turn.tail]
  refine ⟨_,S.small r,z,_,hz,W.transfer r (by rintro rfl;cases k <;> simp [On] at hr),?_,?_⟩
  · rw [he']
    simp [Turn.enter]
  · have := List.length_pos_iff.mpr S.nonempty
    rw [he',List.length_append,List.length_append]
    omega

theorem enter_middle (W : S.Words M) (hN : 0 < N) {w : Phase I H}
    (hw : On (inc A) k i w) :
    ∃ d ≤ 2, S.T.enter w d (S.approach k i N) ∈ Products M := by
  obtain ⟨d,hd,z,u,hz,hu,he,_⟩ := S.enter_transfer W hN hw
  exact ⟨d,hd,he ▸ append_mem_star hz (mem_star_of_mem hu)⟩

theorem transfers (W : S.Words M) : Transfers (inc A) S.T M 2 := by
  intro k i w r hw hr _
  obtain ⟨e,_,he⟩ := S.enter_middle W Nat.one_pos hw
  obtain ⟨d,hd,hz⟩ := S.enter_transfer W Nat.one_pos hr
  exact ⟨_,e,d,hd,he,hz⟩

theorem reaches (W : S.Words M) (hN : 0 < N) {e : ℕ} (he : 2 < e) :
    Reaches (inc A) S.T M k i (S.approach k i N) e := by
  intro r hr _
  obtain ⟨d,hd,hz⟩ := S.enter_middle W hN hr
  exact ⟨d,by omega,hz⟩

theorem entries (W : S.Words M) (i : I) : (S.axis.row i).Entries M := by
  rintro ⟨h,hi⟩ d
  obtain ⟨v,⟨ho,rfl⟩,_⟩ := S.copies.copy i h hi
  refine ⟨d+1, fun N hN => ?_⟩
  obtain ⟨z,hz,he⟩ := S.P.reserve (f := d) (k := N) (by omega)
    (W.entries ordinary i (signal v) ((signal_in _ _ _).mpr ho) N) (W.turns _)
  refine ⟨z,hz,?_⟩
  change S.approach ordinary i N = z ++ S.source (S.π v) (A.variant i (S.π v)) d
  rw [S.source_eq i v ho]
  simp [approach,he,Turn.leave,Turn.tail]

theorem transfer (W : S.Words M) (i : I) (h : H) (hi : h ∈ A.row i) :
    ∃ d e, S.axis.source h (A.variant i h) d ++ S.axis.first h ++
      wordPow (S.axis.cycle h) e ∈ M := by
  obtain ⟨v,⟨ho,rfl⟩,_⟩ := S.copies.copy i h hi
  refine ⟨0,S.delay (signal v),?_⟩
  change S.source (S.π v) (A.variant i (S.π v)) 0 ++ S.T.first (signal (S.π v)) ++
    wordPow (S.T.atPhase _) _ ∈ M
  rw [S.source_eq i v ho]
  simpa [Turn.enter,Turn.atPhase,Turn.leave,project,← rotate_power,← S.T.split _]
    using W.transfer (signal v) (by simp)

end Side


namespace Side

variable (S : Side A V) {i : I} {N : ℕ}

theorem left_outer (W : S.Words M) {q : ℕ} (hg : Guards M false true q)
    (i : I) (N : ℕ) (y : Text) :
    Ready M (S.base ordinary i N) (wordPow S.P.word N) y :=
  .inl ⟨q,S.p.raw.first (a i),hg,by rw [S.p.first]; exact S.arrive W (by simp [On]) N N⟩

theorem left_inner (W : S.Words M) {q : ℕ} (hg : Guards M false true q)
    (i : I) (hN : 0 < N) (k : ℕ) (hk : 2 ≤ k) (y : Text) :
    Ready M (S.front i N) (wordPow S.T.word k) y := by
  obtain ⟨d,hd,he⟩ := S.enter_middle W hN (k := ordinary) (i := i) (w := a i)
    (by simp [On])
  refine .inl ⟨q,S.t.raw.first (a i),hg,?_⟩
  rw [S.t.first]
  have hw := append_mem_star he
    (pow_readable (W.innerWords.turns (a i) trivial) (k-d))
  rw [Turn.enter,Turn.atPhase,List.append_assoc _ (S.T.first _), ← rotate_power,
    ← S.T.split, ← List.append_assoc, List.append_assoc (S.approach _ _ _), ← wordPow_add,
    Nat.add_sub_of_le (show d ≤ k by omega)] at hw
  exact hw

/-- At the far end of the reversed test a rigid endpoint permits extension
backwards. For a probe this is z, for a central test it can be f. -/
def BackRoute (M : Set Text) (y : Text) : Prop :=
  ∃ r : Phase I V, Rigid (project S.π r) ∧
    ∃ f ≤ 1, S.T.leave (project S.π r) f y ∈ Products M

theorem right_inner (W : S.Words M) {q : ℕ} (hg : Guards (backward M) false true q)
    (route : S.BackRoute M y) (k : ℕ) (x : Text) :
    Ready M x (wordPow S.T.word k) y := by
  obtain ⟨r,hr,f,_,hv⟩ := route
  refine .inr ⟨q,S.t.raw.last (project S.π r) ++ wordPow S.t.raw.word f,hg,?_⟩
  rw [encode_append,S.t.last,Turn.spell_pow,S.t.word]
  have hw := append_mem_star (pow_readable (W.innerWords.turns _ hr) k) hv
  simp only [Turn.leave,Turn.atPhase,List.append_assoc] at hw ⊢
  rw [← List.append_assoc (wordPow _ _),rotate_power, ← S.T.split] at hw
  rw [List.append_assoc, ← List.append_assoc (wordPow S.T.word k),wordPow_comm S.T.word k f,List.append_assoc] at hw
  exact hw

theorem right_outer (W : S.Words M) {q : ℕ} (hg : Guards (backward M) false true q)
    (route : S.BackRoute M y) {k : ℕ} (hk : 4 ≤ k) (N : ℕ) (x : Text) :
    Ready M x (wordPow S.P.word N) (S.connector ++ wordPow S.T.word k ++ y) := by
  obtain ⟨r,hr,f,hf,hv⟩ := route
  let n := k - (S.delay r + f + 1)
  have he : S.delay r + n + f + 1 = k := by
    have := S.small r
    unfold n
    omega
  have hw := append_mem_star (append_mem_star (mem_star_of_mem (W.transfer r (fun h => rigid_ne_origin hr (by rw [h];rfl))))
    (pow_readable (W.innerWords.turns _ hr) n)) hv
  rw [S.T.insert, he] at hw
  refine .inr ⟨q,S.p.raw.last r,hg,?_⟩
  rw [S.p.last]
  have h := append_mem_star (pow_readable (W.turns r) N) hw
  simpa only [Turn.atPhase,← List.append_assoc,rotate_power,← S.P.split] using h

/-- Compare a candidate site with the entry row and with every
admissible substituted entry. No readability of the cut is assumed. -/
theorem compare (W : S.Words M) (hN : 0 < N) {w : Phase I H} {e p : ℕ}
    (he : 3 ≤ e) (hp : 4 ≤ p)
    (hn : ¬ Obstruction M (S.T.enter w e (S.front i N) ++ S.T.leave w p y)
      (S.T.enter w e (S.front i N)).length) :
    On (inc A) ordinary i w ∧
      ∀ k j r f, On (inc A) k j w → On (inc A) k j r → Rigid r →
        f ≤ 1 → S.T.leave r f y ∈ Products M → w = r := by
  constructor
  · by_contra hw
    obtain ⟨z,hz,hb⟩ := probe_obstruction _ _ W.innerWords
      (S.reaches W hN he) hw
    exact hn (.inl ⟨z,hz,by rw [List.take_append_length]; exact hb⟩)
  intro k j r f hw hr hg hf hy
  by_contra hne
  obtain ⟨z,l,d,hd,hs,hz⟩ := S.transfers W k j w r hw hr hg
  have hx : S.T.enter r d z ∈ Products M := by
    obtain ⟨v,u,hv,hu,eq,_⟩ := hz
    rw [← eq]
    exact append_mem_star hv (mem_star_of_mem hu)
  apply hn
  refine .inr ⟨_,hs,?_⟩
  rw [List.drop_left]
  exact S.T.compare w r l p d f hne (by omega) hx (W.innerWords.turns r hg)
    hy (.inr hz) (.inl (by omega))

end Side
end CodeCompletion.Reading.Graph
