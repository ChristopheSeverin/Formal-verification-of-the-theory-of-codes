module

public import CodeCompletion.ReadingGraph

/-!
# Derivation of the finite graph tests

The entry, transfer, rigid, probe and contact prescriptions imply the
signal and central tests of Grid. The margins of three and four turns are
independent of the lengths of the binary spellings. Only the width of
the middle interval depends on the maximum generator length.
-/

@[expose] public section
namespace CodeCompletion.Reading.Graph
open SmallestNoncompletable InformationTheory ThreeWordCodes Phase Kind

variable {I H J G V U : Type} {A : Grid.Axis I H} {D : Grid.Axis J G}
variable {M : Set Text} {x y : Text} {B q : ℕ}

def Pad (M : Set Text) (B : ℕ) :=
  ∀ w : Text, List.replicate B true ++ w ++ List.replicate B true ∈ Products M

theorem Pad.reverse (hp : Pad M B) : Pad (backward M) B := by
  intro w
  rw [backward_products]
  simpa using hp w.reverse

namespace Side

variable (S : Side A V)

theorem signal_test (W : S.Words M) (hM : IsUniquelyDecodable M)
    (guards : Guards M false true q ∨ Guards (backward M) false true q)
    (hB : 0 < B) (pad : Pad M B) (h : H) :
    SignalTest M false true B (S.T.atPhase (signal h)) := by
  obtain ⟨i,hi⟩ := S.used h
  obtain ⟨v,_,_,hv⟩ := W.innerWords.exits _ (through_probe (inc A) (signal h))
  have one : [true] ∈ M := by
    rcases guards with g | g
    · exact g.one
    · exact g.one
  let t := v ++ List.replicate B true
  have terminal (r : Phase I H) (hr : Rigid r)
      (hm : r ∈ through (inc A) (signal h)) : S.T.leave r 0 t ∈ Products M := by
    simpa [Turn.leave,t] using append_mem_star
      (mem_star_of_mem (hv r hm (rigid_ne_origin hr))) (replicate_letter_mem_star one B)
  let n := 2*B+1
  let k := 3+n+4
  let z := S.front i B
  let test := z ++ wordPow S.T.word (k+1) ++ t
  have ht : test ∈ Products M := by
    obtain ⟨p,hp⟩ := S.axis.padding i B
    change S.front i B = _ at hp
    simpa [test,z,t,hp] using pad (p ++ wordPow S.T.word (k+1) ++ v)
  have ready : Ready M z (wordPow S.T.word (k+1)) t := by
    rcases guards with g | g
    · exact S.left_inner W g i hB _ (by unfold k;omega) t
    · have route : S.BackRoute M t :=
        ⟨Phase.z i,trivial,0,by decide,terminal _ trivial (signal_probe (inc A) i h).1⟩
      exact S.right_inner W g route _ _
  let r : Phase I H := signal h
  let win := S.t.middle r 3 n 4 z t
  have hpos : 0 < S.T.word.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (S.T.early r)
  refine ⟨test,win,n,ht,S.t.align r 3 n 4 hM ready,?_,?_,?_⟩
  · change encode false true (wordPow (S.t.raw.atPhase r) n) = _
    rw [Turn.spell_pow,S.t.rotation]
  · rw [S.T.atPhase_length]
    have := Nat.mul_le_mul_left n hpos
    rw [Nat.mul_one] at this
    unfold n at *
    omega
  intro j hj
  obtain ⟨s,e,p,hep,he,hp,hj⟩ := S.t.site r 3 n 4 hj
  change k = e+p at hep
  by_cases hn : Obstruction M test j
  · exact .inl hn
  have hn' : ¬ Obstruction M (S.T.enter s e z ++ S.T.leave s p t)
      (S.T.enter s e z).length := by
    rw [S.T.occurrence,← hep,← hj]
    exact hn
  obtain ⟨hw,halt⟩ := S.compare W hB he hp hn'
  have hs : s = r := force_signal (inc A) s i S.sep h hi hw
    (fun l a u hl hu hg hd => halt l a u 0 hl hu hg (by decide) (terminal _ hg hd))
  subst s
  refine .inr ⟨e-3,by unfold k at hep;omega,?_⟩
  change j = (S.T.enter r 3 z).length + (e-3) * (S.T.atPhase r).length
  rw [hj,S.T.enter_length,S.T.enter_length,S.T.atPhase_length]
  have h' := Nat.add_mul 3 (e-3) S.T.word.length
  rw [Nat.add_sub_of_le he] at h'
  omega

theorem side_tests (W : S.Words M) (hM : IsUniquelyDecodable M)
    (guards : Guards M false true q ∨ Guards (backward M) false true q)
    (hB : 0 < B) (pad : Pad M B) : S.axis.Tests M B :=
  ⟨W.rigid,S.entries W,S.signal_test W hM guards hB pad,S.transfer W⟩

/-- Only three terminating rigid phases are needed for the controls.
The bound one includes the delayed contact on the other side. -/
def Ends (M : Set Text) (i : I) (y : Text) : Prop :=
  ∀ r : Phase I H, r = z i ∨ r = c i ∨ r = f i →
    ∃ d ≤ 1, S.T.leave r d y ∈ Products M

theorem control_site (W : S.Words M) {N e p : ℕ} (hN : 0 < N)
    {i : I} (ends : S.Ends M i y)
    (he : 3 ≤ e) (hp : 4 ≤ p) {s : Phase I H}
    (hn : ¬Obstruction M (S.T.enter s e (S.front i N) ++ S.T.leave s p y)
      (S.T.enter s e (S.front i N)).length) :
    ∃ h, s = signal h ∧ inc A i h := by
  obtain ⟨hw,halt⟩ := S.compare W hN he hp hn
  rcases hw with rfl | rfl | rfl | hh
  · obtain ⟨d,hd,hy⟩ := ends (z i) (.inl rfl)
    have := halt triple i (z i) d (by simp [On]) (by simp [On]) trivial hd hy
    cases this
  · obtain ⟨d,hd,hy⟩ := ends (c i) (.inr (.inl rfl))
    have := halt complement i (c i) d (by simp [On]) (by simp [On]) trivial hd hy
    cases this
  · obtain ⟨d,hd,hy⟩ := ends (f i) (.inr (.inr rfl))
    have := halt auxiliary i (f i) d (by simp [On]) (by simp [On]) trivial hd hy
    cases this
  · exact hh


theorem outer_site (W : S.Words M)
    {i : I} {N e l d : ℕ} {h : H} (hh : inc A i h) (w : Phase I V)
    (hN : N = l+d+1) (hl : 0 < l) (he : 3 ≤ e) (y : Text) :
    let t := S.T.enter (signal h) e (S.front i N)
    let o := S.P.enter w l (S.base ordinary i N)
    Obstruction M (t ++ y) o.length ∨
    PairObstruction M (t ++ y) o.length t.length ∨
    ∃ d z, S.front i N = z ++ S.source h (A.variant i h) d ∧ z.length = o.length := by
  let o := S.P.enter w l (S.base ordinary i N)
  let t := S.T.enter (signal h) e (S.front i N)
  let u := S.P.leave w d S.connector ++ wordPow S.T.word e ++ S.T.first (signal h)
  have heq : S.front i N = o ++ S.P.leave w d S.connector := by
    unfold o
    rw [S.P.occurrence,← hN]
    rfl
  have heq' : t = o ++ u := by simp [t,Turn.enter,heq,u]
  by_cases hw : On S.outer ordinary i w
  · right
    by_cases hret : ∀ k j, On S.outer k j w → On (inc A) k j (signal h)
    · right
      obtain ⟨v,⟨hv,hv',rfl⟩,_⟩ := force_outer (inc A) i S.outer S.π S.copies
        S.separated hh hw hret
      subst h
      exact ⟨d,o,by rw [S.source_eq i v hv]; exact heq,rfl⟩
    left
    push Not at hret
    obtain ⟨k,j,hj,hout⟩ := hret
    have hm := W.entries k j w hj (d+1)
    have hz : S.P.enter w 0 (S.base k j (d+1)) ++ u =
        S.T.enter (signal h) e (S.approach k j (d+1)) := by
      unfold u
      rw [← List.append_assoc, ← List.append_assoc,S.P.occurrence,Nat.zero_add]
      rfl
    change PairObstruction M (t ++ y) o.length t.length
    rw [heq']
    exact wrong_pair _ _ W.innerWords (S.reaches W (Nat.succ_pos d) he)
      hout hm hz
  · left
    have hreach : Reaches S.outer S.P M ordinary i (S.base ordinary i N) l :=
      fun r hr _ => ⟨0,hl,W.entries ordinary i r hr N⟩
    obtain ⟨z,hz,hb⟩ := probe_obstruction _ _ W.outerWords hreach hw
    change Obstruction M (t ++ y) o.length
    rw [heq',List.append_assoc]
    exact .inl ⟨z,hz,by rw [List.take_append_length];exact hb⟩

private theorem start_eq {i : I} (h : ↥(A.row i)) (N e : ℕ) :
    (S.axis.row i).start N h e = S.T.enter (signal h.val) e (S.front i N) := by
  change S.front i N ++ S.T.first (signal h.val) ++
      wordPow (S.T.last (signal h.val) ++ S.T.first (signal h.val)) e =
    S.front i N ++ wordPow S.T.word e ++ S.T.first (signal h.val)
  rw [List.append_assoc,← rotate_power,← S.T.split,List.append_assoc]

theorem windows (W : S.Words M) (hM : IsUniquelyDecodable M)
    {i : I} {N k : ℕ} (hN : B+10 ≤ N) (hk : B+10 ≤ k)
    (outer : Ready M (S.base ordinary i N) (wordPow S.P.word N)
      (S.connector ++ wordPow S.T.word (k+1) ++ y))
    (inner : Ready M (S.front i N) (wordPow S.T.word (k+1)) y)
    (ends : S.Ends M i y) :
    (S.axis.row i).Windows M false true B N k y := by
  let n := N - 8
  let m := k - 7
  have hn : 3+n+4+1 = N := by unfold n;omega
  have hm : 3+m+4 = k := by unfold m;omega
  let w := (S.axis.row i).path N k ++ y
  let z := S.connector ++ wordPow S.T.word (k+1) ++ y
  have hoe : w = S.base ordinary i N ++ wordPow S.P.word (3+n+4+1) ++ z := by
    rw [hn]
    simp [w,z,Row.path,Grid.Side.row,axis,front,approach]
  have hie : w = S.front i N ++ wordPow S.T.word (3+m+4+1) ++ y := by
    rw [hm]
    rfl
  let o : Window false true w :=
    ⟨_,_,_,hoe.trans (S.p.middle origin 3 n 4 (S.base ordinary i N) z).join⟩
  let t : Window false true w :=
    ⟨_,_,_,hie.trans (S.t.middle origin 3 m 4 (S.front i N) y).join⟩
  have ho : o.Aligned M := by
    intro j hc lo hi
    have hw := S.p.align origin 3 n 4 hM
      (x := S.base ordinary i N) (y := z) (by rwa [hn])
    exact hw j (by rw [← hoe];exact hc) lo hi
  have ht : t.Aligned M := by
    intro j hc lo hi
    have hw := S.t.align origin 3 m 4 hM (x := S.front i N) (y := y) (by rwa [hm])
    exact hw j (by rw [← hie];exact hc) lo hi
  refine ⟨o,t,ho,ht,?_,?_,?_⟩
  · have := Nat.mul_le_mul_left n (Nat.lt_of_le_of_lt (Nat.zero_le _) (S.P.early origin))
    rw [Nat.mul_one] at this
    apply lt_of_lt_of_eq _ (S.p.middle_length origin 3 n 4 (S.base ordinary i N) z).symm
    unfold n at *
    omega
  · have := Nat.mul_le_mul_left m (Nat.lt_of_le_of_lt (Nat.zero_le _) (S.T.early origin))
    rw [Nat.mul_one] at this
    apply lt_of_lt_of_eq _ (S.t.middle_length origin 3 m 4 (S.front i N) y).symm
    unfold m at *
    omega
  intro j hj
  obtain ⟨s,e,p,hk',he,hp,hj⟩ := S.t.site origin 3 m 4 (x := S.front i N) (y := y) hj
  have hkp : k = e+p := hm.symm.trans hk'
  have hw : w = S.T.enter s e (S.front i N) ++ S.T.leave s p y := by
    rw [S.T.occurrence,← hkp]
    rfl
  by_cases hn' : Obstruction M w j
  · exact .inl hn'
  rw [hw,hj] at hn'
  obtain ⟨h,rfl,hh⟩ := S.control_site W (by omega) ends he hp hn'
  refine .inr ⟨⟨h,hh⟩,e,p,hkp,?_,?_⟩
  · rw [S.start_eq,hj]
  intro l hl
  obtain ⟨r,a,d,had,ha,_,hl⟩ := S.p.site origin 3 n 4 (x := S.base ordinary i N)
    (y := z) hl
  rw [hl,hj]
  have hc := S.outer_site W hh r (N := N) (l := a) (d := d) (e := e)
    (by omega) (by omega) he (S.T.leave (signal h) p y)
  dsimp only at hc
  rw [← hw] at hc
  exact hc


end Side

variable (L : Side A V) (R : Side D U)
variable {i : I} {j : J} {N k l : ℕ}

theorem left_ends (WR : R.Words (backward M))
    (contact : Contacts L.T R.T M x i j) (hN : 0 < N) (hl : 2 < l+1) :
    L.Ends M i (x ++ ((R.axis.row j).path N l).reverse) := by
  intro r hr
  have aux (r : Phase I H) (s : Phase J G)
      (hs : On (inc D) ordinary j s) (hc : Contact i j r 0 s) :
      L.T.leave r 0 (x ++ ((R.axis.row j).path N l).reverse) ∈ Products M := by
    obtain ⟨e,he,hy⟩ := R.reaches WR hN hl s hs (hc.rigid i j).2
    exact L.T.contact_suffix R.T (contact r 0 s hc) hy
      (WR.innerWords.turns s (hc.rigid i j).2) he
  refine ⟨0,by decide,?_⟩
  rcases hr with rfl | rfl | rfl
  · exact aux _ (a j) (by simp [On]) .za
  · exact aux _ (a j) (by simp [On]) .ca
  · exact aux _ (beta j) (by simp [On]) .fb

theorem right_ends (WL : L.Words M)
    (contact : Contacts L.T R.T M x i j) (hN : 0 < N) (hk : 2 < k) :
    R.Ends (backward M) j (x.reverse ++ ((L.axis.row i).path N k).reverse) := by
  intro r hr
  have aux (s : Phase I H) (d : ℕ) (r : Phase J G)
      (hs : On (inc A) ordinary i s) (hc : Contact i j s d r) :
      R.T.leave r 0 (x.reverse ++ ((L.axis.row i).path N k).reverse) ∈
        Products (backward M) := by
    obtain ⟨e,he,hy⟩ := L.reaches WL hN hk s hs (hc.rigid i j).1
    have := hc.delay
    refine R.T.contact_suffix L.T (L.T.contact_reverse R.T (contact s d r hc))
      ?_ ?_ (e := e) (k := k+1) (by omega)
    · rwa [backward_twice]
    · rw [backward_twice]
      exact WL.innerWords.turns s (hc.rigid i j).1
  refine ⟨0,by decide,?_⟩
  rcases hr with rfl | rfl | rfl
  · exact aux (beta i) 1 _ (by simp [On]) .bz
  · exact aux (beta i) 0 _ (by simp [On]) .bc
  · exact aux (a i) 0 _ (by simp [On]) .af

theorem window_tests (WL : L.Words M) (WR : R.Words (backward M))
    (hM : IsUniquelyDecodable M) (hg : Guards M false true q)
    (contact : Contacts L.T R.T M x i j) (B : ℕ) :
    WindowTests (L.axis.row i) (R.axis.row j) M false true B x := by
  refine ⟨B+10,?_⟩
  intro N k l hn hk hl
  have hN : 0 < N := by omega
  have right := right_ends L R WL contact hN (k := k) (by omega)
  obtain ⟨d,hd,hz⟩ := right (Phase.f j) (.inr (.inr rfl))
  have route : R.BackRoute (backward M) (x.reverse ++ ((L.axis.row i).path N k).reverse) :=
    ⟨Phase.f j,trivial,d,hd,hz⟩
  have hg' : Guards (backward (backward M)) false true q := by rwa [backward_twice]
  constructor
  · exact L.windows WL hM hn hk (L.left_outer WL hg _ _ _)
      (L.left_inner WL hg _ hN _ (by omega) _) (left_ends L R WR contact hN (by omega))
  · exact R.windows WR (backward_code hM) hn hl (R.right_outer WR hg' route (by omega) _ _)
      (R.right_inner WR hg' route _ _) right

/-- All tests needed for extraction follow from the half-graph words,
the nine contacts per pair of indices and the required origin contacts. -/
theorem tests (WL : L.Words M) (WR : R.Words (backward M))
    (hM : IsMaximalCode M) (hg : Guards M false true q)
    (hB : 0 < B) (bound : ∀ v ∈ M, v.length ≤ B)
    (contacts : ∀ i j, Contacts L.T R.T M x i j)
    {pins : H → G → Prop}
    (prescribed : ∀ h g, pins h g → L.T.last (signal h) ++ x ++
      (R.T.last (signal g)).reverse ∈ M) : Grid.Tests L.axis R.axis x pins M B := by
  have pad : Pad M B := sync_of_maximal hM (by decide : false ≠ true) hg.one hB bound
  exact ⟨L.side_tests WL hM.1 (.inl hg) hB pad,
    R.side_tests WR (backward_code hM.1) (q := q) (.inr (by rwa [backward_twice])) hB pad.reverse,
    fun i j => window_tests L R WL WR hM.1 hg (contacts i j) B,prescribed⟩

end CodeCompletion.Reading.Graph
