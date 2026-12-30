module

public import CodeCompletion.ReplicatePlan
public import CodeCompletion.LiftRoutes
public import CodeCompletion.LiftCentralRows

/-!
# Consecutive phase blocks

Ordinary signals are paired with their private masters. Controls form
another family of pairs. Each row contributes five consecutive phases.
Only the sequence of these three families changes between cycles.
-/

@[expose] public section
noncomputable section

namespace CodeCompletion.Grid.Replicate.Blocks

open Reading Phase

variable {I H J G : Type}

inductive Zone
  | left
  | right
  | outer

def signals (h : H) : List (Phase I H) := [signal h,delta h]
def controls (i : I) : List (Phase I H) := [beta i,f i]
def five (i : I) : List (Phase I H) := [c i,a i,z i,b i,m i]

/-- The order inside each family is supplied by the two lists. -/
def phases (side : Zone) (rows : List I) (names : List H) : List (Phase I H) :=
  origin :: match side with
    | .left => names.flatMap signals ++ rows.flatMap controls ++ rows.flatMap five
    | .right => names.flatMap signals ++ rows.flatMap five ++ rows.flatMap controls
    | .outer => rows.flatMap five ++ names.flatMap signals ++ rows.flatMap controls

private theorem fixed_length {A B : Type} (l : List A) (f : A → List B) (n : ℕ)
    (h : ∀ x, (f x).length = n) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,ih,h,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem length (s : Zone) (l : List I) (r : List H) :
    (phases s l r).length = 1 + 2*r.length + 7*l.length := by
  have a := fixed_length r (@signals I H) 2 (fun _ => rfl)
  have b := fixed_length l (@controls I H) 2 (fun _ => rfl)
  have c := fixed_length l (@five I H) 5 (fun _ => rfl)
  cases s <;> simp only [phases,List.length_cons,List.length_append,a,b,c] <;> omega

private theorem distinct_flat {A B : Type} {l : List A} (hl : l.Nodup)
    (F : A → List B) (inside : ∀ i, (F i).Nodup)
    (apart : ∀ i j, i ≠ j → (F i).Disjoint (F j)) : (l.flatMap F).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨fun i _ => inside i, List.Pairwise.imp (fun {i j} h => apart i j h) hl⟩

private theorem distinct_three {A : Type} {l m n : List A}
    (hl : l.Nodup) (hm : m.Nodup) (hn : n.Nodup)
    (a : l.Disjoint m) (b : l.Disjoint n) (c : m.Disjoint n) :
    (l ++ m ++ n).Nodup := by
  rw [List.nodup_append,List.nodup_append]
  refine ⟨⟨hl,hm,?_⟩,hn,?_⟩
  · rintro x hx y hy rfl
    exact a hx hy
  · rintro x hx y hy rfl
    exact (List.mem_append.mp hx).elim (fun h => b h hy) (fun h => c h hy)

private theorem flat_disjoint {A B D : Type} (l : List A) (r : List B)
    (F : A → List D) (G : B → List D) (h : ∀ i j, (F i).Disjoint (G j)) :
    (l.flatMap F).Disjoint (r.flatMap G) := by
  intro x hx hy
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hy
  exact h i j hi hj

theorem nodup (s : Zone) {l : List I} {r : List H} (hl : l.Nodup) (hr : r.Nodup) :
    (phases s l r).Nodup := by
  have hs := distinct_flat hr (@signals I H) (by intro;simp [signals]) (by
    intro i j hn x hx
    simp [signals] at hx
    rcases hx with rfl | rfl <;> simp [signals,hn])
  have hc := distinct_flat hl (@controls I H) (by intro;simp [controls]) (by
    intro i j hn x hx
    simp [controls] at hx
    rcases hx with rfl | rfl <;> simp [controls,hn])
  have hf := distinct_flat hl (@five I H) (by intro;simp [five]) (by
    intro i j hn x hx
    simp [five] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [five,hn])
  have sc := flat_disjoint r l (@signals I H) controls (by
    intro i j x hx
    simp [signals] at hx
    rcases hx with rfl | rfl <;> simp [controls])
  have sf := flat_disjoint r l (@signals I H) five (by
    intro i j x hx
    simp [signals] at hx
    rcases hx with rfl | rfl <;> simp [five])
  have cf := flat_disjoint l l (@controls I H) five (by
    intro i j x hx
    simp [controls] at hx
    rcases hx with rfl | rfl <;> simp [five])
  unfold phases
  rw [List.nodup_cons]
  constructor
  · cases s <;> simp [List.mem_flatMap,signals,controls,five]
  · cases s with
    | left => exact distinct_three hs hc hf sc sf cf
    | right => exact distinct_three hs hf hc sf sc cf.symm
    | outer => exact distinct_three hf hs hc sf.symm cf.symm sc

def all (I : Type) [Finite I] : List I :=
  letI := Fintype.ofFinite I
  Finset.univ.toList

theorem mem_all [Finite I] (i : I) : i ∈ all I := by
  unfold all
  simp

theorem nodup_all [Finite I] : (all I).Nodup := by
  unfold all
  exact Finset.nodup_toList _

variable [Finite I] [Finite H]

def listing (I H : Type) [Finite I] [Finite H] (s : Zone) := phases s (all I) (all H)

theorem mem_listing (s : Zone) (v : Phase I H) : v ∈ listing I H s := by
  cases s <;> cases v <;>
    simp [listing,phases,signals,controls,five,List.mem_flatMap,mem_all]

def enumeration (I H : Type) [Finite I] [Finite H] (s : Zone) :
    Fin (listing I H s).length ≃ Phase I H :=
  Equiv.ofBijective (listing I H s).get
    ⟨List.nodup_iff_injective_get.mp (nodup s nodup_all nodup_all),
      fun v => List.get_of_mem (mem_listing s v)⟩

def sequence (I H : Type) [Finite I] [Finite H] (s : Zone) : Order I H where
  size := (listing I H s).length
  index := (enumeration I H s).symm
  zero := by
    let j : Fin (listing I H s).length := ⟨0,by simp [listing,phases]⟩
    have e : enumeration I H s j = origin := rfl
    rw [← e,Equiv.symm_apply_apply]


def pos (s : Zone) (v : Phase I H) : ℕ := ((sequence I H s).index v).val

theorem at_pos {s : Zone} {v : Phase I H} {l r : List (Phase I H)}
    (e : listing I H s = l ++ v :: r) : pos s v = l.length := by
  let j : Fin (listing I H s).length := ⟨l.length,by simp [e]⟩
  have he : enumeration I H s j = v := by
    change (listing I H s).get j = v
    simp [j,e,List.getElem_append_right]
  change ((enumeration I H s).symm v).val = l.length
  rw [← he,Equiv.symm_apply_apply]

theorem earlier {s : Zone} {x y : Phase I H} {l r : List (Phase I H)}
    (e : listing I H s = l ++ r) (hx : x ∈ l) (hy : y ∈ r) : pos s x < pos s y := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  obtain ⟨c,d,rfl⟩ := List.mem_iff_append.mp hy
  have ex := at_pos (v := x) (l := a) (r := b ++ (c ++ y :: d)) (s := s)
    (by simpa using e)
  have ey := at_pos (v := y) (l := (a ++ x :: b) ++ c) (r := d) (s := s)
    (by simpa using e)
  rw [ex,ey]
  simp only [List.length_append,List.length_cons]
  omega

private theorem chunks {A : Type} [Finite A] (f : A → List (Phase I H))
    (i : A) (s : Zone) (e : (all A).flatMap f <:+: listing I H s) :
    f i <:+: listing I H s := by
  apply List.IsInfix.trans _ e
  obtain ⟨l,r,h⟩ := List.mem_iff_append.mp (mem_all i)
  rw [h,List.flatMap_append,List.flatMap_cons]
  exact List.infix_append' _ _ _

theorem five_chunk (s : Zone) (i : I) :
    five i <:+: listing I H s := by
  apply chunks
  change _ <:+: [origin] ++ _
  apply List.infix_append_of_infix_right
  cases s with
  | left => exact List.infix_append_right
  | right => exact List.infix_append _ _ _
  | outer => exact List.infix_append_of_infix_left List.infix_append_left

theorem signals_chunk (s : Zone) (h : H) :
    signals h <:+: listing I H s := by
  apply chunks
  change _ <:+: [origin] ++ _
  apply List.infix_append_of_infix_right
  cases s with
  | left | right => exact List.infix_append_of_infix_left List.infix_append_left
  | outer => exact List.infix_append _ _ _

theorem controls_chunk (s : Zone) (i : I) :
    controls i <:+: listing I H s := by
  apply chunks
  change _ <:+: [origin] ++ _
  apply List.infix_append_of_infix_right
  cases s with
  | left => exact List.infix_append _ _ _
  | right | outer => exact List.infix_append_right

theorem adjacent {s : Zone} {x y : Phase I H}
    (h : [x,y] <:+: listing I H s) : pos s y = pos s x + 1 := by
  obtain ⟨l,r,e⟩ := h
  have hx := at_pos (v := x) (l := l) (r := y :: r) (s := s) (by simpa using e.symm)
  have hy := at_pos (v := y) (l := l ++ [x]) (r := r) (s := s) (by simpa using e.symm)
  rw [hx,hy]
  simp

/-- Identify the route-calculus vertices with the two kinds of signals
and their private masters. -/
def vertexPhase : Lift.Cycle.Vertex I (H ⊕ I) ≃ Phase I H where
  toFun
    | .origin => origin
    | .m i => m i
    | .c i => c i
    | .a i => a i
    | .b i => b i
    | .z i => z i
    | .signal (.inl h) => signal h
    | .delta (.inl h) => delta h
    | .signal (.inr i) => beta i
    | .delta (.inr i) => f i
  invFun
    | origin => .origin
    | m i => .m i
    | c i => .c i
    | a i => .a i
    | b i => .b i
    | z i => .z i
    | signal h => .signal (.inl h)
    | delta h => .delta (.inl h)
    | beta i => .signal (.inr i)
    | f i => .delta (.inr i)
  left_inv v := by
    cases v with
    | signal s | delta s => cases s <;> rfl
    | _ => rfl
  right_inv v := by cases v <;> rfl

/-- All four wheels meet exactly the adjacency hypotheses of the
Q-turn-P factorization theorem. -/
def route (I H : Type) [Finite I] [Finite H] (s : Zone) :
    Lift.Cycle.Layout I (H ⊕ I) where
  pos v := pos s (vertexPhase v)
  inj := fun _ _ h => vertexPhase.injective ((sequence I H s).index.injective (Fin.ext h))
  ca i := adjacent (x := c i) (y := a i)
    (List.IsInfix.trans ⟨[],[z i,b i,m i],rfl⟩ (five_chunk s i))
  az i := adjacent (x := a i) (y := z i)
    (List.IsInfix.trans ⟨[c i],[b i,m i],rfl⟩ (five_chunk s i))
  zb i := adjacent (x := z i) (y := b i)
    (List.IsInfix.trans ⟨[c i,a i],[m i],rfl⟩ (five_chunk s i))
  bm i := adjacent (x := b i) (y := m i)
    (List.IsInfix.trans ⟨[c i,a i,z i],[],rfl⟩ (five_chunk s i))
  sd t := by
    rcases t with h|i
    · exact adjacent (signals_chunk s h)
    · exact adjacent (controls_chunk s i)


/-- The order conditions used for shortest arcs and the three families
of markers. The same row positions are used by the route calculus. -/
theorem row_chain (s : Zone) (i : I) :
    pos s (c i : Phase I H) < pos s (a i : Phase I H) ∧
    pos s (a i : Phase I H) < pos s (z i : Phase I H) ∧
    pos s (z i : Phase I H) < pos s (b i : Phase I H) ∧
    pos s (b i : Phase I H) < pos s (m i : Phase I H) := by
  let l := route I H s
  change l.pos (.c i) < l.pos (.a i) ∧ l.pos (.a i) < l.pos (.z i) ∧
    l.pos (.z i) < l.pos (.b i) ∧ l.pos (.b i) < l.pos (.m i)
  rw [l.bm,l.zb,l.az,l.ca]
  omega

theorem signal_chain (s : Zone) (h : H) :
    pos s (signal h : Phase I H) < pos s (delta h : Phase I H) := by
  rw [adjacent (signals_chunk s h)]
  exact Nat.lt_succ_self _

theorem control_chain (s : Zone) (i : I) :
    pos s (beta i : Phase I H) < pos s (f i : Phase I H) := by
  rw [adjacent (controls_chunk s i)]
  exact Nat.lt_succ_self _

theorem left_bands {u v : Phase I H}
    (hu : u ∈ (all H).flatMap signals ++ (all I).flatMap controls)
    (hv : v ∈ (all I).flatMap five) : pos .left u < pos .left v :=
  earlier (l := origin :: ((all H).flatMap signals ++ (all I).flatMap controls))
    rfl (.tail _ hu) hv

theorem right_bands {u v : Phase I H}
    (hu : u ∈ (all H).flatMap signals)
    (hv : v ∈ (all I).flatMap five ++ (all I).flatMap controls) : pos .right u < pos .right v :=
  earlier (l := origin :: (all H).flatMap signals) (r := _ ++ _)
    (by simp [listing,phases]) (.tail _ hu) hv

theorem right_controls {u v : Phase I H}
    (hu : u ∈ (all I).flatMap five)
    (hv : v ∈ (all I).flatMap controls) : pos .right u < pos .right v :=
  earlier (l := origin :: ((all H).flatMap signals ++ (all I).flatMap five))
    rfl (.tail _ (List.mem_append_right _ hu)) hv

theorem outer_bands {u v : Phase I H}
    (hu : u ∈ (all I).flatMap five)
    (hv : v ∈ (all H).flatMap signals ++ (all I).flatMap controls) :
    pos .outer u < pos .outer v :=
  earlier (l := origin :: (all I).flatMap five) (r := _ ++ _)
    (by simp [listing,phases]) (.tail _ hu) hv

open Lift.Central

def phase (i : I) : Marker H → Phase I H
  | .m => m i
  | .c => c i
  | .a => a i
  | .b => b i
  | .z => z i
  | .beta => beta i
  | .f => f i
  | .signal h => signal h
  | .delta h => delta h

/-- All potential Q contacts within one row and its private signal pairs.
For a signal contact from m or a the incidence is imposed separately. -/
inductive Reach : Marker H → Marker H → Prop
  | stay (u) : Reach u u
  | ma : Reach .m .a
  | am : Reach .a .m
  | mb : Reach .m .beta
  | ab : Reach .a .beta
  | ms (h) : Reach .m (.signal h)
  | asig (h) : Reach .a (.signal h)
  | ca : Reach .c .a
  | bz : Reach .b .z
  | zb : Reach .z .b
  | zm : Reach .z .m
  | bm : Reach .b .m
  | fb : Reach .f .beta
  | bf : Reach .beta .f
  | ds (h) : Reach (.delta h) (.signal h)
  | sd (h) : Reach (.signal h) (.delta h)

def delay (eta period : H → ℕ) : Marker H → Marker H → ℕ
  | .m, .signal h | .a, .signal h => eta h - 1
  | .delta h, .signal _ => period h - 1
  | _, _ => 0

def extraDelay (period : H → ℕ) : Marker H → Marker G → ℕ
  | .beta, .z => 1
  | .delta h, .b => period h
  | _, _ => 0

/-- The turn lost at a join with the final shortest arc to the origin. -/
def crossing (s : Zone) (i : I) (u v : Marker H) : ℕ :=
  if pos s (phase i v) < pos s (phase i u) then 1 else 0

theorem crossing_eq_extra (s : Zone) (i : I) (u v : Marker H) :
    crossing s i u v =
      (route I H s).extra (vertexPhase.symm (phase i u))
        (vertexPhase.symm (phase i v)) .origin := by
  let l := route I H s
  have one (w : Marker H) : l.cross (vertexPhase.symm (phase i w)) .origin = 1 := by
    refine ite_eq_left (Nat.lt_of_le_of_ne ?_ ?_)
    · change pos s (origin : Phase I H) ≤ _
      have e : pos s (origin : Phase I H) = 0 := (sequence I H s).zero
      rw [e]
      exact Nat.zero_le _
    · intro e
      have h := congrArg vertexPhase (l.inj e)
      rw [Equiv.apply_symm_apply] at h
      cases w <;> cases h
  change _ = l.cross _ _ + l.cross _ .origin - l.cross _ .origin
  rw [one u,one v,Nat.add_sub_cancel]
  simp [Lift.Cycle.Layout.cross,l,route,crossing]

private theorem left_ordinary (i : I) (h : H) :
    pos .left (signal h : Phase I H) < pos .left (a i : Phase I H) :=
  left_bands (by simp [List.mem_flatMap,signals,mem_all])
    (by simp [List.mem_flatMap,five,mem_all])

private theorem left_control (i : I) :
    pos .left (beta i : Phase I H) < pos .left (a i : Phase I H) :=
  left_bands (by simp [List.mem_flatMap,controls,mem_all])
    (by simp [List.mem_flatMap,five,mem_all])

private theorem right_ordinary (i : I) (h : H) :
    pos .right (signal h : Phase I H) < pos .right (a i : Phase I H) :=
  right_bands (by simp [List.mem_flatMap,signals,mem_all])
    (by simp [List.mem_flatMap,five,mem_all])

private theorem right_control (i : I) :
    pos .right (m i : Phase I H) < pos .right (beta i : Phase I H) :=
  right_controls (by simp [List.mem_flatMap,five,mem_all])
    (by simp [List.mem_flatMap,controls,mem_all])


/-- Moving the control pair from before to after the row block is the
only change in the basic cost between inner cycles. -/
def basic (s : Zone) (eta period : H → ℕ) (u v : Marker H) : ℕ :=
  match s,u,v with
  | .left,.m,.beta | .left,.a,.beta => 1
  | _,_,_ => rightCost eta period u v

private theorem to_signal (s : Zone) (hs : s ≠ .outer) (i : I) (h : H) :
    pos s (signal h : Phase I H) < pos s (a i : Phase I H) := by
  cases s with
  | left => exact left_ordinary i h
  | right => exact right_ordinary i h
  | outer => contradiction

set_option maxHeartbeats 800000 in
theorem basic_cost (s : Zone) (hs : s ≠ .outer) (i : I) (eta period : H → ℕ)
    (he : ∀ h, 0 < eta h) (hp : ∀ h, 0 < period h)
    {u v : Marker H} (h : Reach u v) :
    delay eta period u v + crossing s i u v = basic s eta period u v := by
  obtain ⟨ca,az,zb,bm⟩ := row_chain (H := H) s i
  have bf := control_chain (H := H) s i
  have am := lt_trans az (lt_trans zb bm)
  cases h with
  | stay u =>
    cases u <;> cases s <;> simp [crossing,delay,basic,rightCost]
  | ms h | asig h =>
    have sa := to_signal s hs i h
    have sm := lt_trans sa am
    cases s <;> simp [crossing,phase,delay,basic,rightCost,sa,sm,Nat.sub_add_cancel (he h)]
  | ds h | sd h =>
    have d := signal_chain (I := I) s h
    cases s <;> simp [crossing,phase,delay,basic,rightCost,d,not_lt_of_ge d.le,Nat.sub_add_cancel (hp h)]
  | mb | ab =>
    have la := left_control (H := H) i
    have rm := right_control (H := H) i
    cases s with
    | left => simp [crossing,phase,delay,basic,la,lt_trans la am]
    | right => simp [crossing,phase,delay,basic,rightCost,not_lt_of_ge rm.le,not_lt_of_ge (lt_trans am rm).le]
    | outer => contradiction
  | _ => cases s <;> simp [crossing,phase,delay,basic,rightCost,zb,bf,am,
    not_lt_of_ge ca.le,not_lt_of_ge zb.le,not_lt_of_ge bm.le,
    not_lt_of_ge (lt_trans zb bm).le,not_lt_of_ge bf.le,not_lt_of_ge am.le]

/-- All right markers are natural. -/
theorem right_cost (i : I) (eta period : H → ℕ)
    (he : ∀ h, 0 < eta h) (hp : ∀ h, 0 < period h)
    {u v : Marker H} (h : Reach u v) :
    delay eta period u v + crossing .right i u v = rightCost eta period u v :=
  basic_cost .right (by intro h; cases h) i eta period he hp h

set_option maxHeartbeats 800000 in
/-- The extra delays in the central list are literal and do not wrap
modulo the master's period. -/
theorem left_cost (i : I) (eta period : H → ℕ)
    (he : ∀ h, 0 < eta h) (hp : ∀ h, 0 < period h)
    {u v : Marker H} (h : Reach u v) (x : Marker G) :
    delay eta period u v + crossing .left i u v + extraDelay period v x =
      leftCost eta period u v x := by
  rw [basic_cost _ (by intro e;cases e) i _ _ he hp h]
  cases h with
  | stay u => cases u <;> cases x <;> simp [basic,rightCost,extraDelay,leftCost]
  | _ => cases x <;> simp [basic,rightCost,extraDelay,leftCost]



end CodeCompletion.Grid.Replicate.Blocks

namespace CodeCompletion.Grid.Replicate.Ordered
open Reading Reading.Graph Encoding ThreeWordCodes Blocks
attribute [local instance] finiteLive finiteKind finitePhase finiteSum
variable {I H J G : Type} {q : ℕ} [Finite I] [Finite J]
def arrangedLayout (A : Axis I H) (tag : Tags (normalized A) → Fin q)
    (delay : Bool) : Layout (normalized A) :=
  layout A
    (numberedWheel (sequence _ _ (if delay then .left else .right)) (fun r => tag (.inl r)))
    (numberedWheel (sequence _ _ .outer) (fun r => tag (.inr (.inl r))))
    ((tag (.inr (.inr (.inr (.inr (.inr ())))))).val + 1)
    (fun k i => (tag (.inr (.inr (.inl (k,i))))).val + 1)
    (fun D => (tag (.inr (.inr (.inr (.inl D))))).val + 1)
    (fun D => (tag (.inr (.inr (.inr (.inr (.inl D)))))).val + 1)
    delay

theorem inner_pos (A : Axis I H) (tag : Tags (normalized A) → Fin q)
    (delay : Bool) (x : Phase (I × (Live A → Bool)) (Live A × Bool)) :
    ((arrangedLayout A tag delay).inner.pos x).val =
      pos (if delay then .left else .right) x := rfl

theorem outer_pos (A : Axis I H) (tag : Tags (normalized A) → Fin q)
    (delay : Bool) (x : Phase (I × (Live A → Bool)) (Copy (normalized A))) :
    ((arrangedLayout A tag delay).outer.pos x).val = pos .outer x := rfl

theorem inner_label (A : Axis I H) (tag : Tags (normalized A) → Fin q)
    (delay : Bool) (x : Phase (I × (Live A → Bool)) (Live A × Bool)) :
    let w := (arrangedLayout A tag delay).inner
    w.edges.get (w.pos x) = (tag (.inl x)).val + 1 :=
  wheel_tag (sequence _ _ (if delay then .left else .right)) (fun r => tag (.inl r)) x

theorem outer_label (A : Axis I H) (tag : Tags (normalized A) → Fin q)
    (delay : Bool) (x : Phase (I × (Live A → Bool)) (Copy (normalized A))) :
    let w := (arrangedLayout A tag delay).outer
    w.edges.get (w.pos x) = (tag (.inr (.inl x))).val + 1 :=
  wheel_tag (sequence _ _ .outer) (fun r => tag (.inr (.inl r))) x

theorem arranged_numbered (A : Axis I H) (tag : Tags (normalized A) → Fin q) (delay : Bool) :
    Numbered (arrangedLayout A tag delay) q := by
  have bound (z : Tags (normalized A)) : 0 < (tag z).val + 1 ∧ (tag z).val + 1 ≤ q :=
    ⟨Nat.succ_pos _,(tag z).isLt⟩
  exact ⟨wheel_bounds _ _,wheel_bounds _ _,bound _,fun _ _ => bound _,
    fun _ => bound _,fun _ => bound _⟩


/-- Finite binary plan with the prescribed ordering on all four cycles.
An arbitrary bijection to consecutive numbers reserves distinct names for
all edge labels. This statement establishes existence only. -/
theorem ordered_plan (A : Axis I H) (B : Axis J G) (p : H → G → Prop) :
    ∃ (s : ℕ) (tag : Alphabet (normalized A) (normalized B) ≃ Fin s) (P : Plan),
      P.size = s ∧
      (∀ w, w ∈ P.words ↔
        w = [true] ∨ w = [false,false] ∨ w = false :: List.replicate (s+1) true ∨
        Required (arrangedLayout A (fun r => tag (.inl r)) true).labels
          (arrangedLayout B (fun r => tag (.inr (.inl r))) false).labels
          (edge false true ((tag (.inr (.inr ()))).val + 1)) (normalizedPins A B p) w) ∧
      (Completable P.words → ∃ values : Data A B, values.Solves p) := by
  have ht : Finite (Tags (normalized A)) := inferInstance
  have hu : Finite (Tags (normalized B)) := inferInstance
  have htu : Finite (Tags (normalized B) ⊕ Unit) := finiteSum
  have hall : Finite (Alphabet (normalized A) (normalized B)) := finiteSum
  let := Fintype.ofFinite (Alphabet (normalized A) (normalized B))
  let t := Fintype.equivFin (Alphabet (normalized A) (normalized B))
  refine ⟨_,t,?_⟩
  exact sound_plan A B p (arranged_numbered A (fun r => t (.inl r)) true)
    (arranged_numbered B (fun r => t (.inr (.inl r))) false)
    (Spelled.singleton ⟨Nat.succ_pos _,(t (.inr (.inr ()))).isLt⟩)


end CodeCompletion.Grid.Replicate.Ordered
