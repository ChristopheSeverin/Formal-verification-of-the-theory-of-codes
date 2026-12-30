module

public import CodeCompletion.LiftConcrete
public import CodeCompletion.LiftLabels

/-! # Defects in the numbered cycle

Deleting the first or the last edge of an arc cannot increase its delay.
The two tables can therefore be checked at the two adjacent endpoints,
without choosing an order of the blocks or bounding the periods.
-/

@[expose] public section
noncomputable section

namespace CodeCompletion.Lift.Cycle

open ThreeWordCodes Vertex
variable {I S H : Type*}

namespace Numbering
variable {l : Layout I S} (B : Numbering l)

/-- The delay is the number of complete turns in the length of the arc. -/
theorem dist_bounds (u v : Vertex I S) (d : ℕ) :
    B.N * d ≤ B.dist u v d ∧ B.dist u v d < B.N * (d+1) := by
  have he := B.distance u v d
  have := B.bound u
  have := B.bound v
  rw [Nat.mul_succ]
  rw [Nat.mul_add,Layout.cross] at he
  split at he <;> simp only [Nat.mul_zero,Nat.mul_one] at he <;> omega

theorem delay_le {u v w z : Vertex I S} {k d : ℕ}
    (h : (B.arc u v k).length ≤ (B.arc w z d).length) : k ≤ d := by
  rw [B.length_arc,B.length_arc] at h
  have lt := lt_of_le_of_lt ((B.dist_bounds u v k).1.trans h) (B.dist_bounds w z d).2
  exact Nat.le_of_not_gt (fun e => lt.not_ge (Nat.mul_le_mul_left _ e))

theorem next_adjacent {u v : Vertex I S} (h : l.pos v = l.pos u + 1) : B.next u = v := by
  apply l.inj
  have e : l.pos (B.next u) = (l.pos u + 1) % B.N :=
    (B.full _ (Nat.mod_lt (l.pos u + 1) B.pos)).choose_spec
  rw [e,← h,Nat.mod_eq_of_lt (B.bound v)]

theorem next_injective : Function.Injective B.next := by
  intro u v he
  have eq (x : Vertex I S) : (l.pos x + 1) % B.N = l.pos (B.next x) :=
    (B.full _ (Nat.mod_lt (l.pos x + 1) B.pos)).choose_spec.symm
  have e := (eq u).trans ((congrArg l.pos he).trans (eq v).symm)
  have hu := B.bound u
  have hv := B.bound v
  apply l.inj
  by_cases a : l.pos u + 1 < B.N
  · rw [Nat.mod_eq_of_lt a] at e
    by_cases b : l.pos v + 1 < B.N
    · rw [Nat.mod_eq_of_lt b] at e
      omega
    · rw [show l.pos v + 1 = B.N by omega,Nat.mod_self] at e
      omega
  · rw [show l.pos u + 1 = B.N by omega,Nat.mod_self] at e
    by_cases b : l.pos v + 1 < B.N
    · rw [Nat.mod_eq_of_lt b] at e
      omega
    · omega

theorem next_c (i : I) : B.next (.c i) = .a i := B.next_adjacent (l.ca i)
theorem next_a (i : I) : B.next (.a i) = .z i := B.next_adjacent (l.az i)
theorem next_z (i : I) : B.next (.z i) = .b i := B.next_adjacent (l.zb i)
theorem next_b (i : I) : B.next (.b i) = .m i := B.next_adjacent (l.bm i)
theorem next_signal (s : S) : B.next (.signal s) = .delta s := B.next_adjacent (l.sd s)

variable {B} {u v a i : Vertex I S} {x : Word (Vertex I S)} {T : Table I S}

theorem Runs.head (h : B.Runs u x v) (e : x.head? = some i) : u = i := by
  cases h with
  | nil => simp at e
  | cons _ => exact Option.some.inj e

theorem Runs.last (h : B.Runs u x v) (e : x.getLast? = some i) : v = B.next i := by
  obtain ⟨w,rfl⟩ := List.getLast?_eq_some_iff.mp e
  obtain ⟨_,_,p⟩ := h.split
  cases p with
  | cons p => cases p; rfl

/-- Conditions forced by loss of the last letter in an arbitrary arc table. -/
theorem left_cut (mem : x ++ [a] ∈ B.language T) (loss : x ∉ B.language T)
    (hd : (x ++ [a]).head? = some i) :
    ∃ k d, k ≤ d ∧ T i (B.next a) d ∧ ¬T i a k ∧ (i = B.next a → d ≠ 0) := by
  obtain ⟨u,v,d,h,e⟩ := mem
  have p := B.run_arc u v d
  rw [e] at p
  have hu := p.head hd
  have hv := p.last (i := a) (by simp)
  subst u v
  obtain ⟨w,p₁,p₂⟩ := p.split
  have hw := p₂.head (i := a) rfl
  subst w
  obtain ⟨k,ek⟩ := p₁.as_arc
  refine ⟨k,d,B.delay_le (u := i) (v := a) (w := i) (z := B.next a) ?_,h,
    fun hn => loss ⟨_,_,_,hn,ek.symm⟩,?_⟩
  · rw [← ek,e]
    simp
  · rintro rfl rfl
    simp [B.arc_zero] at e

/-- Conditions forced by loss of the first letter. -/
theorem right_cut (mem : a :: x ∈ B.language T) (loss : x ∉ B.language T)
    (last : (a :: x).getLast? = some i) :
    ∃ k d, k ≤ d ∧ T a (B.next i) d ∧ ¬T (B.next a) (B.next i) k ∧
      (a = B.next i → d ≠ 0) := by
  obtain ⟨u,v,d,h,e⟩ := mem
  have p := B.run_arc u v d
  rw [e] at p
  have hu := p.head (i := a) rfl
  have hv := p.last last
  subst u v
  cases p with
  | cons p =>
    obtain ⟨k,ek⟩ := p.as_arc
    refine ⟨k,d,B.delay_le (u := B.next a) (v := B.next i) (w := a) (z := B.next i) ?_,h,
      fun hn => loss ⟨_,_,_,hn,ek.symm⟩,?_⟩
    · rw [← ek,e]
      simp
    · rintro rfl rfl
      simp [B.arc_zero] at e

end Numbering

/-- Forget row indices, retaining the distinction between ordinary
signals and the two control vertices of each row. -/
def Vertex.phase : Vertex I (H ⊕ I) → Phase
  | .origin => .origin
  | .m _ => .m
  | .a _ => .a
  | .z _ => .z
  | .b _ => .b
  | .c _ => .c
  | .signal (.inl _) => .h
  | .signal (.inr _) => .beta
  | .delta (.inl _) => .delta
  | .delta (.inr _) => .f

namespace Numbering
variable {l : Layout I (H ⊕ I)} {B : Numbering l} {o : Orders I (H ⊕ I)}
  {u v t : Vertex I (H ⊕ I)} {k d : ℕ}

private theorem block_step (hm : ¬ Master (B.next t).phase) {i : I}
    (ht : Orders.block i t) : Orders.block i (B.next t) := by
  rcases ht with rfl|rfl|rfl
  · exact .inr (.inr (B.next_a _))
  · rw [B.next_b] at hm
    exact (hm trivial).elim
  · exact .inr (.inl (B.next_z _))

private theorem no_signal (hm : ¬ Master (B.next t).phase) (s : H ⊕ I) :
    t ≠ .signal s := by
  rintro rfl
  rw [B.next_signal] at hm
  cases s <;> exact hm trivial

/-- Left-boundary test on the P table. The lost prefix is the arc to
the predecessor of the endpoint. Its delay can be strictly smaller. -/
theorem left_boundary (le : k ≤ d) (mem : left o u (B.next t) d)
    (loss : ¬left o u t k) (ne : u = B.next t → d ≠ 0) :
    LocalP u.phase (B.next t).phase := by
  obtain ⟨bound,h⟩ := mem
  have no : ¬ o.keep u t k := fun ht => loss ⟨le.trans_lt bound,ht⟩
  cases u with
  | origin => exact (no trivial).elim
  | m i =>
    refine .masters trivial ?_
    by_contra hm
    change ¬Orders.block i _ ∧ ¬o.missing i _ d at h
    apply no
    refine ⟨fun hb => h.1 (block_step hm hb),?_⟩
    rintro ⟨s,j,e,_,_⟩
    exact no_signal hm s e
  | c i =>
    refine .masters trivial ?_
    by_contra hm
    exact no (fun hb => h (block_step hm hb))
  | delta s =>
    refine .masters (by cases s <;> trivial) ?_
    by_contra hm
    exact no (fun he => (no_signal hm s he).elim)
  | a i =>
    have zero := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show d < 1 from bound))
    change Orders.block i _ at h
    rcases h with he|he|he
    · exact (ne he.symm zero).elim
    · have eq := B.next_injective (he.trans (B.next_z i).symm)
      exact (no (.inr (.inr eq))).elim
    · have eq := B.next_injective (he.trans (B.next_a i).symm)
      exact (no (.inl eq)).elim
  | b i =>
    apply LocalP.block
    change B.next t = .a i ∨ B.next t = .b i ∨ o.missing i _ d at h
    rcases h with he|he|⟨s,j,he,_,_⟩
    · rw [he]; simp [Vertex.phase]
    · rw [he]; simp [Vertex.phase]
    · rw [he]
      cases s <;> simp [Vertex.phase]
  | z i =>
    have zero := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show d < 1 from bound))
    exact (ne (Eq.symm h) zero).elim
  | signal s =>
    change B.next t = .signal s ∧ d = 0 at h
    exact (ne h.1.symm h.2).elim

/-- Right-boundary test on the Q table. Zero-delay routes through
adjacent vertices retain an allowed suffix. -/
theorem right_boundary (le : k ≤ d) (mem : right o u v d)
    (loss : ¬right o (B.next u) v k) (ne : u = v → d ≠ 0) :
    LocalQ u.phase v.phase := by
  cases u <;> simp only [right,choices] at mem
  case origin =>
    exact (ne mem.1 mem.2.symm).elim
  case m i =>
    rcases mem with ⟨e,z⟩ | ⟨rfl,_⟩ | ⟨s,j,_,rfl,_⟩
    · exact (ne e z.symm).elim
    · exact .row (by simp [Vertex.phase]) (by simp [Vertex.phase])
    · exact .row (by simp [Vertex.phase]) (by cases s <;> simp [Vertex.phase])
  case a i =>
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,_⟩ | ⟨s,j,_,rfl,_⟩
    · simp [right,choices,B.next_a,Nat.eq_zero_of_le_zero le] at loss
    · exact .row (by simp [Vertex.phase]) (by simp [Vertex.phase])
    · exact .row (by simp [Vertex.phase]) (by cases s <;> simp [Vertex.phase])
  case c i =>
    rcases mem with ⟨e,z⟩ | ⟨rfl,rfl⟩
    · exact (ne e z.symm).elim
    · simp [right,choices,B.next_c,Nat.eq_zero_of_le_zero le] at loss
  case b i =>
    rcases mem with ⟨rfl,rfl⟩ | ⟨e,z⟩ | ⟨rfl,_⟩
    · simp [right,choices,B.next_b,Nat.eq_zero_of_le_zero le] at loss
    · exact (ne e z.symm).elim
    · exact .block
  case z i =>
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨e,z⟩
    · simp [right,choices,B.next_z,Nat.eq_zero_of_le_zero le] at loss
    · simp [right,choices,B.next_z,Nat.eq_zero_of_le_zero le] at loss
    · exact (ne e z.symm).elim
  case signal s =>
    rcases mem with ⟨rfl,rfl⟩ | ⟨e,z⟩
    · simp [right,choices,B.next_signal,Nat.eq_zero_of_le_zero le] at loss
    · exact (ne e z.symm).elim
  case delta s =>
    rcases mem with ⟨e,z⟩ | ⟨rfl,_⟩
    · exact (ne e z.symm).elim
    · cases s with
      | inl => exact .ordinary
      | inr => exact .control

variable {x : Word (Vertex I (H ⊕ I))} {a i : Vertex I (H ⊕ I)}

theorem left_defect (mem : x ++ [a] ∈ B.language (left o)) (loss : x ∉ B.language (left o))
    (hd : (x ++ [a]).head? = some i) : LocalP i.phase (B.next a).phase := by
  obtain ⟨_,_,le,h,n,e⟩ := left_cut mem loss hd
  exact left_boundary le h n e

theorem right_defect (mem : a :: x ∈ B.language (right o)) (loss : x ∉ B.language (right o))
    (last : (a :: x).getLast? = some i) : LocalQ a.phase (B.next i).phase := by
  obtain ⟨_,_,le,h,n,e⟩ := right_cut mem loss last
  exact right_boundary le h n e

variable (B o)

/-- Left-side orientation. The source of the letter naming an edge is
the vertex itself and the destination is its successor. -/
theorem forward_labels :
    Labels (B.language (left o)) (B.language (right o))
      (fun a => rk (.left a.phase)) (fun a => tk (.left (B.next a).phase)) :=
  labels_of_classes (fun a => .left a.phase) (fun a => .left (B.next a).phase)
    (fun _ _ _ mem loss hd => .localLeft (left_defect mem loss hd))
    (fun _ _ _ mem loss last => .localLeft (right_defect mem loss last))

/-- Right-side orientation reverses both the edges and the words
and exchanges the two factors. -/
theorem backward_labels :
    Labels (mirror (B.language (right o))) (mirror (B.language (left o)))
      (fun a => rk (.right (B.next a).phase)) (fun a => tk (.right a.phase)) := by
  apply labels_of_classes (fun a => .right (B.next a).phase) (fun a => .right a.phase)
  · intro w e j mem loss hd
    have q : e :: w.reverse ∈ B.language (right o) := by simpa [mirror] using mem
    have last : (e :: w.reverse).getLast? = some j := by
      rw [← show (w ++ [e]).reverse = e :: w.reverse by simp,List.getLast?_reverse]
      exact hd
    exact .localRight (right_defect q loss last)
  · intro w e j mem loss last
    have p : w.reverse ++ [e] ∈ B.language (left o) := by simpa [mirror] using mem
    have hd : (w.reverse ++ [e]).head? = some j := by
      rw [← show (e :: w).reverse = w.reverse ++ [e] by simp,List.head?_reverse]
      exact last
    exact .localRight (left_defect p loss hd)

/-- For a single cycle, the local factorization and defect bounds now
supply every hypothesis of the lifting theorem. -/
theorem turns_certificate : HasFiniteCertificate (B.turns o) := by
  have : Finite (Vertex I (H ⊕ I)) := B.vertex_finite
  obtain ⟨pos,support⟩ := B.positive o
  rw [← support]
  exact edge_certificate (fun _ h => mem_chain h) (fun _ h => mem_chain h)
    (B.left_empty o) (B.right_empty o) (B.left_finite o) (B.right_finite o)
    (B.forward_labels o) pos

end Numbering

end CodeCompletion.Lift.Cycle
