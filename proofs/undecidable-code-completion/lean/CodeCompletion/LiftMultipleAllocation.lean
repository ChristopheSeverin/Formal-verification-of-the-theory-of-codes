module

public import CodeCompletion.LiftMultipleGain

/-!
# Allocated corrections on actual words

The signal index may be any finite type. Only used copies are required.
The same nonnegative share is taken in every row incident to a copy.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Lift.Cycle.Numbering

open ThreeWordCodes ThreeWordCodes.WordSeries Vertex Multiple
open scoped ThreeWordCodes.WordSeries Classical

variable {E F I S J U : Type*} {l : Layout I S} {r : Layout J U}
    {L : Numbering l} {R : Numbering r} {o : Orders I S} {p : Orders J U}

private theorem conv_pull (j : E → F) (A B : Series F) (x : Word E) :
    (A ⋆ B) (x.map j) =
      ((fun y => A (y.map j)) ⋆ (fun y => B (y.map j))) x := by
  induction x generalizing A with
  | nil => rfl
  | cons a x ih =>
    rw [List.map_cons,conv_cons,ih,conv_cons]
    rfl

theorem signed_map (j : E → F) (A B : Series F) (a b : Series E) (x : Word E)
    (left : ∀ i, i <+: x → A (i.map j) = a i)
    (right : ∀ i, i <:+ x → B (i.map j) = b i) :
    signed A B (x.map j) = signed a b x := by
  have eq : (fun y : Word E => letters (y.map j)) = letters := by
    funext y
    match y with
    | [] | [_] | _ :: _ :: _ => rfl
  have e := signed_restrict (p := fun y => A (y.map j)) (q := fun y => B (y.map j))
    (p' := a) (q' := b) left right
  rw [← e]
  simp only [signed,conv_pull,eq]

theorem signed_sum {X : Type*} [Fintype X] (a : Series E) (b : X → Series E)
    (weight : X → ℕ) (x : Word E) :
    signed a (fun z => ∑ i, b i z * weight i) x =
      ∑ i, signed a (b i) x * weight i := by
  simp only [signed,finite_conv,Nat.cast_sum,Int.natCast_mul,sub_mul,Finset.sum_sub_distrib]

variable [Fintype I] [Fintype S]

namespace Continuation
variable [Fintype (Vertex I S)] [Fintype (Column o)] (D : Continuation L R o p)

/-- After the silent rows have vanished, the virtual sum consists only of
the ordinary demand and the private capacities. -/
theorem demand (u : Vertex I S) (d : ℕ) (f : ℕ → ℤ)
    (neutral : f (D.q origin).length = 0)
    (twin : ∀ i, f (D.q (b i)).length = 0) (rigid : ∀ i, f (D.q (c i)).length = 0) :
    let x := L.arc u origin d
    D.response x f =
      (∑ i, ((L.token (m i) x : ℤ) - L.token (b i) x) * f (D.q (m i)).length) +
      ∑ s, (L.token (delta s) x : ℤ) * f (D.q (delta s)).length := by
  dsimp only
  by_cases hd : d = 0
  · subst d
    cases u with
    | a i | z i | signal i =>
      rw [D.inactive _ _ (.inl (by simp [base]))]
      simp [token_arc]
    | origin | m _ | c _ | b _ | delta _ =>
      rw [D.active _ rfl]
      simp [token_arc,contribution,Column.parent,neutral,twin,rigid,ite_mul]
  · rw [D.inactive _ _ (.inr hd)]
    simp [token_arc,hd]

omit [Fintype I] [Fintype S] in
/-- At gap zero, if G vanishes at the origin and only the neutral
continuation is empty, the coefficient is nonnegative. -/
theorem zero_gap (u : Vertex I S) (d : ℕ) (G : ℕ → ℕ) (gamma : ℕ)
    (hn : ∀ v, v ≠ origin → 0 < (D.q v).length) (quiet : G 0 = 0) :
    0 ≤ D.response (L.arc u origin d) (Transfer.cuts G gamma 0) := by
  rw [response_apply]
  refine Finset.sum_nonneg fun s _ => mul_nonneg (Int.natCast_nonneg _) ?_
  unfold contribution
  cases h : s.parent with
  | none =>
    simp [Transfer.cuts_eq,quiet]
    split <;> omega
  | some t =>
    obtain ⟨⟨i,hs,ht⟩,_⟩ := (Column.parent_iff s t).mp h
    simp [Transfer.cuts_eq,hs,ht,hn (b i) (by simp),hn (m i) (by simp)]

theorem allocated (h : Outer l o) (u : Vertex I S) (d : ℕ) (f : ℕ → ℤ)
    (neutral : f (D.q origin).length = 0)
    (twin : ∀ i, f (D.q (b i)).length = 0) (rigid : ∀ i, f (D.q (c i)).length = 0)
    (share cap : S → ℕ)
    (dispatch : ∀ i, f (D.q (m i)).length =
      ↑(∑ s with incident o i s, share s))
    (supply : ∀ s, f (D.q (delta s)).length = cap s)
    (bound : ∀ s, share s ≤ cap s) :
    let x := L.arc u origin d
    D.response x f + signed (L.P o) (L.weighted delta (fun _ => 0) share) x =
      ↑(∑ s, (L.token (signal s) x * share s + L.token (delta s) x * (cap s - share s))) := by
  let x := L.arc u origin d
  let load (i : I) := ∑ s with incident o i s, share s
  let inc (i : I) (s : S) : ℕ := if incident o i s then 1 else 0
  have e (i : I) : load i = ∑ s, inc i s * share s := by
    simp [load,inc,Finset.sum_filter,ite_mul]
  have z : signed (L.P o) (L.weighted delta (fun _ => 0) share) x =
      ∑ s, signed (L.P o) (L.token (delta s)) x * share s :=
    signed_sum (L.P o) (fun s => L.token (delta s)) share x
  dsimp only
  rw [D.demand u d f neutral twin rigid,z]
  simp only [dispatch,supply]
  exact Central.allocation_identity
    (fun i => (L.token (m i) x : ℤ) - L.token (b i) x) inc load
    (fun s => L.token (delta s) x) (fun s => L.token (signal s) x) share cap
    (fun s => signed (L.P o) (L.token (delta s)) x) e bound (h.gain L u d)


/-- The extra opposite correction replaces the initial private
coefficient by an upper bound before applying the same allocation. -/
theorem allocated_right (h : Outer l o) (u : Vertex I S) (d : ℕ) (f : ℕ → ℤ)
    (neutral : f (D.q origin).length = 0)
    (twin : ∀ i, f (D.q (b i)).length = 0) (rigid : ∀ i, f (D.q (c i)).length = 0)
    (share cap : S → ℕ)
    (dispatch : ∀ i, f (D.q (m i)).length = ↑(∑ s with incident o i s, share s))
    (bound : ∀ s, share s ≤ cap s) :
    let x := L.arc u origin d
    0 ≤ signed (L.P o) (L.weighted delta (fun _ => 0) share) x + D.response x f +
      ∑ s, (L.token (delta s) x : ℤ) * ((cap s : ℤ) - f (D.q (delta s)).length) := by
  let x := L.arc u origin d
  let load (a : I) := ∑ s with incident o a s, share s
  let inc (a : I) (s : S) : ℕ := if incident o a s then 1 else 0
  have eq (a : I) : load a = ∑ s, inc a s * share s := by
    simp [load,inc,Finset.sum_filter,ite_mul]
  have z : signed (L.P o) (L.weighted delta (fun _ => 0) share) x =
      ∑ s, signed (L.P o) (L.token (delta s)) x * share s :=
    signed_sum (L.P o) (fun s => L.token (delta s)) share x
  have cert := Central.allocation_identity
    (fun a => (L.token (m a) x : ℤ) - L.token (b a) x) inc load
    (fun s => L.token (delta s) x) (fun s => L.token (signal s) x) share cap
    (fun s => signed (L.P o) (L.token (delta s)) x) eq bound (h.gain L u d)
  dsimp only
  rw [z,D.demand u d f neutral twin rigid]
  simp only [dispatch,mul_sub,Finset.sum_sub_distrib]
  unfold load at cert
  have pos := (Int.natCast_nonneg _).trans_eq cert.symm
  dsimp only [x] at *
  omega


/-- The measured strict-prefix data and the two independent correction
terms suffice for positivity. A zero last term gives the one-sided case
when cap equals the initial private contribution. -/
theorem attachment_nonneg (h : Outer l o) (u : Vertex I S) (d : ℕ)
    (A B : Series E) (i : Vertex I S → E) (y : E) (j : Vertex J U → E)
    (t : Word (Vertex J U)) (z : E) (v : Word E)
    (ht : R.Runs origin t origin)
    (share cap : S → ℕ)
    (bound : ∀ s, share s ≤ cap s)
    (localP : ∀ w, w <+: L.arc u origin d → A (w.map i) = L.P o w)
    (crossP : ∀ a, a <+: t → A ((L.arc u origin d).map i ++ y :: a.map j) =
      D.correctP (L.arc u origin d) a)
    (spanQ : ∀ w, w <:+ L.arc u origin d →
      B (w.map i ++ y :: (t.map j ++ z :: v)) = L.weighted delta (fun _ => 0) share w)
    (data :
      let f := Transfer.cuts (suffixes B (t.map j) z v) (B v) t.length
      f (D.q origin).length = 0 ∧
      (∀ a, f (D.q (b a)).length = 0) ∧ (∀ a, f (D.q (c a)).length = 0) ∧
      (∀ a, f (D.q (m a)).length = ↑(∑ s with incident o a s, share s)) ∧
      signed (fun b => A ((L.arc u origin d).map i ++ y :: (t.map j ++ z :: b))) B v =
        ∑ s, (L.token (delta s) (L.arc u origin d) : ℤ) *
          ((cap s : ℤ) - f (D.q (delta s)).length)) :
    0 ≤ signed A B ((L.arc u origin d).map i ++ y :: (t.map j ++ z :: v)) := by
  let f := Transfer.cuts (suffixes B (t.map j) z v) (B v) t.length
  let x := L.arc u origin d
  obtain ⟨hn,hb,hc,hm,hlast⟩ := data
  have e := D.attachment A B (x.map i) y j t z v x (L.run_arc ..) ht
    (localP _ (List.prefix_refl _)) crossP
  rw [signed_map i _ _ (L.P o) (L.weighted delta (fun _ => 0) share) x localP spanQ,
    hlast] at e
  rw [e]
  exact D.allocated_right h u d f hn hb hc share cap hm bound

end Continuation
end CodeCompletion.Lift.Cycle.Numbering
