module

public import CodeCompletion.LiftConcreteLayout
public import CodeCompletion.LiftCentralVisibility

/-!
# Visibility as a word coefficient

Fix a numbered cycle. A contact, followed by any number of full turn
blocks, is read by W. The only possible cut immediately before a specified
marker has that marker as its suffix. This identifies the actual
convolution coefficient with the binary visibility test, also for delayed
markers and when the suffix is empty.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Lift.Cycle.Numbering

open ThreeWordCodes ThreeWordCodes.WordSeries Vertex
open scoped ThreeWordCodes.WordSeries Classical

variable {E I S M : Type*} {l : Layout I S}

private theorem conv_term (f g : Series E) (x : Word E) :
    f x * g [] ≤ (f ⋆ g) x := by
  induction x generalizing f with
  | nil => exact le_rfl
  | cons a x ih => exact (ih (shift a f)).trans (Nat.le_add_left _ _)

private theorem atom_pos {x y : Word E} : 0 < poly {y} x ↔ x = y := by
  by_cases e : x = y <;> simp [poly,e]

/-- At a prescribed suffix, the unique cut is literal cancellation.
This also covers the empty marker. -/
theorem atom_append (f : Series E) (x y : Word E) :
    (f ⋆ poly {y}) (x ++ y) = f x := by
  induction x generalizing f with
  | nil =>
    cases y with
    | nil => simp [poly]
    | cons a y =>
      have zero : (shift a f ⋆ poly {a :: y}) y = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro h
        obtain ⟨r,s,e,_,hs⟩ := conv_pos.mp h
        obtain rfl := atom_pos.mp hs
        have := congrArg List.length e
        simp only [List.length_append,List.length_cons] at this
        omega
      rw [List.nil_append,conv_cons,zero]
      simp [poly]
  | cons a x ih =>
    have ne : a :: (x ++ y) ≠ y := by
      intro h
      have := congrArg List.length h
      simp only [List.length_append,List.length_cons] at this
      omega
    rw [List.cons_append,conv_cons,ih]
    simp [poly,ne,shift]

variable (B : Numbering l) (o : Orders I S)

/-- The Q language followed by zero or more K blocks. -/
def W : Series (Vertex I S) :=
  poly (B.language (right o)) ⋆ kleene (poly (B.turns o))

theorem W_le_one (u v : Vertex I S) (d : ℕ) :
    B.W o (B.arc u v d) ≤ 1 := by
  have b := conv_term (B.W o) (poly (B.language (left o))) (B.arc u v d)
  have e : poly (B.language (left o)) [] = 1 := by simp [poly,B.left_empty]
  rw [e,Nat.mul_one] at b
  exact b.trans_eq (B.whole o _ (B.run_arc ..).chain)

theorem W_pos (u v : Vertex I S) (d : ℕ) :
    0 < B.W o (B.arc u v d) ↔
      ∃ j q, right o u v j ∧ d = j + o.order v * q := by
  rw [W,conv_pos]
  have zero : l.extra u v v = 0 := by simp [Layout.extra,Layout.cross]
  constructor
  · rintro ⟨x,y,e,hx,hy⟩
    have run := B.run_arc u v d
    rw [← e] at run
    obtain ⟨w,rx,ry⟩ := run.split
    obtain ⟨rfl,q,rfl⟩ := ry.loop o hy
    obtain ⟨j,rfl⟩ := rx.as_arc
    rw [B.concatenate,zero,Nat.zero_add] at e
    exact ⟨j,q,(language_pos (right_unit o)).mp hx,(B.arc_inj e).symm⟩
  · rintro ⟨j,q,hj,rfl⟩
    refine ⟨B.arc u v j,B.arc v v (o.order v*q),?_,
      (language_pos (right_unit o)).mpr hj,B.loop_arc o v q⟩
    rw [B.concatenate,zero,Nat.zero_add]

theorem W_coefficient (u v : Vertex I S) (d : ℕ) :
    B.W o (B.arc u v d) =
      if ∃ j q, right o u v j ∧ d = j + o.order v * q then 1 else 0 := by
  split
  next h => exact le_antisymm (B.W_le_one o u v d) ((B.W_pos o u v d).mpr h)
  next h => exact Nat.eq_zero_of_not_pos (mt (B.W_pos o u v d).mp h)


/-- The delay on a Q contact. Values on inadmissible pairs are ignored. -/
def fee : Vertex I S → Vertex I S → ℕ
  | m i, signal s | a i, signal s => (o.delay i s).getD 0
  | delta s, signal _ => o.period s - 1
  | _, _ => 0

def allowed (u v : Vertex I S) : Prop := ∃ j, right o u v j

theorem right_fee {u v : Vertex I S} {j : ℕ} (h : right o u v j) :
    fee o u v = j := by
  cases u with
  | origin => obtain ⟨rfl,rfl⟩ := h; rfl
  | m i | a i =>
    simp only [right,choices] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨s,t,e,rfl,rfl⟩
    · rfl
    · rfl
    · simp [fee,e]
  | b i | z i =>
    simp only [right,choices] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  | c _ | signal _ | delta _ =>
    simp only [right,choices] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

theorem right_iff {u v : Vertex I S} {j : ℕ} :
    right o u v j ↔ allowed o u v ∧ fee o u v = j := by
  constructor
  · intro h
    exact ⟨⟨j,h⟩,right_fee o h⟩
  · rintro ⟨⟨k,hk⟩,rfl⟩
    rwa [right_fee o hk]

variable {B} {u v : Vertex I S} {x : Word (Vertex I S)}

theorem Runs.same_start (p : B.Runs u x w) (q : B.Runs v x w) : u = v := by
  by_cases nil : x = []
  · subst x
    cases p
    cases q
    rfl
  exact p.start q nil

variable (B)

/-- Contact delay and the crossing contributed by the final shortest arc. -/
def charge (l : Layout I S) (u v : Vertex I S) := fee o u v + l.extra u v origin

theorem atom_positive (u v : Vertex I S) (k d : ℕ) :
    0 < (B.W o ⋆ poly {B.arc v origin k}) (B.arc u origin d) ↔
      allowed o u v ∧ Visible (o.order v) (charge o l u v) k d := by
  rw [conv_pos]
  constructor
  · rintro ⟨x,y,e,hx,hy⟩
    obtain rfl := atom_pos.mp hy
    have run := B.run_arc u origin d
    rw [← e] at run
    obtain ⟨w,rx,ry⟩ := run.split
    obtain rfl := ry.same_start (B.run_arc v origin k)
    obtain ⟨n,rfl⟩ := rx.as_arc
    obtain ⟨j,q,hj,rfl⟩ := (B.W_pos o _ _ _).mp hx
    rw [B.concatenate] at e
    have := B.arc_inj e
    refine ⟨⟨j,hj⟩,q,?_⟩
    rw [charge,right_fee o hj]
    omega
  · rintro ⟨ha,q,rfl⟩
    refine ⟨B.arc u v (fee o u v + o.order v*q),_,?_,?_,atom_pos.mpr rfl⟩
    · rw [B.concatenate,charge]
      congr 1
      omega
    · exact (B.W_pos o _ _ _).mpr ⟨_,q,(right_iff o).mpr ⟨ha,rfl⟩,rfl⟩


theorem atom_coefficient (u v : Vertex I S) (k d : ℕ) :
    (B.W o ⋆ poly {B.arc v origin k}) (B.arc u origin d) =
      if allowed o u v ∧ Visible (o.order v) (charge o l u v) k d then 1 else 0 := by
  split
  next h =>
    refine le_antisymm ?_ ((B.atom_positive o u v k d).mpr h)
    obtain ⟨_,q,rfl⟩ := h
    have e : B.arc u v (fee o u v + o.order v*q) ++ B.arc v origin k =
        B.arc u origin (charge o l u v + (k + o.order v*q)) := by
      rw [B.concatenate,charge]
      congr 1
      omega
    rw [← e,atom_append]
    exact B.W_le_one o _ _ _
  next h => exact Nat.eq_zero_of_not_pos (mt (B.atom_positive o u v k d).mp h)

/-- The contact periods and delays on an indexed marker family. The
identity Q contact reaches each marker from its own vertex. -/
def timing (l : Layout I S) (site : M → Vertex I S) (delay : M → ℕ) :
    Central.Timing (Vertex I S) M where
  allowed u i := allowed o u (site i)
  cost u i := charge o l u (site i)
  period i := o.order (site i)
  delay := delay
  own i := ⟨site i,0,right_unit o _⟩

theorem atom_live (site : M → Vertex I S) (delay : M → ℕ) (u : Vertex I S) (d : ℕ) (i : M) :
    (B.W o ⋆ poly {B.arc (site i) origin (delay i)}) (B.arc u origin d) =
      (timing o l site delay).live (u,d) i :=
  B.atom_coefficient o u (site i) (delay i) d

variable [Fintype M]

/-- Multiplicities are preserved even when two indexed markers have
identical spellings. -/
def weighted (site : M → Vertex I S) (delay weight : M → ℕ) : Series (Vertex I S) :=
  fun z => ∑ i, poly {B.arc (site i) origin (delay i)} z * weight i

theorem finite_conv (f : Series E) (g : M → Series E) (weight : M → ℕ) (z : Word E) :
    (f ⋆ (fun x => ∑ i, g i x * weight i)) z = ∑ i, (f ⋆ g i) z * weight i := by
  induction z generalizing f with
  | nil => simp only [conv_nil,Finset.mul_sum,Nat.mul_assoc]
  | cons a z ih =>
    rw [conv_cons,ih]
    simp only [conv_cons,Finset.mul_sum,Nat.add_mul,Finset.sum_add_distrib,Nat.mul_assoc]

/-- Evaluation at any terminal arc is the weighted row of the concrete
visibility matrix. No reduction modulo the order is made on stored delays. -/
theorem weighted_coefficient (site : M → Vertex I S) (delay weight : M → ℕ)
    (u : Vertex I S) (d : ℕ) :
    (B.W o ⋆ B.weighted site delay weight) (B.arc u origin d) =
      ∑ i, (timing o l site delay).live (u,d) i * weight i := by
  unfold weighted
  rw [finite_conv _ (fun i => poly {B.arc (site i) origin (delay i)})]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· * weight i) (B.atom_live o site delay u d i)


theorem order_dvd (v : Vertex I S) : o.order v ∣ o.n := by
  cases v <;> first | exact dvd_refl _ | exact o.divides _ | exact o.master_dvd _ | exact one_dvd _

/-- Stable rows can always be indexed by the vertex and the residue
modulo the common order, even when some vertices are rigid. -/
def visibility (site : M → Vertex I S) (delay : M → ℕ) :
    Central.Visibility (Vertex I S × ℕ) (Vertex I S × Fin o.n) M := by
  letI : Finite (Vertex I S) := B.vertex_finite
  exact (timing o l site delay).residues o.positive (fun i => order_dvd o (site i))

theorem visibility_onto (site : M → Vertex I S) (delay : M → ℕ) :
    Function.Surjective (B.visibility o site delay).cls := by
  rintro ⟨u,i⟩
  refine ⟨(u,i.val),Prod.ext rfl (Fin.ext ?_)⟩
  exact Nat.mod_eq_of_lt i.isLt

theorem visibility_actual (site : M → Vertex I S) (delay weight : M → ℕ)
    (u : Vertex I S) (d : ℕ) :
    (B.W o ⋆ B.weighted site delay weight) (B.arc u origin d) =
      ∑ i, (B.visibility o site delay).actual (u,d) i * weight i :=
  B.weighted_coefficient o site delay weight u d

/-- For any finite family of markers, the final n-periodic values become
exact after a common finite threshold. -/
theorem eventual (site : M → Vertex I S) (delay : M → ℕ) :
    ∃ b, ∀ u d, b ≤ d → ∀ weight : M → ℕ,
      (B.W o ⋆ B.weighted site delay weight) (B.arc u origin (d + o.n)) =
      (B.W o ⋆ B.weighted site delay weight) (B.arc u origin d) := by
  let V := B.visibility o site delay
  obtain ⟨c,hc⟩ := (V.finite.image Prod.snd).bddAbove
  have stable (u : Vertex I S) (d : ℕ) (hd : c < d) :
      V.actual (u,d) = V.stable (V.cls (u,d)) := by
    by_contra h
    exact hd.not_ge (hc ⟨(u,d),h,rfl⟩)
  refine ⟨c+1,?_⟩
  intro u d hd weight
  rw [B.visibility_actual,B.visibility_actual]
  have e : V.cls (u,d + o.n) = V.cls (u,d) :=
    Prod.ext rfl (Fin.ext (Nat.add_mod_right d o.n))
  have eq := (stable u (d + o.n) (by omega)).trans
    ((congrArg V.stable e).trans (stable u d (by omega)).symm)
  exact Finset.sum_congr rfl fun i _ => congrArg (· * weight i) (congrFun eq i)

end CodeCompletion.Lift.Cycle.Numbering
