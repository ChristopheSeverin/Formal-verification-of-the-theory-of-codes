module

public import CodeCompletion.GraphSheetDefectsGap
public import CodeCompletion.GraphContinuation
public import CodeCompletion.LiftTransfer

/-! # Left attachment to a central column

The allocation is made at the exposed copies, not separately at their
incident rows. Padding the two alphabets by the absent signals of the
origins lets all columns, including the neutral one, use the same rule.
The argument d is the number of turns after the first in the gap.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Lift Lift.Cycle.Numbering Lift.Central Finset
open scoped Classical

variable {I J H G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}
    {v w : View}

/-- Restrict an allocation to the copies actually present in the outer cycle. -/
def restrictCopy (A : Grid.Axis I H) (ord : H → Bool → ℕ) (ctl : I → ℕ) :
    Reading.Graph.Copy A ⊕ I → ℕ
  | .inl a => ord a.val.1 a.val.2
  | .inr i => ctl i

theorem restrictCopy_sum (A : Grid.Axis I H) [Fintype (Reading.Graph.Copy A ⊕ I)]
    (ord : H → Bool → ℕ) (ctl : I → ℕ) (i : I) :
    (∑ a ∈ univ.filter (hits (outerAxis A) i), restrictCopy A ord ctl a) =
      ctl i + ∑ h ∈ A.row i, ord h (A.variant i h) := by
  have t : Sum.inr i ∈ univ.filter (hits (outerAxis A) i) :=
    mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [← add_sum_erase _ _ t]
  congr 1
  symm
  refine sum_bij (fun h hh => Sum.inl (exposeAt A i ⟨h,hh⟩)) ?_ ?_ ?_ ?_
  · intro h hh
    exact mem_erase.mpr ⟨by simp,mem_filter.mpr ⟨mem_univ _,(mem_outerAxis A i _).mpr ⟨hh,rfl⟩⟩⟩
  · intro h _ g _ e
    exact congrArg (fun c : Reading.Graph.Copy A => c.val.1) (Sum.inl.inj e)
  · rintro (a|j) h
    · obtain ⟨ha,e⟩ := (mem_outerAxis A i a).mp (mem_filter.mp (mem_erase.mp h).2).2
      exact ⟨a.val.1,ha,congrArg Sum.inl (Subtype.ext (Prod.ext rfl e))⟩
    · obtain ⟨ne,hj⟩ := mem_erase.mp h
      exact (ne (congrArg Sum.inr (show i = j from (mem_filter.mp hj).2).symm)).elim
  · intro h hh; rfl

namespace Sheet

def transferAxis (A : Grid.Axis I H) : Transfer.Axis I (Option H) where
  row i := (A.row i).image some
  variant i := fun h => h.elim false (A.variant i)

theorem transfer_eta (A : Grid.Axis I H) (i : I) :
    (transferAxis A).eta i = waitTime A i := by
  funext h
  cases h <;> rfl

variable (D : Sheet A B n)

def padded : Rectangle I J (Option H) (Option G) where
  left i := (D.R.left i).image some
  right j := (D.R.right j).image some
  eta i h := waitTime A i h
  eta' j g := waitTime B j g
  X h g d e := zeroPad (fun a b => D.R.X a b d e) h g
  absent_left := by
    rintro (_|h) hz (_|g) k e <;> try rfl
    exact D.R.absent_left h (fun i hi => hz i (mem_image_of_mem _ hi)) g k e
  absent_right := by
    rintro (_|g) hz (_|h) k e <;> try rfl
    exact D.R.absent_right g (fun j hj => hz j (mem_image_of_mem _ hj)) h k e
  special := by
    intro i j d e
    rw [sum_image (Option.some_injective _).injOn]
    simp only [sum_image (Option.some_injective G).injOn,zeroPad,waitTime,← D.eta,← D.eta']
    exact D.R.special i j d e

theorem padded_slice (i : I) (j : J) (d e : ℤ) :
    D.padded.slice i j d e = pad (D.R.slice i j d e) := by
  simp only [Rectangle.slice,pad,padded]
  congr 1
  funext h g
  cases h <;> cases g <;> simp [zeroPad,waitTime,D.eta,D.eta']

theorem padded_eta (i : I) (h : Option H) (_ : h ∈ (transferAxis A).row i) :
    D.padded.eta i h = (transferAxis A).eta i h := by rw [transfer_eta]; rfl

theorem padded_left (i : I) : D.padded.left i = (transferAxis A).row i := by
  simp [padded,transferAxis,D.left]


variable [Nonempty J] (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "ro" => innerOrders B hn hr

def share (d : ℕ) (s : Column ro) : Reading.Graph.Copy A ⊕ I → ℕ :=
  restrictCopy A (fun h => Transfer.Left.ord D.padded (row s.site)
    (anchor B (row s.site) s.site s.idx) (classOf (mark s.site)) d (some h))
    (Transfer.Left.ctl D.padded (transferAxis A) (row s.site)
      (anchor B (row s.site) s.site s.idx) (classOf (mark s.site)) d)

variable [Nonempty I]
variable [Fintype (Node J G)] [Fintype (Node I H)]

local notation "linkD" => D.link L R hn hl hr

theorem correction_tail (x : Node I H) (d : ℕ) (s : Column ro) :
    D.correction L R hn hl hr x d s =
      (D.atRow x d s.site s.idx).tail (waitTime A (row x)) (width A n)
        (mark x) (classOf (mark s.site)) d := by
  obtain ⟨y,e,hy,he⟩ := s
  rcases y with _|j|j|j|j|j|(g|j)|(g|j) <;> simp [base] at hy
  all_goals
    simp [correction,Qx,Virtual.expand,Lift.Cycle.Numbering.virtual,Column.parent,
      D.gap_val L R hn hl hr,mark,classOf,Slice.tail,Lift.Central.virtual,Slice.exact_delays]
  rfl


theorem share_sum [Fintype (Reading.Graph.Copy A ⊕ I)] (d : ℕ) (s : Column ro) (i : I) :
    (∑ a ∈ univ.filter (hits (outerAxis A) i), D.share hn hr d s a) =
      D.correction L R hn hl hr (.a i) d s := by
  have E := Transfer.Left.demand_eq D.padded (transferAxis A) (row s.site)
    (anchor B (row s.site) s.site s.idx) (width A n) (classOf (mark s.site))
    d D.padded_eta D.padded_left i
  rw [Transfer.Left.demand,D.padded_slice,transfer_eta] at E
  rw [share,restrictCopy_sum,D.correction_tail L R hn hl hr]
  refine Eq.trans ?_ E.symm
  congr 1
  change _ = ∑ h ∈ (A.row i).image some, _
  rw [sum_image (Option.some_injective H).injOn]
  rfl

theorem control_supply (d : ℕ) (s : Column ro) (i : I) (hd : 1 ≤ d) :
    Transfer.Left.beta D.padded (transferAxis A) (row s.site)
      (anchor B (row s.site) s.site s.idx) (width A n)
      (classOf (mark s.site)) d i =
      D.correction L R hn hl hr (.signal (.inr i)) (d-1) s := by
  rw [Transfer.Left.beta,D.padded_slice,transfer_eta,D.correction_tail L R hn hl hr]
  rw [show (d : ℤ) - 1 = ((d-1 : ℕ) : ℤ) by omega]
  rfl


/-- The allocated unit must be paid for by an early continuation or
by the actual later correction at the projected inner signal. -/
theorem share_bounds (d : ℕ) (s : Column ro) (a : Reading.Graph.Copy A ⊕ I) :
    D.share hn hr d s a ≤ 1 ∧ D.share hn hr d s a ≤
      if d < Continuation.delay true (A := A) (.signal a) then Slice.gamma (classOf (mark s.site))
      else D.correction L R hn hl hr (.signal (Continuation.forget a))
        (d - Continuation.delay true (A := A) (.signal a)) s := by
  let : Fintype I := Fintype.ofInjective (fun i => (Lift.Cycle.Vertex.a i : Node I H))
    (by intro i j h; cases h; rfl)
  let : Fintype H := Fintype.ofInjective
    (fun h => (Lift.Cycle.Vertex.signal (Sum.inl h) : Node I H))
    (by intro i j h; cases h; rfl)
  let later (h : Option H) (b : Bool) := h.elim 0 fun g =>
    D.correction L R hn hl hr (.signal (.inl g)) (d - Transfer.lag b) s
  let X := Transfer.Left.allocation D.padded (transferAxis A) (row s.site)
    (anchor B (row s.site) s.site s.idx) (width A n) (classOf (mark s.site)) d
    D.padded_eta D.padded_left later
  rcases a with c|i
  · have use : (transferAxis A).used (some c.val.1) c.val.2 := by
      obtain ⟨i,hi,e⟩ := c.property
      exact ⟨i,mem_image_of_mem _ hi,e⟩
    have e : X.share (.inl (some c.val.1,c.val.2)) = D.share hn hr d s (.inl c) := by
      change (if (transferAxis A).used (some c.val.1) c.val.2 then _ else 0) = _
      rw [ite_eq_left use]; rfl
    rw [← e]
    exact ⟨X.binary _,X.available _⟩
  · have e : X.share (.inr i) = D.share hn hr d s (.inr i) := rfl
    rw [← e]
    refine ⟨X.binary _, (X.available _).trans ?_⟩
    dsimp only [Transfer.supply]
    by_cases h : d < 1
    · rw [ite_eq_left h,ite_eq_left (show d < Continuation.delay true (A := A) (.signal (.inr i)) from h)]
    · rw [ite_eq_right h,ite_eq_right (show ¬d < Continuation.delay true (A := A) (.signal (.inr i)) from h)]
      exact (D.control_supply L R hn hl hr d s i (Nat.le_of_not_gt h)).le

theorem share_le (d : ℕ) (s : Column ro) (a : Reading.Graph.Copy A ⊕ I) :
    D.share hn hr d s a ≤
      if d < Continuation.delay true (A := A) (.signal a) then Slice.gamma (classOf (mark s.site))
      else D.correction L R hn hl hr (.signal (Continuation.forget a))
        (d - Continuation.delay true (A := A) (.signal a)) s :=
  (D.share_bounds L R hn hl hr d s a).2


omit [Nonempty I] [Fintype (Node J G)] [Fintype (Node I H)]

theorem share_binary (d : ℕ) (s : Column ro) (a : Reading.Graph.Copy A ⊕ I) :
    D.share hn hr d s a ≤ 1 := by
  rcases a with c|i
  · have bound := Transfer.Left.raw_bound D.padded (row s.site)
      (anchor B (row s.site) s.site s.idx) (classOf (mark s.site)) d (some c.val.1) c.val.2
    have le : Slice.gamma (classOf (mark s.site)) ≤ 1 := by
      generalize classOf (mark s.site) = tt; cases tt <;> simp [Slice.gamma]
    simp only [share,restrictCopy,Transfer.Left.ord,early]
    split <;> simp [bound.trans le]
  · exact Slice.control_binary _ _ _ _

theorem share_short (d : ℕ) (s : Column ro) (a : Reading.Graph.Copy A ⊕ I)
    (h : 0 < D.share hn hr d s a) : d < 2 := by
  rcases a with c|i
  · by_contra! h'
    have hz : ¬d < Transfer.lag c.val.2 := by unfold Transfer.lag; split <;> omega
    simp [share,restrictCopy,Transfer.Left.ord,early,hz] at h
  · simp only [share,restrictCopy,Transfer.Left.ctl] at h
    generalize classOf (mark s.site) = tt at h
    cases tt <;> simp [Slice.controlShare,early] at h <;> split_ifs at h <;> omega

theorem share_labels (d : ℕ) (s : Column ro) (a : Reading.Graph.Copy A ⊕ I)
    (h : 0 < D.share hn hr d s a) :
    AcrossQ (Lift.Cycle.Vertex.delta a : Node I (Reading.Graph.Copy A)).phase s.site.phase := by
  rcases a with c|i
  · exact .high (by simp [Cycle.Vertex.phase])
  · apply AcrossQ.low (by simp [Cycle.Vertex.phase])
    obtain ⟨y,e,hy,he⟩ := s
    rcases y with _|j|j|j|j|j|(g|j)|(g|j) <;> simp [base] at hy
    all_goals simp [share,restrictCopy,Transfer.Left.ctl,Slice.controlShare,classOf,
      mark,Cycle.Vertex.phase] at h ⊢

theorem share_origin (d : ℕ) (s : Column ro) (ho : s.site = .origin)
    (a : Reading.Graph.Copy A ⊕ I) : D.share hn hr d s a = 0 := by
  rcases a with c|i <;> simp [share,restrictCopy,ho,Transfer.Left.ctl,Slice.controlShare,
    Transfer.Left.ord,Transfer.Left.raw,mark,classOf,padded,zeroPad]

end Sheet
end CodeCompletion.GraphCode
