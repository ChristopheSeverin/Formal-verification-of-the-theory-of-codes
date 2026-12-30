module

public import CodeCompletion.GraphSheetRight

/-! # Support and labels of the two right attachment terms -/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Sheet

open Lift Lift.Cycle.Numbering Lift.Central Reading.Graph Finset ThreeWordCodes
open scoped Classical

variable {I J H G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {n : ℕ}
    {v w : View} (D : Sheet A B n) (L : Represents A v) (R : Represents B w)
    (hn : 2 ≤ n) (hl : RigidFirst A) (hr : RigidFirst B)

local notation "lo" => innerOrders A hn hl
local notation "ro" => innerOrders B hn hr
local notation "LB" => L.numbering (zone true)
local notation "RB" => R.numbering (zone false)
local notation "linkD" => D.link L R hn hl hr

variable [Fintype (Node I H)]

private theorem active {g : Copy B ⊕ J} {e : ℕ} {f : Copy B → ℕ}
    (h : 0 < rightGate g e f) :
    ∃ c : Copy B, g = .inl c ∧ e < Grid.offset c.val.2 ∧ 0 < f c := by
  rcases g with c|j
  · simp only [rightGate] at h
    split at h
    · exact ⟨c,rfl,by assumption,h⟩
    · exact (Nat.lt_irrefl _ h).elim
  · exact (Nat.lt_irrefl _ h).elim

private theorem early_two {p : Bool} {e : ℕ} (h : e < Grid.offset p) : e < 2 := by
  cases p <;> simp [Grid.offset] at h <;> omega

omit [Fintype (Node I H)] in
private theorem choice_at (g : Copy B) (e : ℕ) {i : LateIndex lo}
    (h : 0 < D.rightChoice hn hl g e i) :
    i.2 = false ∧ ∃ a : H, i.1.1 = .signal (.inl a) := by
  obtain ⟨⟨x,r⟩,b⟩ := i
  cases b <;> rcases x with _|i|i|i|i|i|(a|i)|(a|i) <;> simp [rightChoice] at h ⊢

theorem rightLoad_support (g : Copy B ⊕ J) (e : ℕ) (x : Word (Node I H))
    (h : 0 < D.rightLoad L hn hl g e x) :
    e < 2 ∧ ∃ (u : Node I H) (k : ℕ), k < n ∧ (LB).arc u .origin k = x ∧
      AcrossP u.phase (Lift.Cycle.Vertex.delta g : Node J (Copy B)).phase := by
  unfold rightLoad at h
  obtain ⟨c,rfl,he,hp⟩ := active h
  obtain ⟨i,hi,eq⟩ := (LB).weighted_pos hp
  obtain ⟨hf,a,ha⟩ := D.choice_at hn hl c e hi
  refine ⟨early_two he,i.1.1,stored lo (penalty A n) i,?_,eq,?_⟩
  · rw [stored,hf]; exact i.1.2.isLt.trans_le (order_le lo _)
  · rw [ha]; exact .signal (by simp [Cycle.Vertex.phase])


theorem rightLoad_binary (g : Copy B ⊕ J) (e : ℕ) (x : Word (Node I H)) :
    D.rightLoad L hn hl g e x ≤ 1 := by
  by_cases h : 0 < D.rightLoad L hn hl g e x
  · unfold rightLoad at h
    obtain ⟨c,rfl,he,hp⟩ := active h
    obtain ⟨i,hi,eq⟩ := (LB).weighted_pos hp
    have hf := (D.choice_at hn hl c e hi).1
    rw [rightLoad,rightGate,ite_eq_left he,weighted,sum_eq_single_of_mem i (mem_univ _)]
    · simp only [eq,poly,Set.mem_singleton_iff,ite_true,Nat.one_mul]
      unfold rightChoice
      split <;> first | exact Nat.zero_le _ | (split <;> first | exact D.R.X_le .. | exact Nat.zero_le _)
    · intro j _ ne
      by_cases hj : 0 < D.rightChoice hn hl c e j
      · have ht := (D.choice_at hn hl c e hj).1
        have no : x ≠ (LB).arc j.1.1 .origin (stored lo (penalty A n) j) := by
          intro hx
          have ev := (LB).terminal_inj (a₁ := (i.1.1,stored lo (penalty A n) i))
            (a₂ := (j.1.1,stored lo (penalty A n) j)) (eq.trans hx)
          simp only [stored,hf,ht,Bool.false_eq_true,ite_false,Prod.mk.injEq] at ev
          have index_eq (p q : NaturalIndex lo) (one : p.1 = q.1)
              (two : p.2.val = q.2.val) : p = q := by
            obtain ⟨x,k⟩ := p
            obtain ⟨y,d⟩ := q
            change x = y at one
            subst y
            rw [show k = d from Fin.ext two]
          exact ne (Prod.ext (index_eq _ _ ev.1 ev.2) (hf.trans ht.symm)).symm
        simp [poly,no]
      · simp [Nat.eq_zero_of_not_pos hj]
  · simp [Nat.eq_zero_of_not_pos h]

variable [Nonempty I] [Nonempty J] [Fintype (Node J G)]

theorem rightSupply_binary (g : Copy B ⊕ J) (e : ℕ) (x : Word (Node I H)) :
    D.rightSupply L R hn hl hr g e x ≤ 1 := by
  by_cases h : 0 < D.rightSupply L R hn hl hr g e x
  · unfold rightSupply at h
    obtain ⟨c,rfl,he,hp⟩ := active h
    obtain ⟨⟨u,k⟩,_,rfl⟩ := (LB).extend_pos hp
    rw [rightSupply,rightGate,ite_eq_left he,terminal,extend_terminal]
    exact Nat.sub_le 1 _
  · simp [Nat.eq_zero_of_not_pos h]


theorem rightSupply_support (g : Copy B ⊕ J) (e : ℕ) (x : Word (Node I H))
    (h : 0 < D.rightSupply L R hn hl hr g e x) :
    e < 2 ∧ ∃ (u : Node I H) (k : ℕ), k < n ∧ (LB).arc u .origin k = x ∧
      AcrossQ u.phase (Lift.Cycle.Vertex.delta g : Node J (Copy B)).phase := by
  unfold rightSupply at h
  obtain ⟨c,rfl,he,hp⟩ := active h
  obtain ⟨⟨u,k⟩,hu,eq⟩ := (LB).extend_pos hp
  refine ⟨early_two he,u,k,?_,eq,?_⟩
  all_goals
    change 0 < D.privateGap L R hn hl hr e c u k at hu
    rw [privateGap,D.gap_val L R hn hl hr] at hu
    simp only [copyColumn,mark,classOf] at hu
  · by_contra! hkn
    have drow (S : Slice (Option H) (Option G)) (i : I) (z : Option G) :
        S.Dg (waitTime A i) k z = 0 := by
      apply sum_eq_zero
      intro a _
      have ge := (waitBound A i a).trans (hn.trans hkn)
      simp [early,Nat.not_lt_of_ge ge]
    have late (a : Option H) : early k (width A n a) = 0 := by
      have le : width A n a ≤ n := by
        cases a <;> simp [width,Grid.Axis.period] <;> (try split_ifs) <;> omega
      simp [early,Nat.not_lt_of_ge (le.trans hkn)]
    rcases u with _|i|i|i|i|i|(a|i)|(a|i) <;> simp [Slice.table,drow,late] at hu
  · apply AcrossQ.high
    rcases u with _|i|i|i|i|i|(a|i)|(a|i) <;>
      simp [Slice.table,Cycle.Vertex.phase] at hu ⊢
    simp [atRow,window,pad,zeroPad] at hu

end CodeCompletion.GraphCode.Sheet
