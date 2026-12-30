module

public import CodeCompletion.Special
public import CodeCompletion.LiftCentralRows

/-! # The rectangle on the central connector

We pass from exact-one equations with singleton masks to integer-indexed
rectangles on the central edge. No positivity or bound on the row or column
marginals is required of the model. The shifted rectangle identity proves
these bounds, including the off-diagonal ones.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion.Grid

open Reading Lift.Central

variable {I J H G : Type} {A : Axis I H} {B : Axis J G} {n : ℕ}

namespace Data

variable (D : Data A B)

theorem weight_single (u : SpecialAxis D.U n) (v : SpecialAxis D.V n)
    (i : I) (j : J) (h : ↥(A.row i)) (g : ↥(B.row j)) (k l : ℤ) :
    D.W i j h g k l =
      indicator (D.F h g (k - (offset (A.variant i h) : ℤ))
        (l - (offset (B.variant j g) : ℤ))) := by
  let c : Fin (D.U.n h) := ⟨_, Nat.mod_lt (offset (A.variant i h)) (D.U.pos h)⟩
  let d : Fin (D.V.n g) := ⟨_, Nat.mod_lt (offset (B.variant j g)) (D.V.pos g)⟩
  have eq (a : Fin (D.U.n h)) :
      D.U.mask h (A.variant i h) a.val ↔ a.val = c.val := u.2 i h h.property _ a.isLt
  have eq' (b : Fin (D.V.n g)) :
      D.V.mask g (B.variant j g) b.val ↔ b.val = d.val := v.2 j g g.property _ b.isLt
  unfold W weight
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ d)]
    · rw [eq,eq',and_iff_right rfl,and_iff_right rfl]
      have per (a b : ℤ) (p q : ℕ) :
          D.F h g (a - (↑(p % D.U.n h) : ℤ)) (b - (↑(q % D.V.n g) : ℤ)) ↔
          D.F h g (a - (p : ℤ)) (b - (q : ℤ)) := by
        rw [D.periodic, D.periodic h g (a - (p : ℤ)) (b - (q : ℤ))]
        simp [Int.sub_emod]
      exact congrArg indicator (propext (per k l _ _))
    · intro b _ hn
      have nb : b.val ≠ d.val := fun e => hn (Fin.ext e)
      rw [eq']
      simp [indicator,nb]
  · intro a _ hn
    have na : a.val ≠ c.val := fun e => hn (Fin.ext e)
    apply Finset.sum_eq_zero
    intro b _
    rw [eq]
    simp [indicator,na]

def central {pins : H → G → Prop} (s : D.Solves pins)
    (u : SpecialAxis D.U n) (v : SpecialAxis D.V n)
    (left : ∀ h, ∃ i, h ∈ A.row i) (right : ∀ g, ∃ j, g ∈ B.row j) :
    Rectangle I J H G where
  left := A.row
  right := B.row
  eta i h := offset (A.variant i h)
  eta' j g := offset (B.variant j g)
  X h g k l := indicator (D.F h g k l)
  absent_left h e := by obtain ⟨i,hi⟩ := left h; exact (e i hi).elim
  absent_right g e := by obtain ⟨j,hj⟩ := right g; exact (e j hj).elim
  special i j k l := by
    have he := weight_sum s i j k l
    simp only [weight_single D u v] at he
    rw [← Finset.sum_attach]
    apply Eq.trans _ he
    apply Finset.sum_congr rfl
    intro h _
    rw [← Finset.sum_attach]
    rfl

end Data
end CodeCompletion.Grid
