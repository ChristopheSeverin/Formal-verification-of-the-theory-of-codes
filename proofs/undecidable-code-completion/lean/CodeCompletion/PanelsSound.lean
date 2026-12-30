module

public import CodeCompletion.PanelsLinks
public import CodeCompletion.Replicate

/-! # Soundness of the finite rectangle construction -/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective.Links

open Grid Grid.Panels Finset Reading
open scoped Classical

variable {e : Instructions} {D : Tables e}

theorem independentU (k l : ℤ) :
    sample e D k l (.inl (.inl false)) = sample e D k 0 (.inl (.inl false)) := by
  let a := mark e false
  have fix : D.V.n a = 1 := D.V.fixed a (show true ≠ false by decide)
  change D.weight a a false false k l = D.weight a a false false k 0
  unfold Grid.Data.weight
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  have he : D.F a a (k-c.val) (l-d.val) ↔ D.F a a (k-c.val) (0-d.val) := by
    rw [D.periodic a a (k-c.val) (l-d.val), D.periodic a a (k-c.val) (0-d.val)]
    simp [fix]
  rw [he]

theorem independentV (k l : ℤ) :
    sample e D k l (.inl (.inl true)) = sample e D 0 l (.inl (.inl true)) := by
  let a := mark e true
  have fix : D.U.n a = 1 := D.U.fixed a (show false ≠ true by decide)
  change D.weight a a false false k l = D.weight a a false false 0 l
  unfold Grid.Data.weight
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  have he : D.F a a (k-c.val) (l-d.val) ↔ D.F a a (0-c.val) (l-d.val) := by
    rw [D.periodic a a (k-c.val) (l-d.val), D.periodic a a (0-c.val) (l-d.val)]
    simp [fix]
  rw [he]

theorem marked (sol : Good e D) (b : Bool) :
    ∃ c d : ℕ, c < D.U.n (mark e b) ∧ d < D.V.n (mark e b) ∧
      sample e D c d (.inl (.inl b)) = 1 := by
  obtain ⟨pin,⟨c,hc,mc⟩,⟨d,hd,md⟩⟩ := mark_values sol b
  refine ⟨c,d,hc,hd,le_antisymm ?_ ?_⟩
  · have eq := exact_sample sol c d _ (marker_mem e b)
    rw [← eq]
    exact single_le_sum (f := sample e D c d) (fun _ _ => Nat.zero_le _)
      (by simp [cover])
  · let a := mark e b
    change 1 ≤ D.weight a a false false c d
    unfold Grid.Data.weight
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (⟨c,hc⟩ : Fin (D.U.n a))))
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (⟨d,hd⟩ : Fin (D.V.n a))))
    simp [a,indicator,mc,md,pin]

def common (e : Instructions) := tag e (.inl (.inr none))

theorem solvable (sol : Good e D) : Solvable e := by
  let n := D.U.n (common e) * D.U.n (mark e false)
  let m := D.V.n (common e) * D.V.n (mark e true)
  let _ : NeZero n := ⟨(Nat.mul_pos (D.U.pos _) (D.U.pos _)).ne'⟩
  let _ : NeZero m := ⟨(Nat.mul_pos (D.V.pos _) (D.V.pos _)).ne'⟩
  apply Measurements.solvable (D := D) (n := n) (m := m)
  refine {
    y := fun i j => sample e D i.val j.val
    tests := fun _ _ => exact_sample sol _ _
    h := common e
    g := common e
    horizontal := dvd_mul_right _ _
    vertical := dvd_mul_right _ _
    markerU := fun _ _ => independentU _ _
    markerV := fun _ _ => independentV _ _
    hu := ?_
    hv := ?_
    rows := ?_
    cols := ?_ }
  · obtain ⟨c,d,hc,_,he⟩ := marked sol false
    have le : D.U.n (mark e false) ≤ n := Nat.le_of_dvd (NeZero.pos n) (dvd_mul_left _ _)
    exact ⟨⟨c,hc.trans_le le⟩,(independentU _ _).symm.trans he⟩
  · obtain ⟨c,d,_,hd,he⟩ := marked sol true
    have le : D.V.n (mark e true) ≤ m := Nat.le_of_dvd (NeZero.pos m) (dvd_mul_left _ _)
    exact ⟨⟨d,hd.trans_le le⟩,(independentV _ _).symm.trans he⟩
  · intro j p _
    exact ⟨tag e (.inl (.inr (some p))),fun _ _ => rfl⟩
  · intro i p _
    exact ⟨tag e (.inl (.inr (some p))),fun _ _ => rfl⟩


open Grid.Replicate

theorem finiteLive {I H : Type} [Finite I] (A : Axis I H) :
    Finite (Live A) := by
  let f : ((i : I) × ↥(A.row i)) → Live A :=
    fun p => ⟨p.2.val,p.1,p.2.property⟩
  let _ := Fintype.ofFinite I
  apply Finite.of_surjective f
  rintro ⟨h,i,hi⟩
  exact ⟨⟨i,⟨h,hi⟩⟩,rfl⟩

instance finiteEquation (e : Instructions) : Finite (Equation e) :=
  Finite.of_injective (fun i : Equation e =>
    (⟨i.val,List.mem_toFinset.mpr i.property⟩ : ↥(equations e).toFinset))
    (fun _ _ h => Subtype.ext (congrArg (fun t : ↥(equations e).toFinset => t.val) h))

abbrev Rows (e : Instructions) := Equation e ⊕ (scheme e).Test
abbrev Left (e : Instructions) := Live (scheme e).leftAxis
abbrev Right (e : Instructions) := Live (scheme e).rightAxis
abbrev AxisI (e : Instructions) := Rows e × (Left e → Bool)
abbrev AxisJ (e : Instructions) := Rows e × (Right e → Bool)
abbrev AxisH (e : Instructions) := Left e × Bool
abbrev AxisG (e : Instructions) := Right e × Bool

instance leftFinite (e : Instructions) : Finite (Left e) := finiteLive _
instance rightFinite (e : Instructions) : Finite (Right e) := finiteLive _

abbrev A (e : Instructions) : Axis (AxisI e) (AxisH e) := normalized (scheme e).leftAxis
abbrev B (e : Instructions) : Axis (AxisJ e) (AxisG e) := normalized (scheme e).rightAxis
abbrev origin (e : Instructions) :=
  normalizedPins (scheme e).leftAxis (scheme e).rightAxis ((scheme e).prescribed required)

theorem sound (P : Grid.Data (A e) (B e)) (h : P.Solves (origin e)) : Solvable e := by
  obtain ⟨D,s⟩ := (normalized_solves (scheme e).leftAxis (scheme e).rightAxis
    ((scheme e).prescribed required)).mp ⟨P,h⟩
  exact solvable s

theorem halts_of_rectangles {k : ℕ}
    (P : Grid.Data (A (instructions k)) (B (instructions k)))
    (h : P.Solves (origin (instructions k))) : CodeCompletion.Halts k :=
  (instructions_iff k).mp (sound P h)

end CodeCompletion.Clock.Post.Effective.Links
