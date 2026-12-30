module

public import CodeCompletion.ClockMasks
public import CodeCompletion.ClockRun
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-! # The masked clock and computation system

Each arrow includes an existential, freshly chosen binary continuation.
The masks and the constant equations are common to an entire direction.
This formulation uses no orthogonal maps as input.
-/

@[expose] public section
noncomputable section
namespace CodeCompletion.Clock

variable {I J K : Type*} [Fintype I] [AddCommGroup I] [Fintype J] [AddCommGroup J]

structure Masks (I : Type*) [Fintype I] [AddCommGroup I] where
  A : I → ℝ
  B : I → ℝ
  constant : ∃ f, conv A f = (fun _ => 1) ∧ conv B f = (fun _ => 1)

namespace Masks

def Arrow (M : Masks I) (f g : I → ℝ) : Prop :=
  ∃ t : Triple M.A M.B, conv M.A t.f = f ∧ conv M.B t.f = g

variable {M : Masks I} {f g : I → ℝ}

theorem Arrow.src (a : M.Arrow f g) : Binary f := by
  obtain ⟨t, rfl, _⟩ := a
  exact t.first

theorem Arrow.dst (a : M.Arrow f g) : Binary g := by
  obtain ⟨t, _, rfl⟩ := a
  exact t.middle

private def bits (f : I → ℝ) : I → Bool := fun i => decide (f i = 1)

omit [Fintype I] [AddCommGroup I] in
private theorem bits_inj (hf : Binary f) (hg : Binary g) (e : bits f = bits g) :
    f = g := by
  funext i
  have he := congrFun e i
  rcases hf i with a|a <;> rcases hg i with b|b <;> simp [bits, a, b] at he ⊢

/-- There are only finitely many distinct binary source-target pairs.
Consequently one isometry works for *every* arrow with these masks. -/
theorem realize (M : Masks I) : ∃ T : Shift I, ∀ {f g}, M.Arrow f g → T.act f = g := by
  classical
  let D := {p : (I → ℝ) × (I → ℝ) // M.Arrow p.1 p.2}
  let toBits : D → (I → Bool) × (I → Bool) := fun d => (bits d.val.1, bits d.val.2)
  have hi : Function.Injective toBits := by
    intro a b h
    apply Subtype.ext
    apply Prod.ext
    · exact bits_inj a.property.src b.property.src (congrArg Prod.fst h)
    · exact bits_inj a.property.dst b.property.dst (congrArg Prod.snd h)
  let : Fintype D := Fintype.ofInjective toBits hi
  let ts : D → Triple M.A M.B := fun d => Classical.choose d.property
  obtain ⟨T, ht⟩ := common_isometry ts M.constant
  refine ⟨T, ?_⟩
  intro f g h
  let d : D := ⟨(f,g), h⟩
  have link : conv M.A (ts d).f = f ∧ conv M.B (ts d).f = g :=
    Classical.choose_spec d.property
  exact (congrArg T.act link.1.symm).trans ((ht d).trans link.2)

end Masks

/-- The arrow and local constraints. Axis-indexed letters denote the
corresponding shifted arrays. In particular, EX and EY are separate copies. -/
structure System (I J : Type*) (R : Rule K) [Fintype I] [AddCommGroup I]
    [Fintype J] [AddCommGroup J] where
  X : Masks I
  Y : Masks J
  u : I → ℝ
  v : J → ℝ
  ux : I → ℝ
  vy : J → ℝ
  E : I → J → ℝ
  EX : I → J → ℝ
  EY : I → J → ℝ
  L : I → J → ℝ
  LX : I → J → ℝ
  LY : I → J → ℝ
  H : I → J → K → ℝ
  P : I → J → K → ℝ
  N : I → J → K → ℝ
  F : I → J → K → ℝ
  hu : ∃ x, u x = 1
  hv : ∃ y, v y = 1
  au : X.Arrow u ux
  av : Y.Arrow v vy
  left : ∀ x, u x = 1 → E x = v
  right : ∀ y, v y = 1 → (fun x => E x y) = u
  ex : ∀ y, X.Arrow (fun i => E i y) (fun i => EX i y)
  ey : ∀ x, Y.Arrow (E x) (EY x)
  fixed : ∀ y, X.Arrow (fun i => EY i y) (fun i => E i y)
  lx : ∀ y, X.Arrow (fun i => L i y) (fun i => LX i y)
  ly : ∀ x, Y.Arrow (L x) (LY x)
  vertical : ∀ x y, LY x y - L x y = E x y - vy y
  horizontal : ∀ x y, LX x y - L x y = ux x - EX x y
  prev : ∀ y k, X.Arrow (fun i => P i y k) (fun i => H i y k)
  succ : ∀ y k, X.Arrow (fun i => H i y k) (fun i => N i y k)
  future : ∀ x k, Y.Arrow (fun j => H x j k) (fun j => F x j k)
  initial : ∀ x y, v y = 1 → H x y = R.start (u x)
  step : ∀ x y, vy y = 0 →
    let a := u x
    let b := ux x
    let l := boundary a (H x y) (P x y)
    let r := boundary b (H x y) (N x y)
    R.allowed a b l (H x y) r ∧ F x y = R.update a b l (H x y) r
  terminal : ∀ x y, vy y = 1 → R.final (H x y)

namespace System

variable {R : Rule K} (W : System I J R)

include W in
/-- Soundness with no positivity, support or invertibility assumptions on masks. -/
theorem forces_acceptance : ∃ h, R.Accepts h := by
  obtain ⟨T, ht⟩ := W.X.realize
  obtain ⟨S, hs⟩ := W.Y.realize
  have he : ∀ i, S.act (W.E i) = W.EY i := fun i => hs (W.ey i)
  have hu := ht W.au
  have hv := hs W.av
  let C : Data I J := {
    T, S, u := W.u, v := W.v, E := W.E, L := W.L
    bu := W.au.src
    bv := W.av.src
    hu := W.hu
    hv := W.hv
    be := fun i => (W.ey i).src
    bs := fun i => (he i).symm ▸ (W.ey i).dst
    left := W.left
    right := W.right
    fixed := by
      intro y
      simp only [he]
      exact ht (W.fixed y)
    vertical := by
      intro x y
      rw [hs (W.ly x), hv]
      exact W.vertical x y
    horizontal := by
      intro x y
      rw [ht (W.lx y), hu, ht (W.ex y)]
      exact W.horizontal x y }
  let Z : Tableau C R := {
    H := W.H, P := W.P, N := W.N, F := W.F
    bH := fun x y k => (W.prev y k).dst x
    bP := fun x y k => (W.prev y k).src x
    bN := fun x y k => (W.succ y k).dst x
    bF := fun x y k => (W.future x k).dst y
    prev := fun y k => ht (W.prev y k)
    succ := fun y k => ht (W.succ y k)
    future := fun x k => hs (W.future x k)
    initial := W.initial
    step := by
      intro x y
      simpa only [C, hu, hv] using W.step x y
    terminal := by
      intro x y
      simpa only [C, hv] using W.terminal x y }
  obtain ⟨h, _, a⟩ := Z.forces_acceptance
  exact ⟨h, a⟩

end System
end CodeCompletion.Clock
