module

public import ThreeBinary.Polynomial

/-! # The three polynomials of the manuscript

Here `a` and `b` are one-letter monomials. Equations (1) and (3) are evaluated
directly with integer coefficients, including the negative terms of `P`. -/

@[expose] public section

namespace ThreeBinary

def a : Poly := .node 0 1 .zero
def b : Poly := .node 0 .zero 1
def t : Poly := b*a*a

/-- Left factor in (3). The parameter `Z` denotes the manuscript's `W`. -/
def leftFactor (R H v Z : Poly) : Poly :=
  R + Z * (a*b*H + v*R - 1)

/-- The signed expansion in (1). -/
def expansion (P S : Poly) : Poly :=
  1 + P * (a + b - 1) * S

/-- Page 2. The two choices of `z` share the same right factor. -/
def common (z : Poly) : Poly :=
  let h := b*b*b*b*a*b
  let v := b*b*a
  let R := 1 + a + b + b*a + b*b + t
  let H := R + a*a
  let T := 1 + a*b + b*b*a + b*a*b + h
  let I := T - h
  let J := T - a*b + t*b
  let L := a*I + b*J
  let S := T + t*L
  expansion (leftFactor R H v (z*t)) S

def M₁ : Poly := common (a*a)
def M₂ : Poly := common (t*a)

/-- Page 3. Both negative monomials occur in the same left factor. -/
def M₃ : Poly :=
  let R := 1 + a + b + b*a
  let U := b*b*b*a
  let V := U*a*b*a*a*b*a
  let J := 1 + a*b + a*b*a*b + b*b
  let I := J + b*a*b
  let B := I - a*b
  let N := a*J + b*B
  let S := J + b*a*N + t*t + t*t*t
  expansion (leftFactor R R (b*b) (U + V)) S

def X₁ := M₁.support
def X₂ := M₂.support
def X₃ := M₃.support

/-- No cancellation leaves a negative coefficient or a repeated word. -/
theorem expansions_simple : M₁.simple = true ∧ M₂.simple = true ∧ M₃.simple = true := by
  decide +kernel

/-- The three original signed polynomials are precisely the characteristic
polynomials of the enumerated codes. -/
theorem expansions_exact (w : W) :
    M₁.coeff w = (if w ∈ X₁ then 1 else 0) ∧
    M₂.coeff w = (if w ∈ X₂ then 1 else 0) ∧
    M₃.coeff w = (if w ∈ X₃ then 1 else 0) :=
  ⟨Poly.coeff_of_simple expansions_simple.1 w,
   Poly.coeff_of_simple expansions_simple.2.1 w,
   Poly.coeff_of_simple expansions_simple.2.2 w⟩

end ThreeBinary
