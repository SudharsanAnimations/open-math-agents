import Mathlib

/-!
# OEIS A194555: real part of i^(e^Pi); transcendence under Schanuel's conjecture

Source: https://oeis.org/A194555
Credit: Sudharsan Rajendiran

A194555 is the decimal expansion of the real part of `i^(e^π)`. The entry remarks: if Schanuel's
Conjecture is true, then `i^(e^π)` is transcendental (see Marques and Sondow 2010, p. 79). We state
this implication.

Conventions: Schanuel's Conjecture says that for `ℚ`-linearly independent complex numbers
`z_1, ..., z_n`, the field `ℚ(z_1, ..., z_n, e^{z_1}, ..., e^{z_n})` has transcendence degree at
least `n` over `ℚ`; equivalently, some `n` of the numbers `z_i, e^{z_i}` are algebraically
independent over `ℚ`. The power `i^(e^π)` is the principal value, Lean's `Complex.cpow`, that is
`exp(e^π log i) = exp(i π e^π / 2)`.
-/

namespace OMA.S_oeis_a194555

/-- Schanuel's Conjecture. -/
def Schanuel : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    ∃ f : Fin n → ℂ, (∀ j, f j ∈ Set.range z ∪ Set.range fun i => Complex.exp (z i)) ∧
      AlgebraicIndependent ℚ f

theorem main : Schanuel → Transcendental ℚ (Complex.I ^ ((Real.exp Real.pi : ℝ) : ℂ)) := by
  sorry

end OMA.S_oeis_a194555
