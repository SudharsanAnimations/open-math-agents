import Mathlib

/-!
# OEIS A194554: Schanuel's conjecture and the transcendence of i^(e^Pi)

Source: https://oeis.org/A194554
Credit: Sudharsan Rajendiran

A194554 is the decimal expansion of the absolute value of the imaginary part of `i^(e^Pi)`, where
`i = sqrt(-1)`. The entry notes: if Schanuel's conjecture is true, then `i^e^Pi` is transcendental
(Marques and Sondow 2010, p. 79). We state this implication.

Conventions: `i^(e^Pi)` is the complex power `Complex.I ^ (Real.exp Real.pi : ℂ)` with Mathlib's
principal branch, i.e. `exp(i Pi e^Pi / 2)`. Schanuel's conjecture is stated in its
transcendence-degree form: for `ℚ`-linearly independent `z_1, ..., z_n ∈ ℂ`, the field
`ℚ(z_1, ..., z_n, e^z_1, ..., e^z_n)` has transcendence degree at least `n` over `ℚ`.
-/

namespace OMA.S_oeis_a194554

/-- Schanuel's conjecture in its transcendence-degree formulation. -/
def SchanuelConjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    n ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

theorem main : SchanuelConjecture →
    Transcendental ℚ (Complex.I ^ ((Real.exp Real.pi : ℝ) : ℂ)) := by
  sorry

end OMA.S_oeis_a194554
