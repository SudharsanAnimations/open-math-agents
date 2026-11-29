import Mathlib

/-!
# The logarithmic root discriminant of an integer polynomial is log D + O(log of its l1 norm)

Source: https://mathoverflow.net/questions/311632
Credit: Sudharsan Rajendiran

For an integer polynomial `P ≠ 0` of degree `D ≥ 1` without multiple complex roots, let
`d(P) = (1/D) log |Disc(P)|` be its logarithmic root discriminant and `ℓ^1(P)` the sum of the
absolute values of its coefficients. The upper bound `d(P) ≤ log D + 2 log ℓ^1(P)` follows from
Mahler's inequality. The question asks whether `d(P) = log D + O(log ℓ^1(P))` with an absolute
implied constant, i.e. whether there is a constant `C` with `|d(P) - log D| ≤ C log ℓ^1(P)` for all
such `P`.

Conventions: `P : ℤ[X]` with `1 ≤ P.natDegree = D`; having no multiple complex roots is
`(P.map (Int.castRingHom ℂ)).Separable`. `Disc(P)` is `Polynomial.discr P` (normalized so that a
quadratic `a x^2 + b x + c` has discriminant `b^2 - 4ac`), and `ℓ^1(P)` is
`∑ i ∈ P.support, |P.coeff i|`. The constant `C` is a real number independent of `P`.
-/

namespace OMA.S_mo_311632

/-- `ℓ^1(P)`: the sum of the absolute values of the coefficients of `P`. -/
def l1 (P : Polynomial ℤ) : ℤ := ∑ i ∈ P.support, |P.coeff i|

/-- `d(P) = (1/D) log |Disc(P)|`, the logarithmic root discriminant. -/
noncomputable def d (P : Polynomial ℤ) : ℝ :=
  Real.log |(P.discr : ℝ)| / P.natDegree

theorem main :
    ∃ C : ℝ, ∀ P : Polynomial ℤ, 1 ≤ P.natDegree → (P.map (Int.castRingHom ℂ)).Separable →
      |d P - Real.log P.natDegree| ≤ C * Real.log (l1 P) := by
  sorry

end OMA.S_mo_311632
