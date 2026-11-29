import Mathlib

/-!
# Monotonicity of the coefficient l1-norm of shifted Chebyshev polynomials

Source: https://mathoverflow.net/questions/389979
Credit: Sudharsan Rajendiran

For 0 < ρ < 1, 0 ≤ ε ≤ ρ and k ≥ 1 the asker considers the shifted, normalised Chebyshev polynomial
P_k^ε(X) = T_k(2(X+ε)/(ρ+ε) - 1) / |T_k(2(1+ε)/(ρ+ε) - 1)| on [-ε, ρ], where T_k is the Chebyshev
polynomial of the first kind, and ‖p‖₁ is the sum of the absolute values of the coefficients of p.
The asker wants to show (and reports that it holds near ε = 0 and numerically for all ε ≥ 0) that
ε ↦ ‖P_k^ε‖₁ is decreasing on [0, ρ].

Formalisation conventions: T_k is Mathlib's `Polynomial.Chebyshev.T ℝ k`; the substitution is
`Polynomial.comp` with the linear polynomial (2/(ρ+ε)) X + (2ε/(ρ+ε) - 1); decreasing is read
as non-increasing (`AntitoneOn`) on the closed interval [0, ρ].
-/

namespace OMA.S_mo_389979

open Polynomial

/-- Sum of the absolute values of the coefficients of a real polynomial. -/
noncomputable def coeffNorm (p : ℝ[X]) : ℝ :=
  ∑ i ∈ p.support, |p.coeff i|

/-- The shifted normalised Chebyshev polynomial P_k^ε on [-ε, ρ]. -/
noncomputable def P (ρ ε : ℝ) (k : ℕ) : ℝ[X] :=
  C (1 / |(Chebyshev.T ℝ (k : ℤ)).eval (2 * (1 + ε) / (ρ + ε) - 1)|) *
    (Chebyshev.T ℝ (k : ℤ)).comp (C (2 / (ρ + ε)) * X + C (2 * ε / (ρ + ε) - 1))

theorem main :
    ∀ (ρ : ℝ), 0 < ρ → ρ < 1 → ∀ (k : ℕ), 1 ≤ k →
      AntitoneOn (fun ε : ℝ => coeffNorm (P ρ ε k)) (Set.Icc 0 ρ) := by
  sorry

end OMA.S_mo_389979
