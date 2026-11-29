import Mathlib

/-!
# OEIS A231274: g.f. Sum_{n>=0} x^n Product_{k=1..n} (k + x)/(1 - k x - x^2)

Source: https://oeis.org/A231274
Credit: Sudharsan Rajendiran

A231274 has g.f. `Sum_{n>=0} x^n * Product_{k=1..n} (k + x)/(1 - k*x - x^2)`. Peter Bala conjectured
(Jul 06 2025) the alternative g.f.
`1/2 + (1/2) * Sum_{n>=0} (2x)^n * Product_{k=1..n} (k + x)/(1 + k*x)`.

Conventions: we work in formal power series over `ℚ`; division by `1 - k X - X^2` and by `1 + k X` is
multiplication by the power-series inverse (well defined since the constant term is `1`). The `m`-th
summand of either series is `X^m` times a power series, so the coefficient of `x^n` of the infinite
sum equals that of the partial sum over `m = 0..n`. We define `a n` as that coefficient of the
defining series and state that the coefficients of the conjectured series agree with `a n` for
every `n` (offset 0).
-/

namespace OMA.S_oeis_a231274

open PowerSeries

/-- A231274(n): the coefficient of `x^n` in `Sum_{m>=0} x^m Product_{k=1..m} (k + x)/(1 - k x - x^2)`,
computed from the partial sum over `m ≤ n` (later summands have order greater than `n`). -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n (∑ m ∈ Finset.range (n + 1),
    X ^ m * ∏ k ∈ Finset.Icc 1 m, ((k : PowerSeries ℚ) + X) * (1 - (k : PowerSeries ℚ) * X - X ^ 2)⁻¹)

theorem main : ∀ n : ℕ,
    coeff n (PowerSeries.C (1 / 2 : ℚ) + PowerSeries.C (1 / 2 : ℚ) * ∑ m ∈ Finset.range (n + 1),
      (2 * X) ^ m * ∏ k ∈ Finset.Icc 1 m, ((k : PowerSeries ℚ) + X) * (1 + (k : PowerSeries ℚ) * X)⁻¹) =
      a n := by
  sorry

end OMA.S_oeis_a231274
