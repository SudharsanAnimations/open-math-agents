import Mathlib

/-!
# OEIS A258655: a(n) = A256357(n^2)

Source: https://oeis.org/A258655
Credit: Sudharsan Rajendiran

A256357 is defined by its logarithmic generating function:
`exp( Sum_{n>=1} A256357(n) x^n / n ) = 1 + Sum_{n>=1} (x^(n^2) + x^(2 n^2))`, and
A258655(n) = A256357(n^2) for `n >= 1`. The entry conjectures that `a(4n) < 0` for `n >= 1`, and that
`a(n)` is positive if `n` is not divisible by 4.

Conventions: `F = 1 + Sum_{k>=1} (x^(k^2) + x^(2 k^2))` is the power series over `ℚ` whose `m`-th
coefficient is `[m = 0]` plus the number of `k >= 1` with `k^2 = m` plus the number of `k >= 1` with
`2 k^2 = m`. Taking `L = Sum_{n>=1} A256357(n) x^n / n` with `exp L = F` is equivalent (since `F` has
constant term 1) to `L(0) = 0` and `x L' = x F' / F`, so A256357(n) is the `n`-th coefficient of
`x F' F⁻¹` (logarithmic derivative). The conjecture is stated for all `n >= 1`.
-/

namespace OMA.S_oeis_a258655

/-- The `m`-th coefficient of `1 + Sum_{k>=1} (x^(k^2) + x^(2 k^2))`. -/
def f (m : ℕ) : ℕ :=
  (if m = 0 then 1 else 0) + ((Finset.Icc 1 m).filter (fun k => k ^ 2 = m)).card +
    ((Finset.Icc 1 m).filter (fun k => 2 * k ^ 2 = m)).card

/-- The power series `F = 1 + Sum_{k>=1} (x^(k^2) + x^(2 k^2))` over `ℚ`. -/
noncomputable def F : PowerSeries ℚ := PowerSeries.mk fun m => (f m : ℚ)

/-- A256357(n): `n` times the `n`-th coefficient of `log F`, i.e. the `n`-th coefficient of
`x F' / F`. -/
noncomputable def b (n : ℕ) : ℚ :=
  PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative ℚ F * F⁻¹)

/-- A258655(n) = A256357(n^2). -/
noncomputable def a (n : ℕ) : ℚ := b (n ^ 2)

theorem main :
    (∀ n : ℕ, 1 ≤ n → a (4 * n) < 0) ∧ (∀ n : ℕ, 1 ≤ n → ¬ 4 ∣ n → 0 < a n) := by
  sorry

end OMA.S_oeis_a258655
