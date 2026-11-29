import Mathlib

/-!
# OEIS A004402: Expansion of 1 / Sum_{n=-oo..oo} x^(n^2)

Source: https://oeis.org/A004402
Credit: Sudharsan Rajendiran

A004402(n) (offset 0) is the coefficient of `x^n` in `1 / theta_3(x)`, where
`theta_3(x) = Sum_{n=-oo..oo} x^(n^2) = 1 + 2x + 2x^4 + 2x^9 + ...` (data: 1, -2, 4, -8, 14, -24, ...).
The conjecture recorded for this entry: `Sum_{k ≥ 0} a(k) / exp(k Pi) = Gamma(3/4) / Pi^(1/4)`
(the constant A327995).

Conventions: `theta` is the power series over `ℚ` whose coefficient of `x^m` is the number of
integers `n` with `n^2 = m` (that is `1` for `m = 0`, `2` for a positive square, `0` otherwise);
its constant coefficient is `1`, so it is invertible and `a k` is the `k`-th coefficient of its
inverse. The series identity is stated as `HasSum` in `ℝ` (the series converges absolutely, since
`1/theta_3` has radius of convergence `1 > exp(-Pi)`).
-/

namespace OMA.S_oeis_a004402

/-- `theta_3(x) = Sum_{n ∈ ℤ} x^(n^2)` as a power series over `ℚ`. -/
def theta : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m = 0 then 1 else if Nat.sqrt m ^ 2 = m then 2 else 0

/-- A004402(k): the coefficient of `x^k` in `1 / theta_3(x)`. -/
noncomputable def a (k : ℕ) : ℚ := PowerSeries.coeff k theta⁻¹

theorem main :
    HasSum (fun k : ℕ => (a k : ℝ) / Real.exp (k * Real.pi))
      (Real.Gamma (3 / 4) / Real.pi ^ ((1 : ℝ) / 4)) := by
  sorry

end OMA.S_oeis_a004402
