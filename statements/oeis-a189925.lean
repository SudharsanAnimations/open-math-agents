import Mathlib

/-!
# OEIS A189925: expansion of theta_4/theta_3 in powers of q

Source: https://oeis.org/A189925
Credit: Sudharsan Rajendiran

A189925(n) (offset 0) is the coefficient of `q^n` in `theta_4(q)/theta_3(q)`, where
`theta_3(q) = 1 + 2 Sum_{n ≥ 1} q^(n^2)` and `theta_4(q) = 1 + 2 Sum_{n ≥ 1} (-1)^n q^(n^2)`.
The entry states the conjecture `Sum_{k ≥ 0} a(k)/exp(k Pi) = (1/2) 2^(3/4)` (= A228497).
We state it as a `HasSum` statement over the reals.

Conventions: `theta_3` and `theta_4` are formal power series over `ℚ` given by their
coefficients (`2` resp. `2 (-1)^m` at perfect squares `n = m^2 > 0`, `1` at `n = 0`, `0`
otherwise); since `theta_3` has constant term `1`, it is invertible and `a k` is the `k`-th
coefficient of `theta_4 * theta_3⁻¹` in `ℚ⟦X⟧`.
-/

namespace OMA.S_oeis_a189925

/-- `theta_3(q) = Sum_{m ∈ ℤ} q^(m^2)` as a formal power series. -/
noncomputable def theta3 : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 1 else if IsSquare n then 2 else 0

/-- `theta_4(q) = Sum_{m ∈ ℤ} (-1)^m q^(m^2)` as a formal power series. -/
noncomputable def theta4 : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 1 else if IsSquare n then 2 * (-1) ^ (Nat.sqrt n) else 0

/-- A189925(k): the `k`-th coefficient of `theta_4/theta_3`. -/
noncomputable def a (k : ℕ) : ℚ := PowerSeries.coeff k (theta4 * theta3⁻¹)

theorem main :
    HasSum (fun k : ℕ => (a k : ℝ) / Real.exp (k * Real.pi)) ((1 / 2) * (2 : ℝ) ^ ((3 : ℝ) / 4)) := by
  sorry

end OMA.S_oeis_a189925
