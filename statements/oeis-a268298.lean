import Mathlib

/-!
# OEIS A268298: coefficients of Sum_{n in ℤ} x^n (1 - x^n)^(3n)

Source: https://oeis.org/A268298
Credit: Sudharsan Rajendiran

A268298 (offset 0) has g.f. `Sum_{n=-oo..+oo} x^n * (1 - x^n)^(3n)`. The entry (Paul D. Hanna)
conjectures: for `n > 0`, `a(n) = 1` if and only if `n = 3^k` for some `k ≥ 0`. We state exactly this.

Conventions (how the bilateral sum is made a formal power series over `ℚ`): the `n = 0` term is `1`;
for `n ≥ 1` the term is the polynomial `X^n (1 - X^n)^(3n)`; for `n = -m` with `m ≥ 1`, using
`1 - x^(-m) = -x^(-m) (1 - x^m)`, the term `x^(-m) (1 - x^(-m))^(-3m)` equals
`(-1)^m X^(3m^2 - m) ((1 - X^m)⁻¹)^(3m)` (this is the entry's alternative form
`Sum (-1)^n x^(3n^2 - n) / (1 - x^n)^(3n)`, read at negative indices). Every term with `n ≥ 1`
or `m ≥ 1` has order at least `n` (resp. `m`), so the coefficient of `x^k` only involves terms with
`n, m ≤ k`; `a k` is that coefficient of the finite truncation.
-/

namespace OMA.S_oeis_a268298

open PowerSeries

/-- The truncation of the bilateral sum to indices `-K ≤ n ≤ K`. -/
noncomputable def psum (K : ℕ) : PowerSeries ℚ :=
  1 + (∑ n ∈ Finset.Icc 1 K, X ^ n * (1 - X ^ n) ^ (3 * n)) +
    ∑ m ∈ Finset.Icc 1 K, (-1 : PowerSeries ℚ) ^ m * X ^ (3 * m ^ 2 - m) * ((1 - X ^ m)⁻¹) ^ (3 * m)

/-- A268298(k): the coefficient of `x^k` in `Sum_{n in ℤ} x^n (1 - x^n)^(3n)`. -/
noncomputable def a (k : ℕ) : ℚ := coeff k (psum k)

theorem main : ∀ n : ℕ, 0 < n → (a n = 1 ↔ ∃ k : ℕ, n = 3 ^ k) := by
  sorry

end OMA.S_oeis_a268298
