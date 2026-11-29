import Mathlib

/-!
# OEIS A132411: a(0) = 0, a(1) = 1 and a(n) = n^2 - 1 for n >= 2 -- a q-series conjecture

Source: https://oeis.org/A132411
Credit: Sudharsan Rajendiran

Peter Bala conjectured (May 10 2025) that the terms of A132411 are the exponents in the expansion
of the q-series `Sum_{n >= 0} q^(2n) * Product_{k >= 2n+2} (1 - (-q)^k)
= 1 + q^3 + q^8 + q^15 + q^24 + ...`, i.e. that the series equals `Sum_{m >= 1} q^(m^2 - 1)`
(as the displayed expansion shows, the term `a(1) = 1` does not occur as an exponent; the
exponents are `a(0) = 0` and `a(n) = n^2 - 1` for `n >= 2`).

Conventions: we state the identity coefficientwise in `ℤ⟦X⟧` (with `X` playing the role of `q`):
the coefficient of `X^m` is `1` if `m + 1` is a perfect square and `0` otherwise. For the
coefficient of `X^m` only the summands with `2n ≤ m` and only the factors with `k ≤ m` matter
(the `n`-th summand is a multiple of `X^(2n)` and every factor with `k > m` is `1` modulo
`X^(m+1)`), so we take the finite partial sum over `n ≤ m` with the product truncated at `k = m`;
this is exactly the coefficient of the infinite q-series.
-/

namespace OMA.S_oeis_a132411

open PowerSeries in
/-- The truncation of Bala's q-series that determines its coefficient of `X^m`. -/
noncomputable def S (m : ℕ) : PowerSeries ℤ :=
  ∑ n ∈ Finset.range (m + 1), X ^ (2 * n) * ∏ k ∈ Finset.Icc (2 * n + 2) m, (1 - (-X) ^ k)

theorem main : ∀ m : ℕ,
    PowerSeries.coeff m (S m) = if Nat.sqrt (m + 1) ^ 2 = m + 1 then 1 else 0 := by
  sorry

end OMA.S_oeis_a132411
