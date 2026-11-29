import Mathlib

/-!
# OEIS A227845: a(p-1) == 0 (mod p^2) for primes p with primitive root -2

Source: https://oeis.org/A227845
Credit: Sudharsan Rajendiran

A227845 (offset 0) has g.f. `Sum_{n ≥ 0} x^n / (1-x)^(2n+1) * (Sum_{k=0..n} C(n,k)^2 x^k)^2`
(data: 1, 2, 7, 28, 125, 590, ...). Peter Bala conjectured (Sep 19 2025): if `p` is a prime in
A105874 (primes for which `-2` is a primitive root), then `a(p-1) ≡ 0 (mod p^2)` (checked up to
`p = 24239`).

Conventions: the g.f. is a power series over `ℚ`; the `n`-th summand is a multiple of `x^n`, so
the coefficient of `x^m` is the coefficient of the finite partial sum over `n ≤ m`, and `a m` is
defined that way (with `(1-x)^(2n+1)` inverted in `ℚ⟦X⟧`). The terms are integers, and the
congruence is stated as `a (p - 1) = p^2 * z` for an integer `z`. `-2` is a primitive root modulo
the prime `p` iff `orderOf (-2 : ZMod p) = p - 1`.
-/

namespace OMA.S_oeis_a227845

open PowerSeries in
/-- A227845(m): the coefficient of `x^m` in the g.f. (via the partial sum over `n ≤ m`). -/
noncomputable def a (m : ℕ) : ℚ :=
  PowerSeries.coeff m (∑ n ∈ Finset.range (m + 1),
    X ^ n * ((1 - X) ^ (2 * n + 1))⁻¹ *
      (∑ k ∈ Finset.range (n + 1), PowerSeries.C ((n.choose k : ℚ) ^ 2) * X ^ k) ^ 2)

theorem main : ∀ p : ℕ, p.Prime → orderOf (-2 : ZMod p) = p - 1 →
    ∃ z : ℤ, a (p - 1) = (p : ℚ) ^ 2 * z := by
  sorry

end OMA.S_oeis_a227845
