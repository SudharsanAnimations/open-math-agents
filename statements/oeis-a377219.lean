import Mathlib

/-!
# OEIS A377219: the o.g.f. A(x) with [x^n] A(x)^(120 n) = (5 n)!/n!^5

Source: https://oeis.org/A377219
Credit: Sudharsan Rajendiran

A377219 is the expansion of the o.g.f. `A(x)` defined by `[x^n] A(x)^(120 n) = (5 n)!/n!^5` for
`n >= 0` (offset 0, `A(0) = 1`). The entry conjectures that for all positive integers `r` and `s`
the sequence `v(r,s; n) = [x^(s n)] A(x)^(r n)` satisfies the same supercongruences as the
central binomial coefficients, namely `v(r,s; n p^k) = v(r,s; n p^(k-1)) (mod p^(3k))` for all
primes `p >= 5` and positive integers `n` and `k`.

Conventions: `A` is not built explicitly; instead the theorem quantifies over every power series
`A` over `ℚ` with constant coefficient `1` and `[x^n] A^(120 n) = (5 n)!/n!^5` for all `n`
(these conditions determine `A` uniquely, since `[x^n] A^(120 n)` equals `120 n` times the
`n`-th coefficient plus terms involving lower coefficients). The congruence is stated as
divisibility of the difference by `p^(3k)` in the integers:
`∃ z : ℤ, v(n p^k) - v(n p^(k-1)) = p^(3k) z` in `ℚ`.
-/

namespace OMA.S_oeis_a377219

/-- The defining property of the o.g.f. `A(x)` of A377219: `A(0) = 1` and
`[x^n] A(x)^(120 n) = (5 n)!/n!^5` for all `n`. -/
def IsGF (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 1 ∧
    ∀ n : ℕ, PowerSeries.coeff n (A ^ (120 * n)) =
      (((5 * n).factorial : ℚ) / ((n.factorial : ℚ) ^ 5))

/-- `v(r,s; n) = [x^(s n)] A(x)^(r n)`. -/
noncomputable def v (A : PowerSeries ℚ) (r s n : ℕ) : ℚ :=
  PowerSeries.coeff (s * n) (A ^ (r * n))

theorem main :
    ∀ A : PowerSeries ℚ, IsGF A →
      ∀ r s p n k : ℕ, 1 ≤ r → 1 ≤ s → p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
        ∃ z : ℤ, v A r s (n * p ^ k) - v A r s (n * p ^ (k - 1)) =
          ((p : ℚ) ^ (3 * k)) * (z : ℚ) := by
  sorry

end OMA.S_oeis_a377219
