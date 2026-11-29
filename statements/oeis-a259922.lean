import Mathlib

/-!
# OEIS A259922: 2-adic weights of p - 1 below and above n

Source: https://oeis.org/A259922
Credit: Sudharsan Rajendiran

A259922(n) = `Σ_{2 < p ≤ n} c_p - Σ_{n < p < 2n} c_p` over primes `p`, where `2^(c_p)` is the
greatest power of 2 dividing `p - 1` (offset 1; data 0, -1, -1, -2, 2, 1, 1, 1, -3, -4, ...).
Vladimir Shevelev (Jul 2015) conjectures that there is a number `N` such that `a(n) > 0` for all
`n ≥ N`. (Numerically the last nonpositive term below 200000 is at `n = 232`.)

Conventions: `c_p = padicValNat 2 (p - 1)`; the value is an integer, so `a : ℕ → ℤ`.
-/

namespace OMA.S_oeis_a259922

/-- The exponent of the largest power of 2 dividing `p - 1`. -/
def c (p : ℕ) : ℕ := padicValNat 2 (p - 1)

/-- A259922(n). -/
def a (n : ℕ) : ℤ :=
  (∑ p ∈ (Finset.Ioc 2 n).filter Nat.Prime, (c p : ℤ)) -
    ∑ p ∈ (Finset.Ioo n (2 * n)).filter Nat.Prime, (c p : ℤ)

theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a259922
