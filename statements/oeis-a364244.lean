import Mathlib

/-!
# OEIS A364244: a(n) = A143007(2n-1, n-1)

Source: https://oeis.org/A364244
Credit: Sudharsan Rajendiran

A364244(n) (offset 1) is `A143007(2n-1, n-1)`; explicitly (formula of the entry)
`a(n) = Sum_{k=0..n-1} C(2n-1,k)^2 C(3n-2-k,2n-1)^2` (data 1, 25, 1441, 107353, ...).
The Apery numbers A005259 form the main diagonal of A143007 and satisfy the supercongruences
`A005259(n p^r) ≡ A005259(n p^(r-1)) (mod p^(3r))` for all primes `p ≥ 5` and positive integers `n` and
`r`. Peter Bala conjectures that the present sequence satisfies the same supercongruences. We state
this conjecture. (The entry also suggests, with a may, a generalization to `A143007(rn - 1, sn - 1)`,
which we do not state.)

Conventions: `a : ℕ → ℤ` via the explicit binomial sum (natural subtractions exact for `n ≥ 1`,
`k ≤ n - 1`); congruences are `Int.ModEq`.
-/

namespace OMA.S_oeis_a364244

/-- A364244(n) = Sum_{k=0..n-1} C(2n-1,k)^2 C(3n-2-k,2n-1)^2. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (((2 * n - 1).choose k) ^ 2 * ((3 * n - 2 - k).choose (2 * n - 1)) ^ 2 : ℕ)

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a364244
