import Mathlib

/-!
# OEIS A364243: a(n) = A108625(2n-1, n-1)

Source: https://oeis.org/A364243
Credit: Sudharsan Rajendiran

A364243(n) (offset 1) is `A108625(2n-1, n-1)`; explicitly (formula of the entry)
`a(n) = Sum_{k=0..n-1} C(2n-1,k)^2 C(3n-2-k,2n-1)` (data 1, 13, 271, 6637, ...).
The Apery numbers A005258 form the main diagonal of A108625 and satisfy the supercongruences
`A005258(n p^r) ≡ A005258(n p^(r-1)) (mod p^(3r))` for all primes `p ≥ 5` and positive integers `n` and
`r`. Peter Bala conjectures that the present sequence satisfies the same supercongruences. We state
this conjecture. (The entry also suggests, with a may, a generalization to `A108625(rn - 1, sn - 1)`,
which we do not state.)

Conventions: `a : ℕ → ℤ` via the explicit binomial sum (natural subtractions exact for `n ≥ 1`,
`k ≤ n - 1`); congruences are `Int.ModEq`.
-/

namespace OMA.S_oeis_a364243

/-- A364243(n) = Sum_{k=0..n-1} C(2n-1,k)^2 C(3n-2-k,2n-1). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (((2 * n - 1).choose k) ^ 2 * ((3 * n - 2 - k).choose (2 * n - 1)) : ℕ)

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a364243
