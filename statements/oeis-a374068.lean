import Mathlib

/-!
# OEIS A374068: permanent of the symmetric Toeplitz matrix of the primes with zero diagonal

Source: https://oeis.org/A374068
Credit: Sudharsan Rajendiran

A374068(n) (offset 0) is the permanent of the symmetric Toeplitz matrix of order `n` whose element
`(i, j)` equals the `|i - j|`-th prime, or `0` if `i = j`. Stefano Spezia conjectured (Jul 06 2024)
that `a(n)` is the minimal permanent of an `n X n` symmetric Toeplitz matrix having `0` on the main
diagonal and all the first `n - 1` primes off-diagonal.

Conventions: a symmetric Toeplitz matrix of order `n` with zero diagonal is `toep c n`, with entry
`c |i - j|` off the diagonal, for a function `c : ℕ → ℕ` (only `c 1, ..., c (n-1)` matter). Having
all the first `n - 1` primes off-diagonal means that `c` maps `{1, ..., n-1}` onto the set of the
first `n - 1` primes (hence bijectively). The `k`-th prime is `Nat.nth Nat.Prime (k - 1)`. Since the
matrix defining `a n` is itself of this form, minimality amounts to `a n` being at most the
permanent of every such matrix, which is what we state. Checked numerically for `n ≤ 8`.
-/

namespace OMA.S_oeis_a374068

/-- The symmetric Toeplitz matrix of order `n` with zero diagonal and entry `c |i - j|` off the
diagonal. -/
def toep (c : ℕ → ℕ) (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => if i = j then 0 else c ((i : ℕ) - j + ((j : ℕ) - i))

/-- The `k`-th prime (for `k ≥ 1`). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- A374068(n): the permanent of `toep pr n`. -/
noncomputable def a (n : ℕ) : ℕ := (toep pr n).permanent

/-- Conjecture (Spezia): `a n` is the least permanent among all symmetric Toeplitz matrices of
order `n` with zero diagonal whose off-diagonal values are exactly the first `n - 1` primes. -/
theorem main : ∀ n : ℕ, ∀ c : ℕ → ℕ,
    (Finset.Icc 1 (n - 1)).image c = (Finset.Icc 1 (n - 1)).image pr →
      a n ≤ (toep c n).permanent := by
  sorry

end OMA.S_oeis_a374068
