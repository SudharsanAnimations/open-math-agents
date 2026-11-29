import Mathlib

/-!
# OEIS A374067: permanent of the symmetric Toeplitz matrix with prime(abs(i-j)), 1 on the diagonal

Source: https://oeis.org/A374067
Credit: Sudharsan Rajendiran

A374067(n) is the permanent of the `n × n` symmetric Toeplitz matrix whose entry `(i, j)` is the
`|i - j|`-th prime for `i ≠ j` and `1` for `i = j` (offset 0, with `a(0) = 1`, the permanent of the
empty matrix). Stefano Spezia conjectured (Jul 08 2024) that `a(n)` is the minimal permanent of an
`n × n` symmetric Toeplitz matrix having `1` on the main diagonal and all the first `n-1` primes off
the diagonal.

Conventions: the `k`-th prime (`k ≥ 1`) is `Nat.nth Nat.Prime (k - 1)`. A symmetric Toeplitz matrix
with `1` on the diagonal is determined by the values `t 1, ..., t (n-1)` on its off-diagonals:
entry `(i, j)` is `t |i - j|` for `i ≠ j`. Using all the first `n-1` primes off the diagonal means
`t` maps `{1, ..., n-1}` bijectively onto `{prime(1), ..., prime(n-1)}` (each off-diagonal carries a
distinct one of them). Since `t k = prime(k)` gives `a(n)` itself, the conjecture is stated as
`a n ≤` the permanent for every such `t`.
-/

namespace OMA.S_oeis_a374067

/-- The `k`-th prime, `k ≥ 1` (`prime 1 = 2`). -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The `n × n` symmetric Toeplitz matrix with `1` on the diagonal and `t |i - j|` off it. -/
def toep (n : ℕ) (t : ℕ → ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => if i = j then 1 else t (Nat.dist i.val j.val)

/-- A374067(n): the permanent with the `|i - j|`-th prime off the diagonal and `1` on it. -/
noncomputable def a (n : ℕ) : ℕ := (toep n prime).permanent

theorem main : ∀ n : ℕ, ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (prime '' Set.Icc 1 (n - 1)) →
      a n ≤ (toep n t).permanent := by
  sorry

end OMA.S_oeis_a374067
