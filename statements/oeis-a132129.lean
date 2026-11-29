import Mathlib

/-!
# OEIS A132129: largest prime with distinct digits in base n

Source: https://oeis.org/A132129
Credit: Sudharsan Rajendiran

A132129(n) (offset 2) is the largest prime with distinct digits when written in base `n`.
R. J. Mathar and Eric M. Schmidt observed that for `n > 3`, `a(n)` has at most `n - 1` digits in
base `n`. Eric M. Schmidt conjectured (Oct 2014): for `n > 3`, `a(n)` has exactly `n - 1` digits in
base `n`.

Conventions: the base-`n` digits of `p` are `Nat.digits n p` (little-endian, no leading zeros), so
distinct digits means `(Nat.digits n p).Nodup` and the number of digits is its length. For `n ≥ 2`
the set of such primes is finite (each has at most `n` digits) and nonempty (it contains 2 for
`n ≥ 3`), so `a(n)` is its supremum `sSup`, which is then its maximum.
-/

namespace OMA.S_oeis_a132129

/-- A132129(n): the largest prime whose base-`n` digits are pairwise distinct. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {p : ℕ | p.Prime ∧ (Nat.digits n p).Nodup}

theorem main : ∀ n : ℕ, 3 < n → (Nat.digits n (a n)).length = n - 1 := by
  sorry

end OMA.S_oeis_a132129
