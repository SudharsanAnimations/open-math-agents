import Mathlib

/-!
# OEIS A373210: least k such that the smallest prime >= 2^k is 2^k + 2n + 1

Source: https://oeis.org/A373210
Credit: Sudharsan Rajendiran

A373210(n) is the least `k` such that the smallest prime `≥ 2^k` is `2^k + 2n + 1`, or -1 if no
such `k` exists (offset 0; data 0, 3, 5, 10, 9, 29, 64, 22, 13, 162, ...). The entry conjectures
that `a(n) ≠ -1` whenever `2n + 1` is not a Sierpiński number.

Conventions: a Sierpiński number is an odd `s` such that `s * 2^m + 1` is composite for every
`m ≥ 1` (A076336). `a(n) ≠ -1` means: there is `k` with `2^k + 2n + 1` prime and no prime among
`2^k + j` for `0 ≤ j < 2n + 1`, i.e. the smallest prime `≥ 2^k` is `2^k + 2n + 1`.
-/

namespace OMA.S_oeis_a373210

/-- `s` is a Sierpiński number: odd, and `s * 2^m + 1` is not prime for every `m ≥ 1`. -/
def IsSierpinski (s : ℕ) : Prop := Odd s ∧ ∀ m : ℕ, 1 ≤ m → ¬ (s * 2 ^ m + 1).Prime

theorem main : ∀ n : ℕ, ¬ IsSierpinski (2 * n + 1) →
    ∃ k : ℕ, (2 ^ k + 2 * n + 1).Prime ∧ ∀ j : ℕ, j < 2 * n + 1 → ¬ (2 ^ k + j).Prime := by
  sorry

end OMA.S_oeis_a373210
