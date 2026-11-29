import Mathlib

/-!
# OEIS A165978: largest prime factor of the previous term with a 1 appended

Source: https://oeis.org/A165978
Credit: Sudharsan Rajendiran

A165978 (offset 1): `a(1) = 2` and `a(n)` is the largest prime factor of the number formed from
`a(n-1)` with a digit 1 appended at the end, i.e. of `10 a(n-1) + 1`.
Data: 2, 7, 71, 79, 113, 29, 97, 971, 83, 277, 163, 233, 37, 53, 59, 197, 73, 43, 431, ...
J. Lowell (Oct 2009) conjectured that the same number never occurs twice in this sequence.
(The entry records that this was disproved: the cycle 43, 431, 479, 1597, 15971, 383, 1277
repeats starting at a(18).)

Formalization conventions: `gpf n = n.primeFactors.sup id` is the largest prime factor of `n`
(`0` if `n` has none); `seq k = a(k+1)`, and `a n = seq (n - 1)` for `n ≥ 1`. The conjecture says
that `a` is injective on the indices `n ≥ 1`.
-/

namespace OMA.S_oeis_a165978

/-- The largest prime factor of `n` (`0` for `n ≤ 1`). -/
def gpf (n : ℕ) : ℕ := n.primeFactors.sup id

/-- `seq k = A165978(k + 1)`. -/
def seq : ℕ → ℕ
  | 0 => 2
  | k + 1 => gpf (10 * seq k + 1)

/-- A165978(n) for `n ≥ 1`. -/
def a (n : ℕ) : ℕ := seq (n - 1)

theorem main : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j := by
  sorry

end OMA.S_oeis_a165978
