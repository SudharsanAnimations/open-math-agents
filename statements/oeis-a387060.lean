import Mathlib

/-!
# OEIS A387060: numbers k such that 16 * 3^k + 1 is prime

Source: https://oeis.org/A387060
Credit: Sudharsan Rajendiran

A387060 lists the `k` such that `16 * 3^k + 1` is prime, and A385115 lists the `k` such that
`16 * 3^k - 1` is prime. The entry conjectures that the only common term of the two sequences is
`k = 3` (where `2^4 * 3^3 = 432 = A027856(8)`, giving the twin primes 431, 433). We state this as
the set equality `{k | 16 * 3^k + 1 and 16 * 3^k - 1 both prime} = {3}`.
-/

namespace OMA.S_oeis_a387060

/-- Conjecture: `k = 3` is the only `k` with both `16 * 3^k + 1` and `16 * 3^k - 1` prime. -/
theorem main : {k : ℕ | (16 * 3 ^ k + 1).Prime ∧ (16 * 3 ^ k - 1).Prime} = {3} := by
  sorry

end OMA.S_oeis_a387060
