import Mathlib

/-!
# OEIS A176934: primes of the form 7^m + 10^m

Source: https://oeis.org/A176934
Credit: Sudharsan Rajendiran

A176934 lists the primes of the form `7^m + 10^m`; the known terms are `2, 17, 149, 12401`
(`m = 0, 1, 2, 4`). Jeppe Stig Nielsen (Feb 2022) notes that the exponent must be zero or a power of
two and that it can be conjectured that no more terms exist. We state that the set of primes of this
form is exactly `{2, 17, 149, 12401}`.

Conventions: `m` ranges over all natural numbers, including `m = 0` (giving `2`), as in the data.
-/

namespace OMA.S_oeis_a176934

/-- The primes of the form `7^m + 10^m` are exactly `2, 17, 149, 12401`. -/
theorem main :
    {p : ℕ | p.Prime ∧ ∃ m : ℕ, p = 7 ^ m + 10 ^ m} = {2, 17, 149, 12401} := by
  sorry

end OMA.S_oeis_a176934
