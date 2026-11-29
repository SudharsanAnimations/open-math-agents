import Mathlib

/-!
# OEIS A401314: Steps to reach 1 under a Collatz-like map on integers and halves of odd integers

Source: https://oeis.org/A401314
Credit: Sudharsan Rajendiran

A401314(n) (offset 0) is the number of steps for `n` to reach 1 under the map
`x -> 3x+1` if `x` is an even integer, `x -> (x-1)/4` if `x` is an odd integer, and
`x -> 6x+2` if `x` is half an odd integer. The set of nonnegative integers and halves of odd
integers is closed under the map. Miquel Cerda (Oct 2026) conjectures that every `n >= 0`
reaches 1 (verified for `n <= 2*10^6`). We state this conjecture.

Conventions: we encode a point `x` (a nonnegative integer or half an odd integer) by `y = 2x`,
a natural number. Then `x` is an even integer iff `y % 4 = 0`, an odd integer iff `y % 4 = 2`,
and half an odd integer iff `y` is odd; the map becomes `y -> 3y+2`, `y -> (y-2)/4` and
`y -> 6y+4` respectively (exactly the PARI/Python programs of the entry). The point `x = n`
is `y = 2n` and the target `x = 1` is `y = 2`.
-/

namespace OMA.S_oeis_a401314

/-- The map of A401314 on doubled values `y = 2x`. -/
def step (y : ℕ) : ℕ :=
  if y % 2 = 1 then 6 * y + 4
  else if y % 4 = 0 then 3 * y + 2
  else (y - 2) / 4

theorem main : ∀ n : ℕ, ∃ k : ℕ, step^[k] (2 * n) = 2 := by
  sorry

end OMA.S_oeis_a401314
