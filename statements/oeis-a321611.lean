import Mathlib

/-!
# OEIS A321611: permutations tau of {1..n} with k^4 + tau(k)^4 always prime

Source: https://oeis.org/A321611
Credit: Sudharsan Rajendiran

A321611(n) is the number of permutations tau of {1,...,n} such that `k^4 + tau(k)^4` is prime for
every `k = 1,...,n`. Zhi-Wei Sun (Nov 2018) conjectured that each term is a positive square. The
positivity part fails (a(12) = 0, as noted in the entry), so we state the square part, which the
entry reports as confirmed by Ilya Bogdanov (MathOverflow question 315351): every term is a perfect
square.

Conventions: `{1,...,n}` is modelled by `Fin n` via `k ↦ k.val + 1`; a permutation is an
`Equiv.Perm (Fin n)`. For `n = 0` the count is 1 (the empty permutation), also a square.
-/

namespace OMA.S_oeis_a321611

/-- A321611(n): number of permutations `tau` of `{1,...,n}` with `k^4 + tau(k)^4` prime for all `k`. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    ∀ k : Fin n, ((k.val + 1) ^ 4 + ((σ k).val + 1) ^ 4).Prime).card

/-- Every term of A321611 is a perfect square. -/
theorem main : ∀ n : ℕ, IsSquare (a n) := by
  sorry

end OMA.S_oeis_a321611
