import Mathlib

/-!
# OEIS A266948: Least prime p such that p - 2 and 6n - p are also prime

Source: https://oeis.org/A266948
Credit: Sudharsan Rajendiran

A266948(n) (offset 0) is the least prime `p` such that `p - 2` and `6n - p` are also prime, or 0 if
no such prime exists; so a(n) > 0 means that `6n` is a sum of the upper member of a twin prime pair
and another prime. The entry (M. F. Hasler, Jan 06 2016) notes that a conjecture of Zwillinger
(1978) implies a(n) > 0 for all n > 1 (a(0) = a(1) = 0). We state this claim: for every `n >= 2`
there is a prime `p` with `p - 2` and `6n - p` prime.

Conventions: natural-number subtraction is harmless, since `p - 2` prime forces `p >= 4` and
`6n - p` prime forces `p < 6n`. This definition reproduces the b-file terms a(0..120) (checked
numerically), and the claim holds for all `2 <= n < 20000`.
-/

namespace OMA.S_oeis_a266948

/-- `p` is a witness for A266948(n): `p`, `p - 2` and `6n - p` are all prime. -/
def IsWitness (n p : ℕ) : Prop :=
  p.Prime ∧ (p - 2).Prime ∧ (6 * n - p).Prime

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, IsWitness n p := by
  sorry

end OMA.S_oeis_a266948
