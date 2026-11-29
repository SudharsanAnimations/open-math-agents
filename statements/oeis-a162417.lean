import Mathlib

/-!
# OEIS A162417: 2n minus the prime gap after the largest prime below n^2

Source: https://oeis.org/A162417
Credit: Sudharsan Rajendiran

For `n ≥ 2`, let `p(n)` be the largest prime with `p < n^2` and `g(n)` the gap between `p(n)` and the
next prime. A162417(n) is `2n - g(n)`. Daniel Tisdale stated the unproved conjecture
`2n - g(n) > 0` for all `n ≥ 2` (it would imply Legendre's conjecture). We state exactly this.

Conventions: `p n = Nat.findGreatest Nat.Prime (n^2 - 1)` (the largest prime `≤ n^2 - 1`, which exists
for `n ≥ 2` since `2 < 4`); the next prime is `sInf {q | q.Prime ∧ p n < q}`; `a n` is computed in `ℤ`.
-/

namespace OMA.S_oeis_a162417

/-- The largest prime below `n^2`. -/
def p (n : ℕ) : ℕ := Nat.findGreatest Nat.Prime (n ^ 2 - 1)

/-- The gap between `p n` and the next prime. -/
noncomputable def g (n : ℕ) : ℕ := sInf {q : ℕ | q.Prime ∧ p n < q} - p n

/-- A162417(n) = `2n - g(n)` for `n ≥ 2`. -/
noncomputable def a (n : ℕ) : ℤ := 2 * (n : ℤ) - (g n : ℤ)

theorem main : ∀ n : ℕ, 2 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a162417
