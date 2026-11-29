import Mathlib

/-!
# OEIS A099309: numbers whose iterated arithmetic derivatives are never zero

Source: https://oeis.org/A099309
Credit: Sudharsan Rajendiran

A099309 lists the numbers `n` whose `k`-th arithmetic derivative is nonzero for all `k`
(the complement of A099308). Numbers of the form `n = m p^p` (`p` prime; multiples of a term of
A051674) have `n' = (m + m') p^p`, again of the same form. The entry conjectures (Hasler) that all
other terms eventually lead to a term of this form (e.g. 26 -> 15 -> 8). We state this conjecture:
if no iterated derivative of `n` is zero, some iterated derivative is divisible by `p^p` for some
prime `p`.

Conventions: the arithmetic derivative (A003415) is
`ad n = Σ_{p ∣ n} v_p(n) * (n / p)`, i.e. `n * Σ_{p^e ∥ n} e/p`, with `ad 0 = ad 1 = 0`.
Iterates are `ad^[k] n` (`ad^[0] n = n`).
-/

namespace OMA.S_oeis_a099309

/-- The arithmetic derivative A003415. -/
def ad (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

theorem main : ∀ n : ℕ, (∀ k : ℕ, ad^[k] n ≠ 0) →
    ∃ k p : ℕ, p.Prime ∧ p ^ p ∣ ad^[k] n := by
  sorry

end OMA.S_oeis_a099309
