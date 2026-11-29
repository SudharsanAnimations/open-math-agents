import Mathlib

/-!
# OEIS A347878: Numbers k for which A003415(sigma(k)) is even

Source: https://oeis.org/A347878
Credit: Sudharsan Rajendiran

A347878 lists the numbers `k ≥ 1` for which `A003415(sigma(k))` is even, where A003415 is the
arithmetic derivative. The entry (Antti Karttunen) conjectures that A342923 is a subsequence,
where A342923 lists the numbers `k ≥ 1` such that `A003415(sigma(k)) = k + 3 * A003415(k)`.
We state: every term of A342923 is a term of A347878.

Conventions: the arithmetic derivative is `ad n = Sum_{p prime, p ∣ n} v_p(n) * (n / p)`
(so `ad 0 = ad 1 = 0`, `ad p = 1` for primes `p`, and `ad (m n) = m ad n + n ad m` for `m, n ≥ 1`),
matching A003415; `sigma` is `ArithmeticFunction.sigma 1`.
-/

namespace OMA.S_oeis_a347878

/-- A003415: the arithmetic derivative `n * Sum_{p^e ∥ n} e / p`. -/
def ad (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- Membership in A347878: `k ≥ 1` and `A003415(sigma(k))` is even. -/
def InA347878 (k : ℕ) : Prop := 1 ≤ k ∧ Even (ad (ArithmeticFunction.sigma 1 k))

/-- Membership in A342923: `k ≥ 1` and `A003415(sigma(k)) = k + 3 * A003415(k)`. -/
def InA342923 (k : ℕ) : Prop := 1 ≤ k ∧ ad (ArithmeticFunction.sigma 1 k) = k + 3 * ad k

theorem main : ∀ k : ℕ, InA342923 k → InA347878 k := by
  sorry

end OMA.S_oeis_a347878
