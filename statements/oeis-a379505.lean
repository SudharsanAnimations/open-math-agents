import Mathlib

/-!
# OEIS A379505: equal-sum partitions of the divisors of n with an extra 1

Source: https://oeis.org/A379505
Credit: Sudharsan Rajendiran

A379505(n) is the number of ways of partitioning the divisors of `n` into two disjoint sets with
equal sum, when an extra 1-divisor is added to the divisor set and the two 1-divisors are considered
indistinguishable (offset 1). Antti Karttunen (Jan 2025) states two conjectures:
* Conjecture 1: `a(x) > 0` for every term `x` of A156942, the odd abundant numbers whose abundance
  `sigma(x) - 2x` is odd.
* Conjecture 2: `a(n) = 1` if and only if `n = 2^k` for some `k ≥ 0`.
We state both, as a conjunction.

Conventions: the divisor multiset with an extra 1 is `M n = 1 ::ₘ n.divisors.val`. Since the two 1s
are indistinguishable, the parts of a partition are sub-multisets of `M n`; a partition into two parts
of equal sum is the unordered pair `{S, M n - S}` (a `Sym2`) for a sub-multiset `S` with
`2 * S.sum = (M n).sum`, and `a n` counts these unordered pairs. A156942 is described by its
defining property (odd `x` with `2x < sigma(x)` and `sigma(x) - 2x` odd).
-/

namespace OMA.S_oeis_a379505

/-- The divisors of `n` with an extra 1 added, as a multiset. -/
def M (n : ℕ) : Multiset ℕ := 1 ::ₘ n.divisors.val

/-- A379505(n): the number of unordered partitions of `M n` into two sub-multisets with equal sum. -/
def a (n : ℕ) : ℕ :=
  (((M n).powerset.toFinset.filter (fun S : Multiset ℕ => 2 * S.sum = (M n).sum)).image
    (fun S : Multiset ℕ => s(S, M n - S))).card

/-- Conjectures 1 and 2 of A379505. -/
theorem main :
    (∀ x : ℕ, Odd x → 2 * x < ArithmeticFunction.sigma 1 x → Odd (ArithmeticFunction.sigma 1 x - 2 * x) → 0 < a x) ∧
      ∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ ∃ k : ℕ, n = 2 ^ k) := by
  sorry

end OMA.S_oeis_a379505
