import Mathlib

/-!
# OEIS A258672: partitions of n*2^n into parts that are at most n

Source: https://oeis.org/A258672
Credit: Sudharsan Rajendiran

A258672(n) is the number of partitions of n*2^n into parts that are at most n (offset 0; the entry
sets a(0) = 0). Vaclav Kotesovec (Jun 2015) conjectured that if f(n) grows at least like n^4 then the
number of partitions of f(n) into parts at most n is asymptotic to f(n)^(n-1)/(n! (n-1)!). We state
the instance of this conjecture for this sequence (f(n) = n*2^n), in the form given in the entry:
a(n) ~ n^n * 2^(n(n-1)) / (n!)^2.

Conventions: a partition of m is a Mathlib `Nat.Partition m`; parts at most n means every element of
its multiset of parts is at most n. We set a(0) = 0 explicitly to match the OEIS data (the empty
partition of 0 would give 1); this does not affect the asymptotic claim. The asymptotic equivalence is
`Asymptotics.IsEquivalent` over ℝ.
-/

namespace OMA.S_oeis_a258672

/-- The number of partitions of m into parts that are at most n. -/
def partsLe (m n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition m)).filter (fun p => ∀ i ∈ p.parts, i ≤ n)).card

/-- A258672(n): the number of partitions of n*2^n into parts that are at most n (a(0) = 0). -/
def a (n : ℕ) : ℕ := if n = 0 then 0 else partsLe (n * 2 ^ n) n

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => ((n : ℝ) ^ n * (2 : ℝ) ^ (n * (n - 1))) / (n.factorial : ℝ) ^ 2) := by
  sorry

end OMA.S_oeis_a258672
