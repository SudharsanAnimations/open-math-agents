import Mathlib

/-!
# OEIS A258670: partitions of (2n)! into parts that are at most n

Source: https://oeis.org/A258670
Credit: Sudharsan Rajendiran

A258670(n) is the number of partitions of (2n)! into parts that are at most n (offset 0).
Vaclav Kotesovec (Jun 2015) conjectured that if f(n) grows at least like n^4 then the number of
partitions of f(n) into parts at most n is asymptotic to f(n)^(n-1)/(n! (n-1)!). We state the
instance of this conjecture for this sequence (f(n) = (2n)!), as given in the entry:
a(n) ~ (2n)!^(n-1)/(n! (n-1)!).

Conventions: a partition of m is a Mathlib `Nat.Partition m`; parts at most n means every element of
its multiset of parts is at most n. The asymptotic equivalence is `Asymptotics.IsEquivalent` over ℝ.
-/

namespace OMA.S_oeis_a258670

/-- The number of partitions of m into parts that are at most n. -/
def partsLe (m n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition m)).filter (fun p => ∀ i ∈ p.parts, i ≤ n)).card

/-- A258670(n): the number of partitions of (2n)! into parts that are at most n. -/
def a (n : ℕ) : ℕ := partsLe (2 * n).factorial n

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => ((2 * n).factorial : ℝ) ^ (n - 1) / ((n.factorial : ℝ) * (n - 1).factorial)) := by
  sorry

end OMA.S_oeis_a258670
