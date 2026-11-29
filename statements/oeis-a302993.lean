import Mathlib

/-!
# OEIS A302993: number of unitary abundant numbers < 10^n

Source: https://oeis.org/A302993
Credit: Sudharsan Rajendiran

A302993(n) is the number of unitary abundant numbers below 10^n (offset 1), where k is unitary
abundant if usigma(k) > 2k and usigma(k) is the sum of the unitary divisors d of k
(d ∣ k with gcd(d, k/d) = 1). The entry conjectures that lim_{n→∞} a(n)/10^n = 0.07... is the density
of unitary abundant numbers. We state: a(n)/10^n converges to a limit d with 0.07 ≤ d < 0.08
(reading 0.07... as a decimal expansion beginning 0.07).

Conventions: positive integers k with 1 ≤ k < 10^n are counted; a(n) is defined for all n.
-/

namespace OMA.S_oeis_a302993

/-- The sum of the unitary divisors of `k`. -/
def usigma (k : ℕ) : ℕ := ∑ d ∈ k.divisors.filter (fun d => Nat.Coprime d (k / d)), d

/-- A302993(n): the number of unitary abundant numbers `k` with `1 ≤ k < 10^n`. -/
def a (n : ℕ) : ℕ := ((Finset.Ico 1 (10 ^ n)).filter (fun k => 2 * k < usigma k)).card

theorem main :
    ∃ d : ℝ, 7 / 100 ≤ d ∧ d < 8 / 100 ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / 10 ^ n) Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a302993
