import Mathlib

/-!
# OEIS A059363: increasing sequence with additive Omega on pairwise sums

Source: https://oeis.org/A059363
Credit: Sudharsan Rajendiran

A059363 is the lexicographically earliest increasing sequence of positive integers such that
`Omega(a(i) + a(j)) = Omega(a(i)) + Omega(a(j))` for all `1 ≤ i < j`, where `Omega` (A001222) counts
prime factors with multiplicity. The values `Omega(a(n))` are 0, 1, 2, 2, 2, ..., and Naohiro Nomoto
(January 2001) conjectures that they are 2 for all `n > 2`.

Conventions: `Omega m` is `m.primeFactorsList.length`. The sequence is built greedily:
`terms k = [a(1), ..., a(k)]` and `a(k+1)` is the least positive integer greater than `a(k)`
compatible with all earlier terms (`sInf`; this reproduces the listed terms
1, 2, 25, 745, 2306, 7081, 31945, 435866, 716881, 733442). If the set were empty the junk value 0
would have `Omega = 0`, so the conjecture also asserts that the sequence continues forever.
-/

namespace OMA.S_oeis_a059363

/-- Omega (A001222): the number of prime factors counted with multiplicity. -/
def Omega (m : ℕ) : ℕ := m.primeFactorsList.length

/-- The next term after the prefix `l = [a(1), ..., a(k)]`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {v | 0 < v ∧ l.getLastD 0 < v ∧ ∀ x ∈ l, Omega (x + v) = Omega x + Omega v}

/-- `terms k = [a(1), ..., a(k)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [next (terms k)]

/-- A059363(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : ∀ n : ℕ, 2 < n → Omega (a n) = 2 := by
  sorry

end OMA.S_oeis_a059363
