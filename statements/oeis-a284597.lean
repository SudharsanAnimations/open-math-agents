import Mathlib

/-!
# OEIS A284597: runs of exactly n consecutive numbers with nondecreasing number of divisors

Source: https://oeis.org/A284597
Credit: Sudharsan Rajendiran

A284597(n) is the least number that begins a run of exactly `n` consecutive numbers with a
nondecreasing number of divisors, or `-1` if no such number exists. N. J. A. Sloane remarked
(May 04 2017) that it seems very likely that one can always find `a(n)`, so that `a(n) = -1` is
never needed, but that this is at present only a conjecture (Robert Israel noted in 2020 that it
follows from Dickson's conjecture). We state the conjecture: for every `n ≥ 1` some number begins
a run of exactly `n` such numbers.

Conventions: the sequence `tau(1), tau(2), ...` (`tau` = number of divisors) is partitioned into
maximal nondecreasing runs, as in the entry. So `m ≥ 1` begins a run of exactly `n ≥ 1` numbers iff
`m = 1` or `tau(m) < tau(m - 1)` (a run starts at `m`), `tau(m + i) ≤ tau(m + i + 1)` for all
`i < n - 1` (the run is nondecreasing), and `tau(m + n) < tau(m + n - 1)` (the run ends at
`m + n - 1`).
-/

namespace OMA.S_oeis_a284597

/-- The number of divisors of `m`. -/
def tau (m : ℕ) : ℕ := m.divisors.card

/-- `m` begins a maximal nondecreasing run of exactly `n` consecutive values of `tau`. -/
def BeginsRun (m n : ℕ) : Prop :=
  1 ≤ m ∧ (m = 1 ∨ tau m < tau (m - 1)) ∧
    (∀ i, i + 1 < n → tau (m + i) ≤ tau (m + i + 1)) ∧ tau (m + n) < tau (m + n - 1)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, BeginsRun m n := by
  sorry

end OMA.S_oeis_a284597
