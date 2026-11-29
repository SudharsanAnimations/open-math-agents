import Mathlib

/-!
# OEIS A337455: numbers of the form m + bigomega(m)

Source: https://oeis.org/A337455
Credit: Sudharsan Rajendiran

A337455 lists, in increasing order, the numbers of the form `m + Ω(m)` with `m` a positive integer,
where `Ω(m)` (bigomega) is the number of prime factors of `m` counted with multiplicity. The entry
reports (Charles R Greathouse IV, Dec 07 2022) that Kucheriaviy conjectures `a(n) ≍ n`, that is,
that these numbers have positive lower density. We state both forms of the conjecture as a
conjunction.

Conventions: `Ω(m)` is `m.primeFactorsList.length`; the set of terms is `S`; with offset 1,
`a n = Nat.nth (· ∈ S) (n - 1)` (the value at `n = 0` is irrelevant for the asymptotics);
`a(n) ≍ n` is `Asymptotics.IsTheta` at `atTop`; positive lower density is
`∃ c > 0, eventually c * N ≤ #{k ∈ S | k ≤ N}`.
-/

namespace OMA.S_oeis_a337455

/-- The set of numbers of the form `m + Ω(m)` with `m ≥ 1`. -/
def S : Set ℕ := {k | ∃ m : ℕ, 0 < m ∧ m + m.primeFactorsList.length = k}

/-- A337455(n) (offset 1): the `n`-th smallest element of `S`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (· ∈ S) (n - 1)

theorem main :
    Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
        c * (N : ℝ) ≤ (({k | k ∈ S ∧ k ≤ N} : Set ℕ).ncard : ℝ) := by
  sorry

end OMA.S_oeis_a337455
