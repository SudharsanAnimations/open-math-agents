import Mathlib

/-!
# OEIS A289273: complement of A242410

Source: https://oeis.org/A289273
Credit: Sudharsan Rajendiran

A242410: a(1) = 1 and for n > 1, a(n) is the smallest number greater than a(n-1) such that a(n) is
not divisible by a(d) for any divisor d of n other than 1 and n. A289273 is its complement in the
positive integers. The OEIS entry conjectures that there will never be a point where A289273 has
more terms than A242410, i.e. for every N, the number of terms of A289273 that are at most N does
not exceed the number of terms of A242410 that are at most N.

Conventions: A242410 is characterized by the predicate `IsA242410 a` on `a : ℕ → ℕ` (values at
n ≥ 1; the value at 0 is irrelevant); it determines a on n ≥ 1 uniquely. The statement is made for
every such a, with the range `S = {m | ∃ n ≥ 1, a n = m}` and the complement taken in `1..N`.
-/

namespace OMA.S_oeis_a289273

/-- The defining recursion of A242410 (offset 1). -/
def IsA242410 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
    IsLeast {m : ℕ | a (n - 1) < m ∧ ∀ d ∈ n.divisors, 1 < d → d < n → ¬ a d ∣ m} (a n)

/-- The set of terms of A242410. -/
def S (a : ℕ → ℕ) : Set ℕ := {m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ a n = m}

theorem main :
    ∀ a : ℕ → ℕ, IsA242410 a → ∀ N : ℕ,
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ m ∉ S a}.ncard ≤ {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ m ∈ S a}.ncard := by
  sorry

end OMA.S_oeis_a289273
