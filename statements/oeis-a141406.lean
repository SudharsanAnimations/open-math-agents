import Mathlib

/-!
# OEIS A141406: records of the sum of divisors below the square root

Source: https://oeis.org/A141406
Credit: Sudharsan Rajendiran

A141406 lists the numbers `n` where the sum of all divisors of `n` that are `< sqrt(n)` exceeds the
corresponding sum for every `m < n`. A141037 is the analogous sequence with divisors `<= sqrt(n)`.
J. Lowell conjectured (Aug 2020) that 3600 is the largest number that belongs to exactly one of
A141406 and A141037. We state: 3600 lies in the symmetric difference of the two sets, and every
element of the symmetric difference is at most 3600.

Conventions: `d < sqrt(n)` is `d * d < n` and `d <= sqrt(n)` is `d * d ≤ n`; records are strict and
taken over positive integers, so `1` belongs to both sequences.
-/

namespace OMA.S_oeis_a141406

/-- Sum of the divisors `d` of `n` with `d < sqrt n`. -/
def lowSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => d * d < n), d

/-- Sum of the divisors `d` of `n` with `d ≤ sqrt n`. -/
def lowSumLe (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => d * d ≤ n), d

/-- `n ≥ 1` is a strict record of `f` among the positive integers. -/
def IsRecord (f : ℕ → ℕ) (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → f m < f n

/-- The terms of A141406. -/
def S : Set ℕ := {n | IsRecord lowSum n}

/-- The terms of A141037. -/
def T : Set ℕ := {n | IsRecord lowSumLe n}

/-- Conjecture (Lowell): 3600 is the largest number in exactly one of A141406 and A141037. -/
theorem main : 3600 ∈ (S \ T) ∪ (T \ S) ∧ ∀ n ∈ (S \ T) ∪ (T \ S), n ≤ 3600 := by
  sorry

end OMA.S_oeis_a141406
