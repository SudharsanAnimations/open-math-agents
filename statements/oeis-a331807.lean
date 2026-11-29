import Mathlib

/-!
# OEIS A331807: least unused prime above n that is a palindrome in base n

Source: https://oeis.org/A331807
Credit: Sudharsan Rajendiran

A331807(n), for `n ≥ 2`, is the smallest prime `p > n`, not yet in the sequence, such that `p` is a
palindrome when written in base `n`. Colin M Ready conjectured (Feb 2020, after checking bases up to
7000) that no term needs more than three digits in its base. We state: for every `n ≥ 2`, `a n > n`
(so the defining set is nonempty and `a n` is a genuine term) and `a n` has at most three base-`n`
digits.

Conventions: the base-`n` digits are `Nat.digits n p` (little-endian, no leading zeros), and `p` is a
palindrome iff this list equals its reverse. `terms k` is the list of the terms `a 2, ..., a (k + 1)`
(newest first); `next n L` is the least valid prime for base `n` avoiding the earlier terms `L`
(`sInf` of the empty set would be `0`, which the conjecture rules out).
-/

namespace OMA.S_oeis_a331807

/-- `p` is a palindrome in base `n`. -/
abbrev IsPal (n p : ℕ) : Prop := Nat.digits n p = (Nat.digits n p).reverse

/-- The least prime `p > n`, not in `L`, that is a palindrome in base `n`. -/
noncomputable def next (n : ℕ) (L : List ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ n < p ∧ p ∉ L ∧ IsPal n p}

/-- `terms k` lists `a 2, ..., a (k + 1)`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => next (k + 2) (terms k) :: terms k

/-- A331807(n) for `n ≥ 2` (offset 2); the values at `n = 0, 1` are placeholders. -/
noncomputable def a (n : ℕ) : ℕ := next n (terms (n - 2))

theorem main : ∀ n : ℕ, 2 ≤ n → n < a n ∧ (Nat.digits n (a n)).length ≤ 3 := by
  sorry

end OMA.S_oeis_a331807
