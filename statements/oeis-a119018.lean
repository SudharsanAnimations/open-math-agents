import Mathlib

/-!
# OEIS A119018: smallest unused number sharing a factor with both n and a(n-1)

Source: https://oeis.org/A119018
Credit: Sudharsan Rajendiran

A119018: a(1) = 1; a(n) is the smallest number not yet used that is not relatively prime to `n`
nor relatively prime to a(n-1). The entry conjectures that this sequence includes every integer
greater than 1.

Conventions: numbers are positive integers. For `n = 2` the condition with a(1) = 1 can never hold;
the Maple and Mathematica programs in the entry use 0 in place of a(1) there, so only the condition
with `n` applies, giving a(2) = 2 as in the data. We encode this by using 0 as the previous term at
`n = 2`. `terms k` is the list a(1), ..., a(k+1), newest first; `a n` (offset 1) is the head of
`terms (n - 1)`; `a 0` is junk and is not used. The conjecture is
`∀ m ≥ 2, ∃ n ≥ 1, a n = m`.
-/

namespace OMA.S_oeis_a119018

/-- The term at index `n` given the list `l` of earlier terms (newest first): the least positive
`m` not in `l` with `gcd m n ≠ 1` and `gcd m p ≠ 1`, where `p` is the previous term (0 at `n = 2`). -/
noncomputable def next (n : ℕ) (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.gcd m n ≠ 1 ∧
    Nat.gcd m (if n = 2 then 0 else l.headD 0) ≠ 1}

/-- `terms k`: the terms a(1), ..., a(k+1) of A119018, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (k + 2) (terms k) :: terms k

/-- A119018(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- Conjecture: every integer greater than 1 occurs in A119018. -/
theorem main : ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a119018
