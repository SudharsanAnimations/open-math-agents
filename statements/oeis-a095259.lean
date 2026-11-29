import Mathlib

/-!
# OEIS A095259: smallest m such that A095258(m) = n

Source: https://oeis.org/A095259
Credit: Sudharsan Rajendiran

A095259(n) is the smallest `m` such that `A095258(m) = n`, where A095258 (offset 1) is defined by
`a(1) = 1` and `a(n+1)` is the smallest divisor of `2 + (sum of the first n terms)` not occurring
earlier. A095259 is the inverse of A095258 if the conjecture that A095258 is a permutation of the
positive integers is true; we state this conjecture.

Conventions: `terms k` is the list `[b (k+1), ..., b 1]` (newest first) of terms of A095258,
`terms 0 = [1]`; the next term after `l` is the least `d` with `d ∣ 2 + l.sum` and `d ∉ l`
(the `sInf` of the empty set would be `0`, which is not a positive integer, so the bijectivity
statement also asserts that such a divisor always exists). `b n = (terms (n - 1)).headD 0` for
`n ≥ 1`.
-/

namespace OMA.S_oeis_a095259

/-- The next term of A095258 after the earlier terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ := sInf {d | d ∣ 2 + l.sum ∧ d ∉ l}

/-- `terms k = [b (k+1), ..., b 1]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A095258(n) for `n ≥ 1`. -/
noncomputable def b (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main : Set.BijOn b {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a095259
