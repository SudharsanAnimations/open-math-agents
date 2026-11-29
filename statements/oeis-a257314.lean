import Mathlib

/-!
# OEIS A257314: EKG-type sequence on the numbers of the form prime + 16

Source: https://oeis.org/A257314
Credit: Sudharsan Rajendiran

A257314: `a(1) = 18`, `a(2) = 19`; for `n > 2`, `a(n)` is the smallest number of the form prime + 16
not already used which shares a factor with `a(n-1)` (an analog of the EKG sequence A064413).
Vladimir Shevelev conjectured (Apr 2015) that `{a(n) - 16}` is a permutation of the primes.

Conventions: offset 1. `terms k` is the list `[a(k+2), ..., a(1)]`, newest first; the next term is
`sInf {m | (m - 16).Prime ∧ m ∉ terms ∧ 1 < gcd m (last term)}` (natural subtraction; `m - 16`
prime forces `m > 16`). Sharing a factor is `1 < Nat.gcd`. The permutation claim is
`Set.BijOn (fun n => a n - 16)` from the indices `n >= 1` onto the primes. The definition
reproduces the listed data (checked numerically).
-/

namespace OMA.S_oeis_a257314

/-- The next term after the list `l` of terms so far (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | (m - 16).Prime ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0)}

/-- `terms k = [a(k+2), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [19, 18]
  | k + 1 => next (terms k) :: terms k

/-- A257314(n) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn (fun n => a n - 16) {n : ℕ | 1 ≤ n} {p : ℕ | p.Prime} := by
  sorry

end OMA.S_oeis_a257314
