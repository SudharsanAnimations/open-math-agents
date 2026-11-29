import Mathlib

/-!
# OEIS A352098: an EKG-like sequence on numbers that are not prime powers

Source: https://oeis.org/A352098
Credit: Sudharsan Rajendiran

A352098: `a(1) = 6`, `a(2) = 15`; let `i = a(n-2)` and `j = a(n-1)`; `a(n)` is the least `k` not
already in the sequence such that `gcd(j, k) = 1` and `gcd(i, k) = m > 1` and both `omega(i)` and
`omega(k)` exceed `omega(m)`, where `omega = A001221` is the number of distinct prime factors.
The OEIS entry conjectures that the sequence is a permutation of A024619, the numbers that are not
prime powers `p^k` (`k ≥ 0`), i.e. the numbers `> 1` that are not prime powers. We state this as
`Set.BijOn a {n | 1 ≤ n} {m | 1 < m ∧ ¬ IsPrimePow m}`.

Conventions: `terms k = [a(k+2), ..., a(2), a(1)]` (newest first), `terms 0 = [15, 6]`; `next l` is
the least `k ≥ 1` not in `l` satisfying the conditions with `j = l[0]` and `i = l[1]` (taken as
`sInf`). `a n = (terms n).reverse.getD (n - 1) 0` for `n ≥ 1` (offset 1). `IsPrimePow` (Mathlib)
means `p^k` with `p` prime and `k ≥ 1`.
-/

namespace OMA.S_oeis_a352098

/-- `omega n`: the number of distinct prime factors of `n` (A001221). -/
def omega (n : ℕ) : ℕ := n.primeFactors.card

/-- The next term after the terms `l` (newest first): `j = l[0]`, `i = l[1]`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.gcd (l.getD 0 0) k = 1 ∧ 1 < Nat.gcd (l.getD 1 0) k ∧
    omega (Nat.gcd (l.getD 1 0) k) < omega (l.getD 1 0) ∧ omega (Nat.gcd (l.getD 1 0) k) < omega k}

/-- `terms k = [a(k+2), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [15, 6]
  | k + 1 => next (terms k) :: terms k

/-- A352098(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 < m ∧ ¬ IsPrimePow m} := by
  sorry

end OMA.S_oeis_a352098
