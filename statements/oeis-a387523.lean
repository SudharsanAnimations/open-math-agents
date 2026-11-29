import Mathlib

/-!
# OEIS A387523: primes in the order in which they first divide a term of A386482

Source: https://oeis.org/A387523
Credit: Sudharsan Rajendiran

A386482 is defined by `a(1) = 1`, `a(2) = 2`; thereafter `a(n)` is the greatest number `k < a(n-1)`
not already used with `gcd(k, a(n-1)) > 1`, or, if no such `k` exists, the smallest number
`k > a(n-1)` not already used with `gcd(k, a(n-1)) > 1`. A387523 lists the primes in the order in
which they first divide a term of A386482. The entry conjectures: if `c` is the first term of
A386482 that is divisible by a prime `p > 2`, then `c = 2p`.

Conventions: numbers are positive integers; A386482 is indexed from 1.
-/

namespace OMA.S_oeis_a387523

/-- The next term of A386482 after the list `l` of terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  let h := l.headD 0
  let g := Nat.findGreatest (fun k => 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k h) (h - 1)
  if g ≠ 0 then g else sInf {k : ℕ | h < k ∧ k ∉ l ∧ 1 < Nat.gcd k h}

/-- `terms k = [A386482(k+2), ..., A386482(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A386482(n) for `n ≥ 1`. -/
noncomputable def A386482 (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- Conjecture: for every prime `p > 2`, the first term of A386482 divisible by `p` is `2p`. -/
theorem main :
    ∀ p : ℕ, p.Prime → 2 < p → ∀ n : ℕ, 1 ≤ n → p ∣ A386482 n →
      (∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ A386482 m) → A386482 n = 2 * p := by
  sorry

end OMA.S_oeis_a387523
