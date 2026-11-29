import Mathlib

/-!
# OEIS A329647: XOR of the prime exponents of A108951(n)

Source: https://oeis.org/A329647
Credit: Sudharsan Rajendiran

A329647(n), for `n ≥ 1`, is the bitwise XOR of the exponents in the prime factorization of
A108951(n), where A108951 is the completely multiplicative function with
A108951(p) = p# (the primorial of the prime `p`). The entry lists the positions of records
1, 2, 4, 6, 16, 24, 36, ... and conjectures that these are also the positions of the first
occurrence of each `n`. Since every value occurs (A329647(2^m) = m) and a record position is
always a first occurrence, the conjecture says that every first occurrence is a record: whenever
`a(k)` differs from all earlier terms, it is larger than all of them.

Conventions: A108951(n) is `∏_{p^e ∥ n} (primorial p)^e`, written with `Nat.factorization`;
the XOR of the exponents of `B` is the right fold of `^^^` over `B.factorization q` for
`q < B + 1` (non-primes and primes not dividing `B` contribute `0`).
-/

namespace OMA.S_oeis_a329647

/-- A108951(n): the completely multiplicative function with `p ↦ primorial p` on primes. -/
def primorialInflate (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => primorial p ^ e

/-- The bitwise XOR of the exponents in the prime factorization of `B`. -/
def xorExponents (B : ℕ) : ℕ :=
  ((List.range (B + 1)).map fun q => B.factorization q).foldr (· ^^^ ·) 0

/-- A329647(n). -/
def a (n : ℕ) : ℕ := xorExponents (primorialInflate n)

theorem main :
    ∀ k : ℕ, 1 ≤ k → (∀ j, 1 ≤ j → j < k → a j ≠ a k) →
      ∀ j, 1 ≤ j → j < k → a j < a k := by
  sorry

end OMA.S_oeis_a329647
