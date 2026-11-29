import Mathlib

/-!
# OEIS A143512: products of the known Fermat primes

Source: https://oeis.org/A143512
Credit: Sudharsan Rajendiran

A143512 lists the numbers of the form `3^a * 5^b * 17^c * 257^d * 65537^e` (products of the five
known Fermat primes `F_0, ..., F_4`). Vladimir Shevelev and T. D. Noe observed (Dec 01 2010) that the
sum of the reciprocals of the terms is exactly
`Product_{k=0..4} F_k/(F_k - 1) = 4294967295/2147483648`.
We state that the reciprocals of the terms are summable with exactly this sum.

Conventions: the terms are the natural numbers `m` admitting such a representation with natural
exponents (so `1` is a term); the sum is taken over this set of natural numbers, as a `HasSum` over
the subtype, which is independent of the ordering of the terms.
-/

namespace OMA.S_oeis_a143512

/-- `m` is a term of A143512: a product of powers of `3, 5, 17, 257, 65537`. -/
def IsTerm (m : ℕ) : Prop :=
  ∃ a b c d e : ℕ, m = 3 ^ a * 5 ^ b * 17 ^ c * 257 ^ d * 65537 ^ e

theorem main :
    HasSum (fun m : {m : ℕ // IsTerm m} => (1 : ℝ) / (m : ℝ)) (4294967295 / 2147483648) := by
  sorry

end OMA.S_oeis_a143512
