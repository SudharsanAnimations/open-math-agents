import Mathlib

/-!
# OEIS A143027: sturdy primes

Source: https://oeis.org/A143027
Credit: Sudharsan Rajendiran

A143027 lists the sturdy primes: primes `p` such that in binary notation `k*p` has at least as many
1-bits as `p` for all `k > 0`. The entry lists 2, 3, 5, 7, 17, 31, 73, 89, 127, 257, 1801, 2089, 8191,
65537, 131071, 178481, 262657, 524287, 2099863, and reports (T. D. Noe, Mar 2010) that Max Alekseyev
showed 6700417, 13264529, 20394401, 97685839 are not sturdy and conjectured that 616318177 is the next
term. We state: the sturdy primes `p ≤ 616318177` are exactly these nineteen numbers together with
616318177.

Conventions: the number of 1-bits of `n` is `(Nat.digits 2 n).sum`.
-/

namespace OMA.S_oeis_a143027

/-- The number of 1-bits in the binary expansion of `n`. -/
def bits (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- `p` is sturdy: every positive multiple of `p` has at least as many 1-bits as `p`. -/
def Sturdy (p : ℕ) : Prop := ∀ k : ℕ, 0 < k → bits p ≤ bits (k * p)

theorem main :
    {p : ℕ | p.Prime ∧ Sturdy p ∧ p ≤ 616318177} =
      ({2, 3, 5, 7, 17, 31, 73, 89, 127, 257, 1801, 2089, 8191, 65537, 131071, 178481, 262657,
        524287, 2099863, 616318177} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a143027
