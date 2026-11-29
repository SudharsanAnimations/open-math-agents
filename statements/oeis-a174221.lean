import Mathlib

/-!
# OEIS A174221: the PrimeLatz map

Source: https://oeis.org/A174221
Credit: Sudharsan Rajendiran

A174221(n) = `n/2` if `n` is even, otherwise `n` plus the next three primes greater than `n`
(offset 0). The entry relates the map to the PrimeLatz conjecture: iterating `k ↦ A174221(k)` from any
starting value `n ≥ 0`, the trajectory eventually enters a loop.

Conventions: `nextPrime m` is the least prime `p > m` (computable via `Nat.find`). For odd `n`, with
`p₁ = nextPrime n`, `p₂ = nextPrime p₁`, `p₃ = nextPrime p₂`, the value is `n + p₁ + p₂ + p₃`.
That the trajectory eventually enters a loop is stated as eventual periodicity of the orbit:
`∃ N p, 0 < p ∧ ∀ m ≥ N, a^[m + p] n = a^[m] n`.
-/

namespace OMA.S_oeis_a174221

/-- The least prime strictly greater than `m`. -/
def nextPrime (m : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (m + 1))

/-- A174221(n): `n/2` for even `n`, otherwise `n` plus the next three primes after `n`. -/
def a (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2
  else n + nextPrime n + nextPrime (nextPrime n) + nextPrime (nextPrime (nextPrime n))

/-- The PrimeLatz conjecture: every trajectory of `a` is eventually periodic. -/
theorem main : ∀ n : ℕ, ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, a^[m + p] n = a^[m] n := by
  sorry

end OMA.S_oeis_a174221
