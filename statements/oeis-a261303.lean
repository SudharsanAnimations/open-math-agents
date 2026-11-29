import Mathlib

/-!
# OEIS A261303: a(n+1) = abs(a(n) - gcd(a(n), 3n+2)), a(1) = 1

Source: https://oeis.org/A261303
Credit: Sudharsan Rajendiran

A261303 (offset 1) is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 3n+2)|`. The entry
states the conjecture that for all n > 2, `a(n) = 0` implies that `3n+2 = a(n+1)` is prime (cf. A186255;
this is the sequence `u(n)` mentioned there). We state: for all `n ≥ 3`, `a(n) = 0` implies
that `3n + 2` is prime.

Conventions: the sequence takes natural-number values; `|x - y|` for natural numbers is computed
in `ℤ` and converted back with `Int.natAbs`. `a 0` is a junk value outside the offset (we set
it to `1` as well; it is not used by the statement).
-/

namespace OMA.S_oeis_a261303

/-- A261303(n) for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => Int.natAbs ((a (n + 1) : ℤ) - (Nat.gcd (a (n + 1)) (3 * (n + 1) + 2) : ℤ))

theorem main : ∀ n : ℕ, 3 ≤ n → a n = 0 → (3 * n + 2).Prime := by
  sorry

end OMA.S_oeis_a261303
