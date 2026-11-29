import Mathlib

/-!
# OEIS A261308: a(n+1) = abs(a(n) - gcd(a(n), 8n+7)), a(1) = 1

Source: https://oeis.org/A261308
Credit: Sudharsan Rajendiran

A261308 (offset 1) is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 8n+7)|`. The entry
states the conjecture that for all n, `a(n) = 0` implies that `8n+7 = a(n+1)` is prime (cf. A186260;
this is the sequence `u(n)` mentioned there). We state: for all `n ≥ 1`, `a(n) = 0` implies
that `8n + 7` is prime.

Conventions: the sequence takes natural-number values; `|x - y|` for natural numbers is computed
in `ℤ` and converted back with `Int.natAbs`. `a 0` is a junk value outside the offset (we set
it to `1` as well; it is not used by the statement).
-/

namespace OMA.S_oeis_a261308

/-- A261308(n) for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => Int.natAbs ((a (n + 1) : ℤ) - (Nat.gcd (a (n + 1)) (8 * (n + 1) + 7) : ℤ))

theorem main : ∀ n : ℕ, 1 ≤ n → a n = 0 → (8 * n + 7).Prime := by
  sorry

end OMA.S_oeis_a261308
