import Mathlib

/-!
# OEIS A385714: least k such that k^n is a sum of three distinct positive cubes

Source: https://oeis.org/A385714
Credit: Sudharsan Rajendiran

A385714(n) is the smallest positive integer `k` such that the Diophantine equation
`x^3 + y^3 + z^3 = k^n` with `0 < x < y < z` has an integer solution (or `-1` if there is none).
Chai Wah Wu conjectured (Jul 2025) that
* if `n ≥ 24` and `n ≡ 0 (mod 3)` then `a(n) = 2` (later proved by David A. Corneth),
* if `n ≥ 23` and `n ≡ 2 (mod 3)` then `a(n) = 3`,
* if `n ≥ 7` and `n ≡ 1 (mod 3)` then `a(n) = 6`.
We state the conjunction of the three claims.

Conventions: `S n` is the set of positive `k` for which a solution exists, and `a(n) = v` is
expressed as `IsLeast (S n) v`, which is independent of the `-1` convention for an empty set.
Since `0 < x < y < z`, the variables range over `ℕ`.
-/

namespace OMA.S_oeis_a385714

/-- The set of positive integers `k` such that `x^3 + y^3 + z^3 = k^n` has a solution with
`0 < x < y < z`. -/
def S (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ ∃ x y z : ℕ, 0 < x ∧ x < y ∧ y < z ∧ x ^ 3 + y ^ 3 + z ^ 3 = k ^ n}

theorem main :
    (∀ n : ℕ, 24 ≤ n → n % 3 = 0 → IsLeast (S n) 2) ∧
      (∀ n : ℕ, 23 ≤ n → n % 3 = 2 → IsLeast (S n) 3) ∧
      (∀ n : ℕ, 7 ≤ n → n % 3 = 1 → IsLeast (S n) 6) := by
  sorry

end OMA.S_oeis_a385714
