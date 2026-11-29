import Mathlib

/-!
# OEIS A262536: Zhi-Wei Sun's conjectures on gaps between x^n + y^n and z^n

Source: https://oeis.org/A262536
Credit: Sudharsan Rajendiran

A262536 lists the positive integers `z` such that `pi(x^3 + y^3) = pi(z^3)` for some `0 < x ≤ y < z`.
In this entry Zhi-Wei Sun (Sep 2015) conjectures, for exponents `n > 3`:
(i) for `x, y, z > 0` with `{x, y} ≠ {1, z}`, `|x^n + y^n - z^n| ≥ 2^n - 2`, unless `n = 5`,
`{x, y} = {13, 16}` and `z = 17`;
(ii) for `x, y, z > 0` with `z ∉ {x, y}`, there is a prime `p` strictly between `x^n + y^n` and `z^n`,
with the same exception;
(iii) for `x > y ≥ 0` and `z > 0` with `x ≠ z`, there is a prime `p` strictly between `x^n - y^n` and
`z^n`. We state the three parts as a conjunction.

Conventions: `x, y, z, p` are natural numbers; `{x, y}` and `{1, z}` are compared as finite sets; the
absolute value in (i) is taken in `ℤ`; strictly between means `a < p < b` or `b < p < a`.
-/

namespace OMA.S_oeis_a262536

/-- The single exceptional case `n = 5`, `{x, y} = {13, 16}`, `z = 17`. -/
def Exception (n x y z : ℕ) : Prop := n = 5 ∧ ({x, y} : Finset ℕ) = {13, 16} ∧ z = 17

/-- There is a prime strictly between `a` and `b`. -/
def PrimeBetween (a b : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ (a < p ∧ p < b ∨ b < p ∧ p < a)

theorem main :
    (∀ n x y z : ℕ, 3 < n → 0 < x → 0 < y → 0 < z → ({x, y} : Finset ℕ) ≠ {1, z} →
      ¬ Exception n x y z → (2 : ℤ) ^ n - 2 ≤ |(x : ℤ) ^ n + (y : ℤ) ^ n - (z : ℤ) ^ n|) ∧
    (∀ n x y z : ℕ, 3 < n → 0 < x → 0 < y → 0 < z → z ≠ x → z ≠ y →
      ¬ Exception n x y z → PrimeBetween (x ^ n + y ^ n) (z ^ n)) ∧
    (∀ n x y z : ℕ, 3 < n → y < x → 0 < z → x ≠ z → PrimeBetween (x ^ n - y ^ n) (z ^ n)) := by
  sorry

end OMA.S_oeis_a262536
