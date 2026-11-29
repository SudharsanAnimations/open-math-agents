import Mathlib

/-!
# OEIS A120355: least k such that the n-th convergent to e has the form m/k!

Source: https://oeis.org/A120355
Credit: Sudharsan Rajendiran

A120355(n) (offset 0) is the least `k > 0` such that the `n`-th convergent to `e` equals `m/k!`
for some integer `m`. Data: 1, 1, 3, 4, 7, 8, 13, 71, 31, 67, 13, 89, 83, 18089, ...
A007677(n) is the denominator of the `n`-th convergent to `e` (1, 1, 3, 4, 7, 32, 39, 71, ...) and
A006530 is the greatest prime factor. Chai Wah Wu (Feb 2026) conjectures that
`a(n) = A006530(A007677(n))` for `n > 5`.

Formalization conventions: the `n`-th convergent is `(GenContFract.of (Real.exp 1)).convs n`
(index 0 is the convergent `2/1`, matching the offset 0 of A120355 and A007677). The denominator
`den n` is the least positive `d` such that the convergent equals `m/d` for an integer `m` (the
reduced denominator), and `gpf d = d.primeFactors.sup id` is its greatest prime factor.
-/

namespace OMA.S_oeis_a120355

/-- The `n`-th convergent of the continued fraction of `e`. -/
noncomputable def conv (n : ℕ) : ℝ := (GenContFract.of (Real.exp 1)).convs n

/-- A120355(n): the least `k > 0` such that the `n`-th convergent equals `m / k!`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ m : ℤ, conv n = (m : ℝ) / (k.factorial : ℝ)}

/-- A007677(n): the (reduced) denominator of the `n`-th convergent to `e`. -/
noncomputable def den (n : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∃ m : ℤ, conv n = (m : ℝ) / (d : ℝ)}

/-- The greatest prime factor (A006530; `0` for `1`). -/
def gpf (d : ℕ) : ℕ := d.primeFactors.sup id

theorem main : ∀ n : ℕ, 5 < n → a n = gpf (den n) := by
  sorry

end OMA.S_oeis_a120355
