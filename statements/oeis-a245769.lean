import Mathlib

/-!
# OEIS A245769: a(n) = Sum_{k=0..n} C(n,k) C(n+k,k)/(2k-1)

Source: https://oeis.org/A245769
Credit: Sudharsan Rajendiran

A245769(n) = `∑_{k=0}^{n} C(n,k) C(n+k,k) / (2k-1)` for `n ≥ 0` (offset 0; the data begins
-1, 1, 7, 25, 87, 329, ...). Zhi-Wei Sun conjectured (Aug 2014) that the sequence
`a(n+1)/a(n)` (`n = 3, 4, ...`) is strictly increasing with limit `3 + 2√2`, and that the sequence
`a(n+1)^(1/(n+1)) / a(n)^(1/n)` (`n = 5, 6, ...`) is strictly decreasing with limit `1`.

Conventions: `a n` is computed in `ℚ` (the sum is an integer, as noted in the entry) and cast to `ℝ`;
`n`-th roots are real powers `x ^ (1 / n : ℝ)`, applied only for `n ≥ 5`, where `a n > 0`.
Strict monotonicity on the index ranges is `StrictMonoOn` / `StrictAntiOn` on `Set.Ici 3` and
`Set.Ici 5`; limits are `Filter.Tendsto` along `Filter.atTop`.
-/

namespace OMA.S_oeis_a245769

/-- A245769(n) = `∑_{k=0}^{n} C(n,k) C(n+k,k) / (2k-1)`, computed in `ℚ`. -/
def a (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    ((n.choose k : ℚ) * ((n + k).choose k : ℚ)) / (2 * (k : ℚ) - 1)

/-- The ratio `a(n+1)/a(n)` as a real number. -/
noncomputable def ratio (n : ℕ) : ℝ := ((a (n + 1) : ℚ) : ℝ) / ((a n : ℚ) : ℝ)

/-- The ratio `a(n+1)^(1/(n+1)) / a(n)^(1/n)` as a real number. -/
noncomputable def rootRatio (n : ℕ) : ℝ :=
  ((a (n + 1) : ℚ) : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) / ((a n : ℚ) : ℝ) ^ ((1 : ℝ) / (n : ℝ))

theorem main :
    StrictMonoOn ratio (Set.Ici 3) ∧
      Filter.Tendsto ratio Filter.atTop (nhds (3 + 2 * Real.sqrt 2)) ∧
      StrictAntiOn rootRatio (Set.Ici 5) ∧
      Filter.Tendsto rootRatio Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a245769
