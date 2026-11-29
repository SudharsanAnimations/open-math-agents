import Mathlib

/-!
# OEIS A321941: integrality of the scaled coefficients r_n of Brent, Glasser and Guttmann

Source: https://oeis.org/A321941
Credit: Sudharsan Rajendiran

A321941(n) (offset 0) is the numerator of the rational number `r_n = 64^n d_n` of Brent, Glasser and
Guttmann (2018), A conjectured integer sequence arising from the exponential integral, where `d_n` is
the `n`-th coefficient (`d_0 = 1`) of the asymptotic expansion of the Maclaurin coefficients of a
Hadamard product involving the exponential integral. The entry states the conjecture (Conjecture 10
of the paper, verified for `n ≤ 1000`) that every `r_n` is an integer, so that all denominators are 1.
We state: for every `k`, `64^k d_k` is an integer.

Conventions: we define `d_k` by the recurrence proved in Corollary 15 of the paper:
`d_0 = 1` and, for `k ≥ 1`, `8 k d_k = Sum_{j=0}^{k-1} alpha(j, k) d_j`, where, with `m = k - j`
and `tau = j + 1/2`, and `(tau)_i` the rising factorial (`ascPochhammer`),
`alpha(j, k) = (-1 + 3 * 2^(m-1) - 2 * 3^m) (tau)_(m-1)/(m-1)! + (7 - 17 * 2^m + 17 * 3^m) (tau)_m/m!
 + (-13 + 38 * 2^m - 33 * 3^m) (tau)_(m+1)/(m+1)! + 6 (1 - 4 * 2^m + 3 * 3^m) (tau)_(m+2)/(m+2)!`.
With this definition `64^k d_k` reproduces the listed data `1, -14, 86, -3660, -1042202, ...`.
-/

namespace OMA.S_oeis_a321941

/-- The rising factorial `(t)_i = t (t + 1) ... (t + i - 1)` over `ℚ`. -/
noncomputable def rise (t : ℚ) (i : ℕ) : ℚ :=
  (ascPochhammer ℚ i).eval t

/-- The coefficient `alpha(j, k)` of Corollary 15 (used for `j < k`, so `m = k - j ≥ 1`). -/
noncomputable def alpha (j k : ℕ) : ℚ :=
  let m := k - j
  let t : ℚ := j + 1 / 2
  (-1 + 3 * 2 ^ (m - 1) - 2 * 3 ^ m) * rise t (m - 1) / (m - 1).factorial +
    (7 - 17 * 2 ^ m + 17 * 3 ^ m) * rise t m / m.factorial +
    (-13 + 38 * 2 ^ m - 33 * 3 ^ m) * rise t (m + 1) / (m + 1).factorial +
    6 * (1 - 4 * 2 ^ m + 3 * 3 ^ m) * rise t (m + 2) / (m + 2).factorial

/-- The list `[d_0, ..., d_k]`. -/
noncomputable def dList : ℕ → List ℚ
  | 0 => [1]
  | k + 1 =>
    dList k ++
      [(∑ j ∈ Finset.range (k + 1), alpha j (k + 1) * (dList k).getD j 0) / (8 * (k + 1 : ℚ))]

/-- The coefficient `d_k` of the asymptotic expansion. -/
noncomputable def d (k : ℕ) : ℚ :=
  (dList k).getD k 0

theorem main : ∀ k : ℕ, ∃ z : ℤ, (64 : ℚ) ^ k * d k = z := by
  sorry

end OMA.S_oeis_a321941
