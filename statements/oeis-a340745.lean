import Mathlib

/-!
# OEIS A340745: number of add-the-square iterations from 1/n to reach 1

Source: https://oeis.org/A340745
Credit: Sudharsan Rajendiran

For `n > 0` let `t(0) = 1/n` and `t(k) = t(k-1) + t(k-1)^2`; A340745(n) is the smallest `k` with
`t(k) ≥ 1`. The constant `c0 = -1.329122322...` (A340875) is the limit, as `k → ∞`, of
`k - 1/x(k) + log(x(k))`, where `x(0) = 1` and `x(k) = (sqrt(4 x(k-1) + 1) - 1)/2` (so that `k`
add-the-square iterations from `x(k)` reach exactly `1`). The entry conjectures
`a(n) = ceiling(n + log(n) + c0 + (1/2)/n)` for all `n > 1`.

Conventions: `t` is computed exactly in `ℚ`; `log` is the natural logarithm `Real.log`. The constant
`c0` enters through its defining limit: the statement is that for every real `c0` that is the limit
above, the formula holds for all `n > 1`.
-/

namespace OMA.S_oeis_a340745

/-- `t n k`: the `k`-th add-the-square iterate starting from `1/n`. -/
def t (n : ℕ) : ℕ → ℚ
  | 0 => 1 / (n : ℚ)
  | k + 1 => t n k + t n k ^ 2

/-- A340745(n): the least `k` with `t n k ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ t n k}

/-- `x k`: the real number from which `k` add-the-square iterations reach exactly `1`. -/
noncomputable def x : ℕ → ℝ
  | 0 => 1
  | k + 1 => (Real.sqrt (4 * x k + 1) - 1) / 2

theorem main :
    ∀ c0 : ℝ,
      Filter.Tendsto (fun k : ℕ => (k : ℝ) - 1 / x k + Real.log (x k)) Filter.atTop (nhds c0) →
        ∀ n : ℕ, 1 < n →
          (a n : ℤ) = ⌈(n : ℝ) + Real.log n + c0 + (1 / 2) / (n : ℝ)⌉ := by
  sorry

end OMA.S_oeis_a340745
