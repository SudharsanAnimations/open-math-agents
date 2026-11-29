import Mathlib

/-!
# OEIS A309420: a Ramanujan Machine continued fraction for 4/(3 Pi - 8)

Source: https://oeis.org/A309420
Credit: Sudharsan Rajendiran

A309420 is the decimal expansion of `4/(3π - 8)`. The entry records the conjecture (found by the
algorithm called The Ramanujan Machine) that
`4/(3π - 8) = 3 - 1*1/(6 - 2*3/(9 - 3*5/(12 - 4*7/(15 - ...))))`,
i.e. the continued fraction with partial denominators `3k` and partial numerators `k(2k - 1)`
(`k = 1, 2, 3, ...`, each subtracted). We state it as: the truncations of this continued fraction
converge to `4/(3π - 8)`.

Conventions: `trunc d k` is the tail starting at level `k`, truncated after `d` further levels:
`trunc 0 k = 3k` and `trunc (d + 1) k = 3k - k(2k - 1) / trunc d (k + 1)` (real division; the
convergents are `trunc d 1`).
-/

namespace OMA.S_oeis_a309420

/-- The tail `3k - k(2k-1)/(3(k+1) - (k+1)(2k+1)/(...))` of the continued fraction starting at
level `k`, truncated after `d` further levels. -/
noncomputable def trunc : ℕ → ℕ → ℝ
  | 0, k => 3 * k
  | d + 1, k => 3 * k - (k * (2 * k - 1) : ℝ) / trunc d (k + 1)

theorem main :
    Filter.Tendsto (fun d => trunc d 1) Filter.atTop (nhds (4 / (3 * Real.pi - 8))) := by
  sorry

end OMA.S_oeis_a309420
