import Mathlib

/-!
# MathOverflow 456826: a coupon-collector stopping time

Source: https://mathoverflow.net/questions/456826
Credit: Sudharsan Rajendiran

Coupons are drawn independently and uniformly from `n` types. Counter `N` counts draws of a new type
and counter `O` draws of an already seen type; the process stops at the first draw after which
`O = N`. The asker reports a heuristic giving `E[N] = Θ(n)` with a coefficient that is an irrational
number close to `0.8`; the answer makes this precise heuristically: if `t = c n` draws are made, then
`1 - e^(-c) = c/2`, so `c ≈ 1.59` (matching the asker's value) and `E[N] = t/2 ≈ 0.797 n`. We state the
uniform case of this conjecture: `E[N]/n → τ/2`, where `τ` is the positive root of `1 - e^(-τ) = τ/2`.

Conventions: `stopVal n k N O` is the expected final value of `N` from the state with `N` new and `O`
old draws so far, computed by a recursion with `k` remaining steps. A new type is drawn with
probability `(n - N)/n` and an old one with probability `N/n`. Since `N + O` grows by one per draw
and the process stops once `O = N ≤ n`, starting from the state `(1, 0)` after the first draw (which
is always new) with `2n` remaining steps suffices; the cut-off value is never reached with positive
probability.
-/

namespace OMA.S_mo_456826

/-- Expected final number of new draws, from the state `(N, O)` with `k` remaining steps, for `n`
coupon types. The process has stopped once `O = N`. -/
noncomputable def stopVal (n : ℕ) : ℕ → ℕ → ℕ → ℚ
  | 0, N, _ => N
  | k + 1, N, O =>
    if O = N then N
    else ((n : ℚ) - N) / n * stopVal n k (N + 1) O + (N : ℚ) / n * stopVal n k N (O + 1)

/-- The expected value of `N` at the stopping time, for `n` coupon types. -/
noncomputable def expectedN (n : ℕ) : ℚ :=
  stopVal n (2 * n) 1 0

theorem main :
    ∃ τ : ℝ, 0 < τ ∧ 1 - Real.exp (-τ) = τ / 2 ∧
      Filter.Tendsto (fun n : ℕ => (expectedN n : ℝ) / n) Filter.atTop (nhds (τ / 2)) := by
  sorry

end OMA.S_mo_456826
