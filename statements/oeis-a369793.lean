import Mathlib

/-!
# OEIS A369793: cycles of the smallest-semiperimeter map A063655

Source: https://oeis.org/A369793
Credit: Sudharsan Rajendiran

A369793(n) is the number of occurrences of `n` in A063655, the smallest semiperimeter of an
integral rectangle with area `n`, i.e. `A063655(k) = min_{d | k} (d + k/d)`. Consider the directed
graph on the positive integers with an edge from `k` to `n` iff `A063655(k) = n`; `a(n)` is the
in-degree of `n`. As conjectured in A369110, the entry conjectures that the only cycles in this
graph are from 4 to itself and between 5 and 6. (A369110 records a short proof by Jason Yuen,
Mar 2024.) We state: if `k >= 1` returns to itself after `j >= 1` applications of A063655, then
`k` is 4, 5 or 6.

Conventions: `f k = sInf {d + k/d | d ∣ k}` is A063655 for `k >= 1` (`f 1 = 2`, `f 4 = 4`,
`f 5 = 6`, `f 6 = 5`). Cycles are expressed through the iterate `f^[j]`.
-/

namespace OMA.S_oeis_a369793

/-- A063655(k): the minimum of `d + k/d` over the divisors `d` of `k`. -/
noncomputable def f (k : ℕ) : ℕ := sInf {s | ∃ d : ℕ, d ∣ k ∧ s = d + k / d}

theorem main : ∀ k j : ℕ, 1 ≤ k → 1 ≤ j → f^[j] k = k → k ∈ ({4, 5, 6} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a369793
