import Mathlib

/-!
# OEIS A036845: minimum of the phi/sigma tug-of-war sequence with seed n

Source: https://oeis.org/A036845
Credit: Sudharsan Rajendiran

For a seed `n`, the phi/sigma tug-of-war sequence is `T(n,1) = phi(n)`, `T(n,2) = sigma(T(n,1))`,
`T(n,3) = phi(T(n,2))`, ..., applying Euler's totient at odd steps and the sum of divisors at even
steps. A036845(n) (offset 1) is `min_k T(n,k)`. The OEIS entry (Joseph L. Pe, Jan 2002) states two
conjectures: the sequence `T(n,k)` is eventually periodic in `k` for every `n`, and
`a(n) -> infinity` as `n -> infinity`. We state both, as a conjunction.

Conventions: `T n 0 = n` is the seed and `T n k` for `k ≥ 1` is the OEIS `T(n,k)`.
Eventually periodic means: there are `N` and a period `p > 0` with `T n (k + p) = T n k` for all
`k ≥ N`. The minimum `a n` is `sInf` of the values `T n k` with `k ≥ 1` (a minimum always exists in
`ℕ`). `a(n) -> infinity` is `Filter.Tendsto a atTop atTop`.
-/

namespace OMA.S_oeis_a036845

/-- The phi/sigma tug-of-war sequence with seed `n`: `T n 0 = n`, then totient at odd steps and
sum of divisors at even steps. -/
def T (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => if k % 2 = 0 then Nat.totient (T n k) else ArithmeticFunction.sigma 1 (T n k)

/-- A036845(n): the minimum of `T(n,k)` over `k ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {v : ℕ | ∃ k : ℕ, 1 ≤ k ∧ T n k = v}

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ N p : ℕ, 0 < p ∧ ∀ k : ℕ, N ≤ k → T n (k + p) = T n k) ∧
      Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a036845
