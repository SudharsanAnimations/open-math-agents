import Mathlib

/-!
# MathOverflow 378147: Restricted divisor summatory function

Source: https://mathoverflow.net/questions/378147
Credit: Sudharsan Rajendiran

For `m ≥ 1` let `D_m(n)` be the number of divisors `d > 1` of `n` with `d ≡ 1 (mod m)`, and let
`a_n = 1 + ∑_{0 ≤ j < n} D_{2j+1}(n - j)`. The asker asks whether `a_n → ∞`, and conjectures from
numerical computations that `a_n ≥ ⌊log n⌋ - 1`. We state both claims as a conjunction
(`log` is the natural logarithm; the bound is stated for `n ≥ 1`).

Conventions: the congruence is `Nat.ModEq`, so for `m = 1` every divisor `d > 1` counts.
-/

namespace OMA.S_mo_378147

/-- `D m n`: the number of divisors `d > 1` of `n` with `d ≡ 1 (mod m)`. -/
def D (m n : ℕ) : ℕ :=
  ((Nat.divisors n).filter (fun d => 1 < d ∧ d ≡ 1 [MOD m])).card

/-- `a n = 1 + ∑_{0 ≤ j < n} D_{2j+1}(n - j)`. -/
def a (n : ℕ) : ℕ :=
  1 + ∑ j ∈ Finset.range n, D (2 * j + 1) (n - j)

theorem main :
    Filter.Tendsto a Filter.atTop Filter.atTop ∧
      ∀ n : ℕ, 1 ≤ n → ⌊Real.log (n : ℝ)⌋ - 1 ≤ (a n : ℤ) := by
  sorry

end OMA.S_mo_378147
