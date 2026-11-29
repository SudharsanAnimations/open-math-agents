import Mathlib

/-!
# MO 383413: transcendence of the sums of reciprocals of prime partial sums and primorials

Source: https://mathoverflow.net/questions/383413
Credit: Sudharsan Rajendiran

Let `p_n` be the `n`-th prime. Zhi-Wei Sun asks whether the numbers
`c_1 = ∑_{n ≥ 1} 1/(p_1 + ⋯ + p_n)` and `c_2 = ∑_{n ≥ 1} 1/(p_1 ⋯ p_n)` are transcendental, and
says he believes the answer is positive (`c_1 ≈ 1.023476`). The comments note that `c_2` is known
to be irrational; transcendence of either number is open. We state the believed positive answer:
both `c_1` and `c_2` are transcendental over `ℚ`.

Conventions: `p_{k+1} = Nat.nth Nat.Prime k` (so `p_1 = 2`); the series are `tsum`s over `k : ℕ`
of the `(k+1)`-st terms, as real numbers (both series converge).
-/

namespace OMA.S_mo_383413

/-- `c_1 = ∑_{n ≥ 1} 1/(p_1 + ⋯ + p_n)`. -/
noncomputable def c₁ : ℝ :=
  ∑' k : ℕ, 1 / ∑ i ∈ Finset.range (k + 1), (Nat.nth Nat.Prime i : ℝ)

/-- `c_2 = ∑_{n ≥ 1} 1/(p_1 ⋯ p_n)`. -/
noncomputable def c₂ : ℝ :=
  ∑' k : ℕ, 1 / ∏ i ∈ Finset.range (k + 1), (Nat.nth Nat.Prime i : ℝ)

theorem main : Transcendental ℚ c₁ ∧ Transcendental ℚ c₂ := by
  sorry

end OMA.S_mo_383413
