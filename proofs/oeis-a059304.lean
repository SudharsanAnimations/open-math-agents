import OMAStatements.S_oeis_a059304
import Mathlib

/-! Proof for OEIS A059304: `binomial(j + k, n)` is the coefficient of `X^n` in `(1 + X)^(j + k)`, and
`Σ_j binomial(n, j) (1 + X)^j = (X + 2)^n`, so the double sum is the coefficient of `X^n` in
`(X + 2)^(2n)`, namely `2^n binomial(2n, n) = a(n)`.
Credit: @SudharsanAnimations -/

namespace OMA.P059304
open Polynomial Nat

lemma a_eq (n : ℕ) : OMA.S_oeis_a059304.a n = 2 ^ n * (2 * n).choose n := by
  unfold OMA.S_oeis_a059304.a
  have hd : n ! * n ! ∣ (2 * n)! := by
    rw [two_mul]; exact Nat.factorial_mul_factorial_dvd_factorial_add n n
  rw [Nat.choose_eq_factorial_div_factorial (by omega), show 2 * n - n = n by omega, sq,
    Nat.mul_div_assoc _ hd]

lemma key (n : ℕ) : (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      n.choose j * n.choose k * (j + k).choose n) = 2 ^ n * (2 * n).choose n := by
  have e : (1 + X : ℕ[X]) + 1 = X + C 2 := by
    rw [show (C 2 : ℕ[X]) = 2 by simp]; ring
  have hp : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℕ[X]) * (1 + X) ^ j) = (X + C 2) ^ n := by
    rw [← e, add_pow]
    apply Finset.sum_congr rfl; intro j _; simp [mul_comm]
  have h2 : ((X + C 2 : ℕ[X]) ^ n) * (X + C 2) ^ n = (X + C 2) ^ (2 * n) := by ring
  have hc : ((X + C 2 : ℕ[X]) ^ (2 * n)).coeff n = 2 ^ n * (2 * n).choose n := by
    rw [coeff_X_add_C_pow, show 2 * n - n = n by omega, Nat.cast_id, mul_comm]
  rw [← hc, ← h2, ← hp, Finset.sum_mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl; intro j _
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl; intro k _
  rw [show (n.choose j : ℕ[X]) * (1 + X) ^ j * ((n.choose k : ℕ[X]) * (1 + X) ^ k) =
      C (n.choose j * n.choose k) * (1 + X) ^ (j + k) by simp [pow_add]; ring,
    coeff_C_mul, add_comm (1 : ℕ[X]) X, coeff_X_add_one_pow, Nat.cast_id]

end OMA.P059304

theorem OMA.solution : type_of% @OMA.S_oeis_a059304.main := by
  intro n
  rw [OMA.P059304.a_eq, OMA.P059304.key]
