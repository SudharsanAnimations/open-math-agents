import OMAStatements.S_oeis_a240434
import Mathlib

/-! Proof for OEIS A240434: `s(k) = 8 C(k,3) + 12 C(k,2) + 4 C(k,1)` (induction), and
`∑_k C(n,k) C(k,j) = C(n,j) 2^(n-j)` (coefficient of `X^j` in `(X + 2)^n`), so
`a(n) = 8 C(n,3) 2^(n-3) + 12 C(n,2) 2^(n-2) + 4 n 2^(n-1)`, which simplifies to the closed form.
Credit: Sudharsan Rajendiran -/

namespace OMA.P240434
open Polynomial OMA.S_oeis_a240434

lemma sum_choose_choose (n j : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k * k.choose j = n.choose j * 2 ^ (n - j) := by
  have e : (1 + X : ℕ[X]) + 1 = X + C 2 := by
    rw [show (C 2 : ℕ[X]) = 2 by simp]; ring
  have hp : (∑ k ∈ Finset.range (n + 1), C (n.choose k) * (1 + X : ℕ[X]) ^ k) = (X + C 2) ^ n := by
    rw [← e, add_pow]
    apply Finset.sum_congr rfl; intro k _; simp [mul_comm]
  have h := congrArg (fun p : ℕ[X] => p.coeff j) hp
  simp only [finsetSum_coeff, coeff_C_mul, add_comm (1 : ℕ[X]) X, coeff_X_add_one_pow,
    coeff_X_add_C_pow, Nat.cast_id] at h
  rw [h, mul_comm]

lemma two_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right, mul_add, ih]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; ring

lemma s_eq (k : ℕ) : s k = 8 * k.choose 3 + 12 * k.choose 2 + 4 * k := by
  induction k with
  | zero => simp [s]
  | succ k ih =>
    unfold s at *
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.choose_succ_succ' k 2,
      Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    have := two_choose_two k
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel] at this
      nlinarith [this]

lemma six_choose_three (m : ℕ) : 6 * (m + 3).choose 3 = (m + 3) * (m + 2) * (m + 1) := by
  have := Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3
  simp [Nat.descFactorial_succ, Nat.factorial] at this
  linarith

lemma six_a (n : ℕ) : 6 * a n = 2 ^ n * n * (5 + 6 * n + n ^ 2) := by
  have ha : a n = 8 * (n.choose 3 * 2 ^ (n - 3)) + 12 * (n.choose 2 * 2 ^ (n - 2)) +
      4 * (n.choose 1 * 2 ^ (n - 1)) := by
    unfold a
    simp only [s_eq, mul_add, Finset.sum_add_distrib]
    rw [← sum_choose_choose n 3, ← sum_choose_choose n 2, ← sum_choose_choose n 1,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1; congr 1
    all_goals apply Finset.sum_congr rfl; intro k _
    all_goals (try rw [Nat.choose_one_right]); ring
  rw [ha]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | rfl | h3
  · simp
  · simp [Nat.choose]
  · simp [Nat.choose]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h3 := six_choose_three m
    have h2 := two_choose_two (m + 3)
    simp only [show m + 3 - 3 = m by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 1 = m + 2 by omega, Nat.choose_one_right] at *
    rw [pow_succ, pow_succ, pow_succ]
    zify at h3 h2 ⊢
    linear_combination (8 * (2 : ℤ) ^ m) * h3 + (72 * (2 : ℤ) ^ m) * h2

end OMA.P240434

theorem OMA.solution : type_of% @OMA.S_oeis_a240434.main := by
  intro n
  have h := OMA.P240434.six_a n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    symm; apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [pow_succ] at h
    linarith
