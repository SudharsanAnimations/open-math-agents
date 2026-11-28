import OMAStatements.S_oeis_a320907
import Mathlib

/-! Proof for OEIS A320907: write `T(n, k) = R(2n+1-k, k)` with
`R(m, k) = Σ_{j ≤ m} C(m, m+1-k+j) C(j+2, 2)`, which satisfies Pascal's rule
`R(m+1, k+1) = R(m, k+1) + R(m, k)` and `R(m, 0) = 0`. With the even diagonal sums
`V(n) = Σ_{k ≤ n} R(2n-k, k)` this gives `a(n+1) = V(n+1) + a(n)` and
`V(n+1) = a(n) + V(n) + R(n, n+1)`, where `R(n, n+1) = Σ_j C(n, j) C(j+2, 2) = 2^(n-3) (n^2+7n+8)`.
Hence `a(n+2) = 3a(n+1) - a(n) + 2^(n+1) ((n+1)^2 + 7(n+1) + 8)/8`, and applying `(1-2E^-1)^3`
yields the order-5 recurrence; the g.f. follows by coefficient comparison.
Credit: Sudharsan Rajendiran -/

namespace OMA.P320907
open Finset OMA.S_oeis_a320907

def R (m k : ℕ) : ℕ := ∑ j ∈ range (m + 1), m.choose (m + 1 - k + j) * (j + 2).choose 2

def V (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), R (2 * n - k) k

lemma R_zero (m : ℕ) : R m 0 = 0 := by
  unfold R
  apply sum_eq_zero
  intro j _
  rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

lemma R_succ (m k : ℕ) (h : k ≤ m) : R (m + 1) (k + 1) = R m (k + 1) + R m k := by
  unfold R
  rw [sum_range_succ, Nat.choose_eq_zero_of_lt (n := m + 1) (k := m + 1 + 1 - (k + 1) + (m + 1))
    (by omega), zero_mul, add_zero, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [show m + 1 + 1 - (k + 1) + j = (m - k + j) + 1 by omega, Nat.choose_succ_succ',
    show m + 1 - (k + 1) + j = m - k + j by omega, show m + 1 - k + j = m - k + j + 1 by omega]
  ring

lemma aR (n : ℕ) : a n = ∑ k ∈ range (n + 1), R (2 * n + 1 - k) k := by
  unfold a
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hk
  unfold T R
  rw [show 2 * n + 2 - k = (2 * n + 1 - k) + 1 by omega,
    show 2 * n + 2 - 2 * k = 2 * n + 1 - k + 1 - k by omega]

lemma stepA (n : ℕ) : a (n + 1) = V (n + 1) + a n := by
  rw [aR, aR]
  unfold V
  rw [sum_range_succ' (fun k => R (2 * (n + 1) + 1 - k) k), sum_range_succ' (fun k => R (2 * (n + 1) - k) k),
    R_zero, R_zero, add_zero, add_zero, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hk
  rw [show 2 * (n + 1) + 1 - (k + 1) = (2 * n + 1 - k) + 1 by omega, R_succ _ _ (by omega),
    show 2 * (n + 1) - (k + 1) = 2 * n + 1 - k by omega]

lemma stepB (n : ℕ) : V (n + 1) = a n + V n + R n (n + 1) := by
  have h1 : V (n + 1) = ∑ k ∈ range (n + 1), R (2 * n - k) (k + 1) + V n := by
    unfold V
    rw [sum_range_succ', R_zero, add_zero, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    rw [show 2 * (n + 1) - (k + 1) = (2 * n - k) + 1 by omega, R_succ _ _ (by omega)]
  have h2 : a n = ∑ k ∈ range n, R (2 * n - k) (k + 1) := by
    rw [aR, sum_range_succ', R_zero, add_zero]
    apply sum_congr rfl
    intro k hk
    rw [show 2 * n + 1 - (k + 1) = 2 * n - k by omega]
  rw [h1, h2, sum_range_succ, show 2 * n - n = n by omega]
  ring

lemma gen (N : ℕ) (f : ℕ → ℕ) : ∑ j ∈ range (N + 1 + 1), (N + 1).choose j * f j =
    ∑ j ∈ range (N + 1), N.choose j * f j + ∑ j ∈ range (N + 1), N.choose j * f (j + 1) := by
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib]
  rw [sum_range_succ' (fun j => N.choose j * f j), sum_range_succ (fun j => N.choose (j + 1) * f (j + 1)),
    Nat.choose_eq_zero_of_lt (n := N) (k := N + 1) (by omega)]
  simp only [Nat.choose_zero_right, zero_mul, add_zero]
  ring

def P1 (N : ℕ) : ℕ := ∑ j ∈ range (N + 1), N.choose j * (j + 2)

def P2 (N : ℕ) : ℕ := ∑ j ∈ range (N + 1), N.choose j * (j + 2).choose 2

lemma P1_succ (N : ℕ) : P1 (N + 1) = P1 N + P1 N + 2 ^ N := by
  unfold P1
  have e : ∑ j ∈ range (N + 1), N.choose j * (j + 1 + 2) =
      ∑ j ∈ range (N + 1), N.choose j * (j + 2) + ∑ j ∈ range (N + 1), N.choose j := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [gen, e, Nat.sum_range_choose]
  ring

lemma P1_eq (N : ℕ) : (2 : ℚ) * P1 N = 2 ^ N * (N + 4) := by
  induction N with
  | zero => norm_num [P1]
  | succ N ih =>
    rw [P1_succ]; push_cast
    linear_combination 2 * ih

lemma P2_succ (N : ℕ) : P2 (N + 1) = P2 N + P2 N + P1 N := by
  unfold P2 P1
  have e : ∑ j ∈ range (N + 1), N.choose j * (j + 1 + 2).choose 2 =
      ∑ j ∈ range (N + 1), N.choose j * (j + 2).choose 2 + ∑ j ∈ range (N + 1), N.choose j * (j + 2) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.choose_succ_succ, Nat.choose_one_right]
    ring
  rw [gen, e]
  ring

lemma P2_eq (N : ℕ) : (8 : ℚ) * P2 N = 2 ^ N * (N ^ 2 + 7 * N + 8) := by
  induction N with
  | zero => norm_num [P2]
  | succ N ih =>
    rw [P2_succ]; push_cast
    linear_combination 2 * ih + 4 * P1_eq N

lemma Rdiag (n : ℕ) : R n (n + 1) = P2 n := by
  unfold R P2
  apply sum_congr rfl
  intro j _
  rw [show n + 1 - (n + 1) + j = j by omega]

lemma key (n : ℕ) : (a (n + 2) : ℚ) = 3 * a (n + 1) - a n +
    2 ^ (n + 1) * (((n : ℚ) + 1) ^ 2 + 7 * ((n : ℚ) + 1) + 8) / 8 := by
  have h1 := stepA (n + 1)
  have h2 := stepB (n + 1)
  have h3 := stepA n
  have h4 := P2_eq (n + 1)
  rw [Rdiag] at h2
  have c1 : (a (n + 1 + 1) : ℚ) = V (n + 1 + 1) + a (n + 1) := by exact_mod_cast h1
  have c2 : (V (n + 1 + 1) : ℚ) = a (n + 1) + V (n + 1) + P2 (n + 1) := by exact_mod_cast h2
  have c3 : (a (n + 1) : ℚ) = V (n + 1) + a n := by exact_mod_cast h3
  push_cast at h4
  linear_combination c1 + c2 - c3 + h4 / 8

lemma rec5 (m : ℕ) : (a (m + 5) : ℚ) = 9 * a (m + 4) - 31 * a (m + 3) + 50 * a (m + 2) -
    36 * a (m + 1) + 8 * a m := by
  have k3 := key (m + 3)
  have k2 := key (m + 2)
  have k1 := key (m + 1)
  have k0 := key m
  push_cast at k3 k2 k1 k0
  linear_combination k3 - 6 * k2 + 12 * k1 - 8 * k0

lemma v0 : a 0 = 0 := by decide
lemma v1 : a 1 = 1 := by decide
lemma v2 : a 2 = 7 := by decide
lemma v3 : a 3 = 33 := by decide
lemma v4 : a 4 = 130 := by decide

end OMA.P320907

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a320907.main := by
  refine ⟨?_, ?_⟩
  · ext m
    have hX : ((1 - 2 * X) ^ 3 * (1 - 3 * X + X ^ 2) : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 +
        C (-9 : ℚ) * X ^ 1 + C (31 : ℚ) * X ^ 2 + C (-50 : ℚ) * X ^ 3 + C (36 : ℚ) * X ^ 4 +
        C (-8 : ℚ) * X ^ 5 := by
      simp only [map_neg, map_one, map_ofNat]; ring
    rw [hX]
    have hN : (X * (1 - X) ^ 2 : PowerSeries ℚ) = X ^ 1 * C (1 : ℚ) + X ^ 2 * C (-2 : ℚ) +
        X ^ 3 * C (1 : ℚ) := by
      simp only [map_neg, map_one, map_ofNat]; ring
    rw [hN]
    simp only [mul_add, map_add, coeff_mk, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow',
      coeff_X_pow, coeff_mul_C, Nat.zero_le, if_true, Nat.sub_zero]
    rcases Nat.lt_or_ge m 5 with hm | hm
    · interval_cases m <;> norm_num [OMA.P320907.v0, OMA.P320907.v1, OMA.P320907.v2,
        OMA.P320907.v3, OMA.P320907.v4]
    · obtain ⟨q, rfl⟩ : ∃ q, m = q + 5 := ⟨m - 5, by omega⟩
      simp only [if_pos (show 1 ≤ q + 5 by omega), if_pos (show 2 ≤ q + 5 by omega),
        if_pos (show 3 ≤ q + 5 by omega), if_pos (show 4 ≤ q + 5 by omega),
        if_pos (show 5 ≤ q + 5 by omega), if_neg (show ¬ (q + 5 = 1) by omega),
        if_neg (show ¬ (q + 5 = 2) by omega), if_neg (show ¬ (q + 5 = 3) by omega),
        show q + 5 - 1 = q + 4 by omega, show q + 5 - 2 = q + 3 by omega,
        show q + 5 - 3 = q + 2 by omega, show q + 5 - 4 = q + 1 by omega,
        show q + 5 - 5 = q by omega]
      linear_combination OMA.P320907.rec5 q
  · intro n hn
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 5 := ⟨n - 5, by omega⟩
    simp only [show q + 5 - 1 = q + 4 by omega, show q + 5 - 2 = q + 3 by omega,
      show q + 5 - 3 = q + 2 by omega, show q + 5 - 4 = q + 1 by omega,
      show q + 5 - 5 = q by omega]
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination OMA.P320907.rec5 q
