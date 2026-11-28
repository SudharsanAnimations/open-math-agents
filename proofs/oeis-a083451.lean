import OMAStatements.S_oeis_a083451
import Mathlib

/-! Proof for OEIS A083451: the leading block gives `cat n n ≥ n · 10^{d (n - 1)}`, while
`n < 10^d` gives `n^n = n · n^{n-1} < n · 10^{d (n - 1)}` for `n > 1`.
Credit: Sudharsan Rajendiran -/

namespace OMA.P083451
open OMA.S_oeis_a083451

lemma cat_ge (n k : ℕ) : n * 10 ^ (numDigits n * k) ≤ cat n (k + 1) := by
  induction k with
  | zero => simp [cat]
  | succ k ih =>
    show n * 10 ^ (numDigits n * (k + 1)) ≤ cat n (k + 1) * 10 ^ numDigits n + n
    rw [mul_add, mul_one, pow_add, ← mul_assoc]
    have := Nat.mul_le_mul_right (10 ^ numDigits n) ih
    omega

end OMA.P083451

theorem OMA.solution : type_of% @OMA.S_oeis_a083451.main := by
  intro n hn
  open OMA.S_oeis_a083451 in
  unfold a
  have hlt : n < 10 ^ numDigits n := Nat.lt_base_pow_length_digits (by norm_num)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hge := OMA.P083451.cat_ge (m + 1) m
  have hpow : (m + 1) ^ m < (10 ^ numDigits (m + 1)) ^ m :=
    Nat.pow_lt_pow_left hlt (by omega)
  have key : (m + 1) ^ (m + 1) < cat (m + 1) (m + 1) := by
    calc (m + 1) ^ (m + 1) = (m + 1) * (m + 1) ^ m := by ring
      _ < (m + 1) * (10 ^ numDigits (m + 1)) ^ m := Nat.mul_lt_mul_of_pos_left hpow (by omega)
      _ = (m + 1) * 10 ^ (numDigits (m + 1) * m) := by rw [pow_mul]
      _ ≤ cat (m + 1) (m + 1) := hge
  have : ((m + 1 : ℕ) : ℤ) ^ (m + 1) < (cat (m + 1) (m + 1) : ℤ) := by exact_mod_cast key
  linarith

