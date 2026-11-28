import OMAStatements.S_oeis_a239050
import Mathlib

/-! Proof for OEIS A239050: if `3 ∤ n`, multiplicativity and `σ(3) = 4` give `σ(3n) = 4 σ(n)`. If `3 ∣ n`, write `n = 3^e m`
with `e ≥ 1`, `3 ∤ m`; then `σ(3^(e+1)) = 3 σ(3^e) + 1`, so `σ(3n) = 4 σ(n)` would force
`σ(3^e) = 1`, while `σ(3^e) ≥ 4`.
Credit: Sudharsan Rajendiran -/

namespace OMA.P239050
open ArithmeticFunction

lemma sigma_pow3 (k : ℕ) : sigma 1 (3 ^ (k + 1)) = 3 * sigma 1 (3 ^ k) + 1 := by
  rw [sigma_one_apply_prime_pow (by norm_num), sigma_one_apply_prime_pow (by norm_num),
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm]

lemma sigma_three : sigma 1 3 = 4 := by
  have := sigma_pow3 0; simpa using this

end OMA.P239050

theorem OMA.solution : type_of% @OMA.S_oeis_a239050.main := by
  intro n hn
  open ArithmeticFunction in
  unfold OMA.S_oeis_a239050.a
  constructor
  · intro h h3
    obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 3 (by norm_num)
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have he : e ≠ 0 := by
      rintro rfl; simp at h3; exact hm h3
    have hcop : ∀ j, Nat.Coprime (3 ^ j) m := fun j =>
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm)
    rw [show 3 * (3 ^ e * m) = 3 ^ (e + 1) * m by ring,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop _),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop _),
      OMA.P239050.sigma_pow3] at h
    have hsm : 0 < ArithmeticFunction.sigma 1 m := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd) ⟨1, by simp [hm0]⟩
    have hse : 4 ≤ ArithmeticFunction.sigma 1 (3 ^ e) := by
      obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
      rw [OMA.P239050.sigma_pow3]
      have : 1 ≤ ArithmeticFunction.sigma 1 (3 ^ j) := by
        rw [ArithmeticFunction.sigma_one_apply]
        exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd) ⟨1, by simp⟩
      omega
    have : 4 * ArithmeticFunction.sigma 1 (3 ^ e) = 3 * ArithmeticFunction.sigma 1 (3 ^ e) + 1 := by
      rw [← mul_assoc] at h
      exact Nat.eq_of_mul_eq_mul_right hsm h
    omega
  · intro h3
    have hcop : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h3
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, OMA.P239050.sigma_three]
