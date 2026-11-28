import OMAStatements.S_oeis_a090523
import Mathlib

/-! Proof for OEIS A090523: for `n = 3` take `p = 3`; for `n ≥ 4` write `n! = 4m` and take a Bertrand prime `m < p ≤ 2m`,
so `⌊4m/p⌋ ∈ {2, 3}`.
Credit: @SudharsanAnimations -/

theorem OMA.solution : type_of% @OMA.S_oeis_a090523.main := by
  intro n hn
  rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | h4
  · exact ⟨3, by norm_num, by decide⟩
  · have h4d : 4 ∣ n.factorial := Nat.dvd_factorial (by norm_num) h4
    obtain ⟨m, hm⟩ := h4d
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exact absurd (hm.trans (by rw [h])) (Nat.factorial_ne_zero n)
      · exact h
    obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    refine ⟨p, hp, ?_⟩
    rw [hm]
    have hpos : 0 < p := hp.pos
    have hlo : 2 ≤ 4 * m / p := (Nat.le_div_iff_mul_le hpos).2 (by omega)
    have hhi : 4 * m / p < 4 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
    interval_cases h : 4 * m / p <;> norm_num
