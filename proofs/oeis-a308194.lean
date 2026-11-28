import OMAStatements.S_oeis_a308194
import Mathlib

/-! Proof for OEIS A308194: every value `b + d` with `b · d ≥ 5` is at least 5; a composite `n = p q` (`p = minFac n`) has
`f n ≤ p + q < p q`; a prime `p > 5` maps to `p + 1`, then to at most `2 + (p + 1)/2 < p`.
Strong induction finishes.
Credit: Sudharsan Rajendiran -/

namespace OMA.P308194
open OMA.S_oeis_a308194

lemma f_le {n b : ℕ} (h : b ∣ n) : f n ≤ b + n / b := Nat.sInf_le ⟨b, h, rfl⟩

lemma f_mem (n : ℕ) : ∃ b, b ∣ n ∧ f n = b + n / b := by
  obtain ⟨b, hb, he⟩ := Nat.sInf_mem (s := (fun b => b + n / b) '' {b | b ∣ n}) ⟨_, 1, one_dvd n, rfl⟩
  exact ⟨b, hb, he.symm⟩

lemma f_ge {n : ℕ} (h5 : 5 ≤ n) : 5 ≤ f n := by
  obtain ⟨b, ⟨d, rfl⟩, he⟩ := f_mem n
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h5)
  rw [he, Nat.mul_div_cancel_left _ hb]
  by_contra hc
  have hb4 : b ≤ 4 := by omega
  have hd4 : d ≤ 4 := by omega
  interval_cases b <;> interval_cases d <;> omega

lemma f_prime {p : ℕ} (hp : p.Prime) : f p = p + 1 := by
  apply le_antisymm
  · have := f_le (one_dvd p); simpa [add_comm] using this
  · obtain ⟨b, hb, he⟩ := f_mem p
    rcases (Nat.dvd_prime hp).1 hb with rfl | rfl
    · simp [he, add_comm]
    · rw [he, Nat.div_self hp.pos]

lemma step {n : ℕ} (h : 5 < n) : ∃ m j : ℕ, 5 ≤ m ∧ m < n ∧ f^[j] n = m := by
  by_cases hn : n.Prime
  · have hodd : n % 2 = 1 := by
      by_contra hc
      rcases hn.eq_one_or_self_of_dvd 2 (by omega) with h2 | h2 <;> omega
    have hle : f (n + 1) ≤ 2 + (n + 1) / 2 := f_le (by omega)
    refine ⟨f (n + 1), 2, f_ge (by omega), by omega, ?_⟩
    show f (f n) = _
    rw [f_prime hn]
  · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hp2 := hp.two_le
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hn
    have hpq : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hle := f_le (Nat.minFac_dvd n)
    set p := n.minFac
    set q := n / p
    have hpq' : p ≤ q := by nlinarith
    have hq3 : 3 ≤ q := by
      by_contra hc
      have : q ≤ 2 := by omega
      nlinarith
    refine ⟨f n, 1, f_ge h.le, by nlinarith, rfl⟩

end OMA.P308194

theorem OMA.solution : type_of% @OMA.S_oeis_a308194.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h5
    rcases h5.eq_or_lt with h | h
    · exact ⟨0, by simp [← h]⟩
    · obtain ⟨m, j, hm5, hmn, hj⟩ := OMA.P308194.step h
      obtain ⟨k, hk⟩ := ih m hmn hm5
      exact ⟨k + j, by rw [Function.iterate_add_apply, hj, hk]⟩
