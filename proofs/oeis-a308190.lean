import OMAStatements.S_oeis_a308190
import Mathlib

/-! Proof for OEIS A308190: for composite `n = p q` (`p = minFac n ≤ q`) with `n > 5`,
`5 ≤ p + q < p q`; a prime `n > 5` goes to the even number `n + 1`, then to `(n + 1)/2 + 2`,
which lies in `[5, n)`. Strong induction finishes.
Credit: Sudharsan Rajendiran -/

namespace OMA.P308190
open OMA.S_oeis_a308190

lemma f_prime {p : ℕ} (hp : p.Prime) : f p = p + 1 := by
  unfold f
  rw [if_neg hp.one_lt.ne', hp.minFac_eq, Nat.div_self hp.pos]
  ring

lemma f_comp {n : ℕ} (h5 : 5 ≤ n) (hn : ¬ n.Prime) : 5 ≤ f n ∧ (5 < n → f n < n) := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hp2 := hp.two_le
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hn
  have hpq : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hf : f n = n / n.minFac + n.minFac := by unfold f; rw [if_neg (by omega)]
  rw [hf]
  set p := n.minFac
  set q := n / p
  have hle : p ≤ q := by nlinarith
  refine ⟨by nlinarith, fun h => ?_⟩
  have hq3 : 3 ≤ q := by
    by_contra hc
    have : q ≤ 2 := by omega
    nlinarith
  nlinarith

lemma step {n : ℕ} (h : 5 < n) : ∃ m j : ℕ, 5 ≤ m ∧ m < n ∧ f^[j] n = m := by
  by_cases hn : n.Prime
  · have hodd : n % 2 = 1 := by
      by_contra hc
      rcases hn.eq_one_or_self_of_dvd 2 (by omega) with h2 | h2 <;> omega
    have h2 : (n + 1).minFac = 2 := Nat.minFac_eq_two_iff _ |>.mpr (by omega)
    have hf : f (n + 1) = (n + 1) / 2 + 2 := by
      unfold f; rw [if_neg (by omega), h2]
    refine ⟨(n + 1) / 2 + 2, 2, by omega, by omega, ?_⟩
    show f (f n) = _
    rw [f_prime hn, hf]
  · exact ⟨f n, 1, (f_comp h.le hn).1, (f_comp h.le hn).2 h, rfl⟩

end OMA.P308190

theorem OMA.solution : type_of% @OMA.S_oeis_a308190.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h5
    rcases h5.eq_or_lt with h | h
    · exact ⟨0, by simp [← h]⟩
    · obtain ⟨m, j, hm5, hmn, hj⟩ := OMA.P308190.step h
      obtain ⟨k, hk⟩ := ih m hmn hm5
      exact ⟨k + j, by rw [Function.iterate_add_apply, hj, hk]⟩

