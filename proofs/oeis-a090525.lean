import OMAStatements.S_oeis_a090525
import Mathlib

/-! Proof for OEIS A090525: with `p` the least prime factor of `n`, `k = n^n / p` gives
`n^n / k = p`, which is prime, so the least admissible `k` exists and is nonzero.
Credit: Sudharsan Rajendiran -/

theorem OMA.solution : type_of% @OMA.S_oeis_a090525.main := by
  intro n hn
  classical
  have hp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hdvd : Nat.minFac n ∣ n ^ n := dvd_pow (Nat.minFac_dvd n) (by omega)
  have hne : n ^ n ≠ 0 := pow_ne_zero _ (by omega)
  have h : ∃ k : ℕ, (n ^ n / k).Prime := ⟨n ^ n / Nat.minFac n, by rw [Nat.div_div_self hdvd hne]; exact hp⟩
  unfold OMA.S_oeis_a090525.a
  rw [dif_pos h]
  intro h0
  have := Nat.find_spec h
  rw [h0, Nat.div_zero] at this
  exact Nat.not_prime_zero this

