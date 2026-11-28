import OMAStatements.S_oeis_a155151
import Mathlib

/-! Proof for OEIS A155151: `T(n, k) = 2^p` gives `2^p - 1 = (2n + 1)(2k + 1)` with both factors at
least `3`, so `2^p - 1` is not prime.
Credit: Sudharsan Rajendiran -/

theorem OMA.solution : type_of% @OMA.S_oeis_a155151.main := by
  intro p _ n k hk hkn hT
  have h : 2 ^ p - 1 = (2 * n + 1) * (2 * k + 1) := by
    unfold OMA.S_oeis_a155151.T at hT; rw [← hT]; ring_nf; omega
  rw [h]
  exact Nat.not_prime_mul (by omega) (by omega)

