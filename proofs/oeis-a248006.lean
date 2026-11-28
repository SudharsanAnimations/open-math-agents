import OMAStatements.S_oeis_a248006
import Mathlib

/-! Proof for OEIS A248006: take `m = n`. From `φ(gcd(n, n)) φ(n n) = φ(n) φ(n) gcd(n, n)` we get
`φ(n²) = n φ(n)`, and `φ(n)` is even for `n > 2`, so `2n ∣ φ(n²)`.
Credit: Sudharsan Rajendiran -/

theorem OMA.solution : type_of% @OMA.S_oeis_a248006.main := by
  intro n hn
  refine ⟨n, by omega, le_refl n, ?_⟩
  have hpos : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
  have key : Nat.totient (n * n) = Nat.totient n * n := by
    have h := Nat.totient_gcd_mul_totient_mul n n
    rw [Nat.gcd_self] at h
    have : Nat.totient n * Nat.totient (n * n) = Nat.totient n * (Nat.totient n * n) := by
      rw [h]; ring
    exact Nat.eq_of_mul_eq_mul_left hpos this
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.totient_even hn)
  rw [key, ht]
  exact ⟨t, by ring⟩

