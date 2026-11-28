import OMAStatements.S_oeis_a076771
import Mathlib

/-! Proof for OEIS A076771: take a prime `p > N + 2`; if `2p = a + b` with `g = gcd a b ≠ 1`, then `g` is odd and divides
`2p`, so `g = p`, forcing `a = b = p`, which is prime.
Credit: Sudharsan Rajendiran -/

theorem OMA.solution : type_of% @OMA.S_oeis_a076771.main := by
  rintro ⟨N, hN⟩
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 3)
  obtain ⟨a, b, ⟨ha, ha1, hap⟩, ⟨hb, hb1, -⟩, hab, hg⟩ :=
    hN (2 * p) (by omega) (even_two_mul p)
  set g := Nat.gcd a b with hgdef
  have hgo : Odd g := Odd.of_dvd_nat ha (Nat.gcd_dvd_left a b)
  have hg2p : g ∣ 2 * p := hab ▸ Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have hcop : Nat.Coprime g 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by have := Nat.odd_iff.mp hgo; omega)).symm
  have hgp : g ∣ p := hcop.dvd_of_dvd_mul_left hg2p
  have hgeq : g = p := ((Nat.dvd_prime hp).1 hgp).resolve_left hg
  obtain ⟨i, hi⟩ : p ∣ a := hgeq ▸ Nat.gcd_dvd_left a b
  obtain ⟨j, hj⟩ : p ∣ b := hgeq ▸ Nat.gcd_dvd_right a b
  have hp2 := hp.two_le
  have hi1 : 1 ≤ i := by rcases Nat.eq_zero_or_pos i with h | h <;> [simp [h] at hi; exact h] <;> omega
  have hj1 : 1 ≤ j := by rcases Nat.eq_zero_or_pos j with h | h <;> [simp [h] at hj; exact h] <;> omega
  have hij : i + j = 2 := by
    have : p * (i + j) = p * 2 := by rw [mul_add, ← hi, ← hj]; omega
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have : i = 1 := by omega
  exact hap (by rw [hi, this, mul_one]; exact hp)
