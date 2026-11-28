import OMAStatements.S_oeis_a055008
import Mathlib

/-! Proof for OEIS A055008: by induction over prime powers and coprime products, if `σ(n)` is odd
then `n = 2^e m²` (for an odd prime `p`, `σ(p^a) ≡ a + 1 (mod 2)`). For `k ≥ 3`, `φ(k)` is even, so
`gcd(φ(k), σ(k)) = 1` forces `σ(k)` odd; then `k` is a square or twice a square according to the
parity of `e`. The cases `k = 1, 2` are checked directly.
Credit: Sudharsan Rajendiran -/

namespace OMA.P055008
open ArithmeticFunction

lemma geom_mod_two (p : ℕ) (hp : Odd p) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), p ^ i) % 2 = (k + 1) % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have : p ^ (k + 1) % 2 = 1 := Nat.odd_iff.mp (hp.pow)
    rw [this]; omega

lemma odd_sigma_pow (p k : ℕ) (hp : p.Prime) (hodd : Odd p) (h : Odd (ArithmeticFunction.sigma 1 (p ^ k))) : Even k := by
  rw [sigma_one_apply_prime_pow hp] at h
  have := geom_mod_two p hodd k
  rw [Nat.odd_iff] at h
  rw [Nat.even_iff]; omega

/-- If `σ(n)` is odd then `n = 2^e m²`. -/
lemma shape : ∀ n : ℕ, Odd (ArithmeticFunction.sigma 1 n) → ∃ e m : ℕ, n = 2 ^ e * m ^ 2 := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro h
    rcases hp.eq_two_or_odd' with rfl | hodd
    · exact ⟨k, 1, by ring⟩
    · obtain ⟨j, hj⟩ := odd_sigma_pow p k hp hodd h
      exact ⟨0, p ^ j, by rw [hj]; ring⟩
  | zero => intro h; simp at h
  | one => intro _; exact ⟨0, 1, by ring⟩
  | coprime a b ha hb hab iha ihb =>
    intro h
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at h
    obtain ⟨e1, m1, rfl⟩ := iha h.1
    obtain ⟨e2, m2, rfl⟩ := ihb h.2
    exact ⟨e1 + e2, m1 * m2, by ring⟩

end OMA.P055008

theorem OMA.solution : type_of% @OMA.S_oeis_a055008.main := by
  intro k hk
  rcases Nat.lt_or_ge k 3 with hlt | hge
  · interval_cases k
    · simp at hk
    · left; exact ⟨1, rfl⟩
    · right; exact ⟨1, rfl⟩
  · have hev : Even k.totient := Nat.totient_even (by omega)
    have hodd : Odd (ArithmeticFunction.sigma 1 k) := by
      rcases Nat.even_or_odd (ArithmeticFunction.sigma 1 k) with he | ho
      · exfalso
        have h2 : 2 ∣ Nat.gcd k.totient (ArithmeticFunction.sigma 1 k) :=
          Nat.dvd_gcd (even_iff_two_dvd.mp hev) (even_iff_two_dvd.mp he)
        rw [hk] at h2; omega
      · exact ho
    obtain ⟨e, m, rfl⟩ := OMA.P055008.shape _ hodd
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := Nat.even_or_odd e
    · left; exact ⟨2 ^ j * m, by rw [hj]; ring⟩
    · right; exact ⟨2 ^ j * m, by rw [hj]; ring⟩

