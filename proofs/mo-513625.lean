import OMAStatements.S_mo_513625
import Mathlib

/-! Proof for MathOverflow 513625: with `n = 2m + 1`, the identities
`3 k1 - 2 = (6x - 1)(6y - 1)`, `3 k2 - 2 = (6x + 1)(6y + 1)`, `3 k3 + 2 = (6x - 1)(6y + 1)` and
`3 k4 + 2 = (6x + 1)(6y - 1)` show that each form makes `3n - 2` or `3n + 2` composite. Conversely,
a nontrivial factorisation `D E` of `3n - 2 = 6m + 1` (resp. `3n + 2 = 6m + 5`) has `D, E ≡ ±1 (mod 6)`
with equal (resp. opposite) signs, which writes `n` in the form `k1`, `k2` (resp. `k3`, `k4`).
Credit: Sudharsan Rajendiran -/

namespace OMA.P_mo513625
open OMA.S_mo_513625

lemma not_prime_of (p : ℕ) (a b : ℤ) (ha : 5 ≤ a) (hb : 5 ≤ b) (h : (p : ℤ) = a * b) :
    ¬ p.Prime := by
  lift a to ℕ using (by omega)
  lift b to ℕ using (by omega)
  have h' : p = a * b := by exact_mod_cast h
  subst h'
  rw [Nat.prime_mul_iff]
  omega

lemma split (N : ℕ) (hN : 2 ≤ N) (hp : ¬ N.Prime) :
    ∃ D E : ℤ, 2 ≤ D ∧ 2 ≤ E ∧ (N : ℤ) = D * E := by
  obtain ⟨d, hd, hd2, hdN⟩ := Nat.exists_dvd_of_not_prime2 hN hp
  obtain ⟨e, rfl⟩ := hd
  refine ⟨d, e, by exact_mod_cast hd2, ?_, by push_cast; ring⟩
  have : 2 ≤ e := by
    by_contra hc
    interval_cases e <;> omega
  exact_mod_cast this

lemma minus_case (m : ℕ) (hm : 1 ≤ m) (hc : ¬ (3 * (2 * m + 1) - 2).Prime) :
    IsForm (2 * m + 1) := by
  obtain ⟨D, E, hD, hE, hDE⟩ := split _ (by omega) hc
  push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * (2 * m + 1))] at hDE
  have hmod : (D % 6) * (E % 6) % 6 = 1 := by rw [← Int.mul_emod, ← hDE]; omega
  have hr0 : 0 ≤ D % 6 := by omega
  have hr1 : D % 6 < 6 := by omega
  have hs0 : 0 ≤ E % 6 := by omega
  have hs1 : E % 6 < 6 := by omega
  have hDd : D = 6 * (D / 6) + D % 6 := by omega
  have hEd : E = 6 * (E / 6) + E % 6 := by omega
  generalize D % 6 = r at *
  generalize E % 6 = s at *
  generalize D / 6 = q at *
  generalize E / 6 = t at *
  subst hDd hEd
  interval_cases r <;> interval_cases s <;> simp at hmod
  · refine ⟨q, t, by omega, by omega, Or.inr (Or.inl ?_)⟩
    push_cast; linarith
  · refine ⟨q + 1, t + 1, by omega, by omega, Or.inl ?_⟩
    push_cast; linarith

lemma plus_case (m : ℕ) (hc : ¬ (3 * (2 * m + 1) + 2).Prime) :
    IsForm (2 * m + 1) := by
  obtain ⟨D, E, hD, hE, hDE⟩ := split _ (by omega) hc
  push_cast at hDE
  have hmod : (D % 6) * (E % 6) % 6 = 5 := by rw [← Int.mul_emod, ← hDE]; omega
  have hr0 : 0 ≤ D % 6 := by omega
  have hr1 : D % 6 < 6 := by omega
  have hs0 : 0 ≤ E % 6 := by omega
  have hs1 : E % 6 < 6 := by omega
  have hDd : D = 6 * (D / 6) + D % 6 := by omega
  have hEd : E = 6 * (E / 6) + E % 6 := by omega
  generalize D % 6 = r at *
  generalize E % 6 = s at *
  generalize D / 6 = q at *
  generalize E / 6 = t at *
  subst hDd hEd
  interval_cases r <;> interval_cases s <;> simp at hmod
  · refine ⟨q, t + 1, by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
    push_cast; linarith
  · refine ⟨q + 1, t, by omega, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
    push_cast; linarith

theorem main' : ∀ n : ℕ, Odd n → 3 ≤ n →
    ((3 * n - 2).Prime ∧ (3 * n + 2).Prime ↔ ¬ IsForm n) := by
  intro n hodd h3
  obtain ⟨m, rfl⟩ := hodd
  have hsub : (((3 * (2 * m + 1) - 2 : ℕ)) : ℤ) = 6 * (m : ℤ) + 1 := by
    push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * (2 * m + 1))]; ring
  constructor
  · rintro ⟨hp1, hp2⟩ ⟨x, y, hx, hy, h | h | h | h⟩ <;> push_cast at h
    · exact not_prime_of _ (6 * x - 1) (6 * y - 1) (by omega) (by omega)
        (by rw [hsub]; linear_combination 3 * h) hp1
    · exact not_prime_of _ (6 * x + 1) (6 * y + 1) (by omega) (by omega)
        (by rw [hsub]; linear_combination 3 * h) hp1
    · exact not_prime_of _ (6 * x - 1) (6 * y + 1) (by omega) (by omega)
        (by push_cast; linear_combination 3 * h) hp2
    · exact not_prime_of _ (6 * x + 1) (6 * y - 1) (by omega) (by omega)
        (by push_cast; linear_combination 3 * h) hp2
  · intro hnf
    by_contra hc
    apply hnf
    rcases not_and_or.mp hc with hc | hc
    · exact minus_case m (by omega) hc
    · exact plus_case m hc

end OMA.P_mo513625

theorem OMA.solution : type_of% @OMA.S_mo_513625.main := OMA.P_mo513625.main'
