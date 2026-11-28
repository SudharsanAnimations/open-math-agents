import OMAStatements.S_oeis_a004125
import Mathlib

/-! Proof for OEIS A004125, following Sela Fried's argument: for `1 ≤ k ≤ m`,
`(m + 1) mod k = (m mod k) + 1 - [k ∣ m + 1] k`, so `a(m + 1) = a(m) + m - ∑ proper divisors of
`m + 1`, and `m + 1` is perfect iff that sum is `m + 1`, i.e. iff `a(m + 1) = a(m) - 1`.
Credit: Sudharsan Rajendiran -/

namespace OMA.P004125
open OMA.S_oeis_a004125

lemma mod_succ (m k : ℕ) (hk : 1 ≤ k) :
    (((m + 1) % k : ℕ) : ℤ) = (m % k : ℕ) + 1 - (if k ∣ m + 1 then (k : ℤ) else 0) := by
  have hr := Nat.mod_lt m (by omega : 0 < k)
  have hsum : (m + 1) % k = (m % k + 1) % k := by
    rw [Nat.add_mod]
    rcases Nat.lt_or_ge 1 k with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have : k = 1 := by omega
      subst this; simp [Nat.mod_one]
  by_cases hd : k ∣ m + 1
  · have h0 : (m + 1) % k = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [hsum] at h0
    have : m % k + 1 = k := by
      rcases Nat.lt_or_ge (m % k + 1) k with h | h
      · rw [Nat.mod_eq_of_lt h] at h0; omega
      · omega
    rw [if_pos hd, hsum, this, Nat.mod_self]
    have hc := congrArg (Nat.cast : ℕ → ℤ) this
    push_cast at hc ⊢
    linarith
  · rw [if_neg hd]
    have hne : (m % k + 1) % k ≠ 0 := by
      rw [← hsum]; intro h; exact hd (Nat.dvd_of_mod_eq_zero h)
    have hlt : m % k + 1 < k := by
      rcases Nat.lt_or_ge (m % k + 1) k with h | h
      · exact h
      · exfalso; apply hne; have : m % k + 1 = k := by omega
        rw [this, Nat.mod_self]
    rw [hsum, Nat.mod_eq_of_lt hlt]; push_cast; ring

lemma step (m : ℕ) :
    (a (m + 1) : ℤ) = a m + m - ∑ d ∈ (m + 1).properDivisors, (d : ℤ) := by
  unfold a
  rw [Finset.sum_Icc_succ_top (by omega), Nat.mod_self, add_zero, Nat.cast_sum, Nat.cast_sum]
  rw [Finset.sum_congr rfl (fun k hk => mod_succ m k (Finset.mem_Icc.mp hk).1)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcard : ∑ x ∈ Finset.Icc 1 m, (1 : ℤ) = m := by simp
  have hdiv : ∑ x ∈ Finset.Icc 1 m, (if x ∣ m + 1 then (x : ℤ) else 0)
      = ∑ d ∈ (m + 1).properDivisors, (d : ℤ) := by
    rw [← Finset.sum_filter, Nat.properDivisors]
    congr 1
  rw [hcard, hdiv]

end OMA.P004125

theorem OMA.solution : type_of% @OMA.S_oeis_a004125.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, OMA.P004125.step m, Nat.Perfect]
  have hs : (∑ d ∈ (m + 1).properDivisors, (d : ℤ)) = ((∑ d ∈ (m + 1).properDivisors, d : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hs]
  constructor
  · rintro ⟨h, -⟩; rw [h]; push_cast; ring
  · intro h
    refine ⟨?_, by omega⟩
    have : ((∑ d ∈ (m + 1).properDivisors, d : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this

