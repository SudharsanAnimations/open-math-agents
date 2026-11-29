import OMAStatements.S_oeis_a260576
import Mathlib

/-! Proof for OEIS A260576: by induction on n, using the Chinese Remainder Theorem. If b n divides
k^2+1 and p = m^2+1 is the next prime of this form (distinct from, hence coprime to, the earlier
ones), choose k' with k' congruent to k mod b n and to m mod p; then b n * p divides k'^2+1. The
least such k then exists, so b n divides a n ^ 2 + 1 by Nat.sInf_mem.
Credit: Sudharsan Rajendiran -/

namespace OMA.P260576
open OMA.S_oeis_a260576

theorem exists_k : ∀ n : ℕ, (∀ i < n, IsP (Nat.nth IsP i)) → ∃ k : ℕ, b n ∣ k ^ 2 + 1 := by
  intro n
  induction n with
  | zero => intro _; exact ⟨0, by simp [b]⟩
  | succ n ih =>
    intro h
    obtain ⟨k, hk⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨hp, m, hm⟩ := h n (by omega)
    have hne : Nat.nth IsP n ≠ 0 := hp.ne_zero
    have hcop : Nat.Coprime (b n) (Nat.nth IsP n) := by
      unfold b
      apply Nat.Coprime.prod_left
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      have hlt : Nat.nth IsP i < Nat.nth IsP n :=
        Nat.nth_lt_nth' hi' (Nat.lt_card_toFinset_of_nth_ne_zero hne)
      exact (Nat.coprime_primes (h i (by omega)).1 hp).mpr hlt.ne
    obtain ⟨k', hk1, hk2⟩ := Nat.chineseRemainder hcop k m
    refine ⟨k', ?_⟩
    have e : b (n + 1) = b n * Nat.nth IsP n := by
      unfold b; rw [Finset.prod_range_succ]
    rw [e]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop
    · have h1 : k' ^ 2 + 1 ≡ k ^ 2 + 1 [MOD b n] := Nat.ModEq.add_right 1 (Nat.ModEq.pow 2 hk1)
      exact (Nat.ModEq.dvd_iff h1 dvd_rfl).mpr hk
    · have h2 : k' ^ 2 + 1 ≡ m ^ 2 + 1 [MOD Nat.nth IsP n] :=
        Nat.ModEq.add_right 1 (Nat.ModEq.pow 2 hk2)
      rw [Nat.ModEq.dvd_iff h2 dvd_rfl, ← hm]

end OMA.P260576

theorem OMA.solution : type_of% @OMA.S_oeis_a260576.main := by
  intro n h
  obtain ⟨k, hk⟩ := OMA.P260576.exists_k n h
  exact Nat.sInf_mem (s := {k : ℕ | OMA.S_oeis_a260576.b n ∣ k ^ 2 + 1}) ⟨k, hk⟩
