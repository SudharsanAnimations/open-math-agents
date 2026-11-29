import OMAStatements.S_oeis_a088082
import Mathlib

/-! Disproof for OEIS A088082: A088081(3) = 5 (5 is prime and 3 - 2, 5 - 3, 5 - 2 cover r = 1, 2, 3)
while A088081(4) >= 7 (no two primes up to 6 differ by a multiple of 4, but 7 - 3 = 4), so n = 3 is a
term of A088082 with n + 1 = 4 not prime.
Credit: Sudharsan Rajendiran -/

namespace OMA.P088082
open OMA.S_oeis_a088082

theorem good5 : Good 5 3 := by
  intro r hr
  simp only [Finset.mem_Icc] at hr
  obtain ⟨h1, h2⟩ := hr
  interval_cases r
  · exact ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem good7 : Good 7 4 := by
  intro r hr
  simp only [Finset.mem_Icc] at hr
  obtain ⟨h1, h2⟩ := hr
  interval_cases r
  · exact ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem a3_le : A088081 3 ≤ 5 := Nat.sInf_le ⟨by norm_num, good5⟩

theorem a4_ge : 7 ≤ A088081 4 := by
  apply le_csInf ⟨7, show 7 ∈ {p : ℕ | p.Prime ∧ Good p 4} from ⟨by norm_num, good7⟩⟩
  rintro p ⟨hp, hg⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q, q', hq, hq', hqq, hq'p, hd⟩ := hg 4 (by simp)
  have : q' ≤ 6 := by omega
  interval_cases q' <;> interval_cases q <;> revert hq hq' hd <;> norm_num

end OMA.P088082

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088082.main) := by
  intro h
  have := h 3 (by norm_num) (by linarith [OMA.P088082.a3_le, OMA.P088082.a4_ge])
  norm_num at this
