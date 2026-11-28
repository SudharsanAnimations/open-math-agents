import OMAStatements.S_oeis_a356492
import Mathlib

/-! Proof for OEIS A356492. The values for `n ≤ 4` are computed directly (`1, 2, 5, 51, 264`). For
`n ≥ 5`, rows `1, 2, 3` (0-based) contain only odd primes; subtracting row `1` from rows `2` and `3`
leaves the determinant unchanged and makes those two rows even, so `4 ∣ a(n)`, and an integer
divisible by `4` is not prime. (This also handles the possibility `a(n) = ±2`, which evenness alone
does not exclude.)
Credit: Sudharsan Rajendiran -/

namespace OMA.P356492
open Matrix

lemma det_half {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (i : n)
    (h : ∀ j, 2 ∣ A i j) : A.det = 2 * (A.updateRow i (fun j => A i j / 2)).det := by
  have hA : A = A.updateRow i ((2 : ℤ) • fun j => A i j / 2) := by
    ext r c
    by_cases hr : r = i
    · subst hr; simp [Int.mul_ediv_cancel' (h c)]
    · simp [hr]
  conv_lhs => rw [hA]
  rw [det_updateRow_smul]

lemma four_dvd_det {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (i0 i1 i2 : n)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (ho : ∀ i ∈ ({i0, i1, i2} : Finset n), ∀ j, Odd (A i j)) : 4 ∣ A.det := by
  have o0 := ho i0 (by simp); have o1 := ho i1 (by simp); have o2 := ho i2 (by simp)
  set A1 := A.updateRow i1 (A i1 + (-1 : ℤ) • A i0) with hA1
  have d1 : A1.det = A.det := det_updateRow_add_smul_self A h01.symm (-1)
  set A2 := A1.updateRow i2 (A1 i2 + (-1 : ℤ) • A1 i0) with hA2
  have d2 : A2.det = A1.det := det_updateRow_add_smul_self A1 h02.symm (-1)
  have r1 : ∀ j, 2 ∣ A2 i1 j := by
    intro j
    simp only [hA2, hA1, updateRow_apply, if_neg h12, if_pos rfl, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [← even_iff_two_dvd]
    have := (o1 j).sub_odd (o0 j); simpa [sub_eq_add_neg] using this
  have r2 : ∀ j, 2 ∣ A2 i2 j := by
    intro j
    simp only [hA2, hA1, updateRow_apply, if_pos rfl, if_neg h12.symm, if_neg h02, if_neg h01,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← even_iff_two_dvd]
    have := (o2 j).sub_odd (o0 j); simpa [sub_eq_add_neg] using this
  have e1 := det_half A2 i1 r1
  set B := A2.updateRow i1 (fun j => A2 i1 j / 2)
  have rB : ∀ j, 2 ∣ B i2 j := by intro j; simp only [B, updateRow_apply, if_neg h12.symm]; exact r2 j
  have e2 := det_half B i2 rB
  rw [← d1, ← d2, e1, e2]
  exact ⟨_, by ring⟩

end OMA.P356492

namespace OMA.P356492
open OMA.S_oeis_a356492

lemma nth_odd (k : ℕ) (hk : 1 ≤ k) : Odd (Nat.nth Nat.Prime k) := by
  have hp : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k
  apply hp.odd_of_ne_two
  have := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < k by omega)
  rw [Nat.nth_prime_zero_eq_two] at this
  exact (Nat.ne_of_lt this).symm

lemma not_prime_of_four_dvd (z : ℤ) (h : 4 ∣ z) : ¬ Prime z := by
  intro hp
  rw [Int.prime_iff_natAbs_prime] at hp
  have h4 : 4 ∣ z.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h; simpa using this
  have h2 : 2 ∣ z.natAbs := (by norm_num : (2:ℕ) ∣ 4).trans h4
  rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h
  · omega
  · rw [← h] at h4; omega

lemma big (n : ℕ) (hn : 5 ≤ n) : 4 ∣ a n := by
  unfold a
  have hodd : ∀ i : Fin n, 1 ≤ (i : ℕ) → (i : ℕ) ≤ n - 2 → ∀ j, Odd ((M n) i j) := by
    intro i h1 h2 j
    simp only [M, Matrix.of_apply]
    have hd : Nat.dist i j ≤ n - 2 := by
      have := j.isLt
      unfold Nat.dist; omega
    have := nth_odd (n - 1 - Nat.dist i j) (by omega)
    exact_mod_cast this
  refine four_dvd_det (M n) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) ?_
  intro i hi j
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> exact hodd _ (by simp) (by simp; omega) j

end OMA.P356492

open OMA.S_oeis_a356492 in
theorem OMA.solution : type_of% @OMA.S_oeis_a356492.main := by
  intro n
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n
    · simp only [a, Matrix.det_isEmpty]
      simp [not_prime_one]
    · simp only [a, M, Matrix.det_unique, Matrix.of_apply, true_or, iff_true]
      simp [Nat.dist, Nat.nth_prime_zero_eq_two, Int.prime_two]
      norm_num
    · simp only [a, M, Matrix.det_fin_two_of, Matrix.det_fin_two, Matrix.of_apply]
      simp [Nat.dist, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
      norm_num
    · simp only [a, M, Matrix.det_fin_three, Matrix.of_apply]
      simp [Nat.dist, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
      norm_num
    · have hM : M 4 = !![7, 5, 3, 2; 5, 7, 5, 3; 3, 5, 7, 5; 2, 3, 5, 7] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [M, Nat.dist, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
            Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
      have hd : a 4 = 264 := by
        unfold a; rw [hM, Matrix.det_succ_row_zero]
        simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
      rw [hd]
      simp only [show (4:ℕ) = 1 ↔ False by decide, show (4:ℕ) = 2 ↔ False by decide, or_self,
        iff_false]
      rw [Int.prime_iff_natAbs_prime]; norm_num
  · constructor
    · intro hp; exact absurd hp (OMA.P356492.not_prime_of_four_dvd _ (OMA.P356492.big n h))
    · rintro (rfl | rfl) <;> omega

