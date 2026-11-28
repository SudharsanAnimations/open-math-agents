import OMAStatements.S_oeis_a211439
import Mathlib

/-! Proof for OEIS A211439: a triple is determined by `(x, y)` with `|3(x + y)| ≤ n`; grouping by `s = x + y` with `|s| ≤ q = ⌊n/3⌋`
gives `2n + 1 - |s|` pairs each, so `a(n) = (2q + 1)(2n + 1) - q(q + 1)`, and the recurrence follows
by cases on `n mod 3`.
Credit: Sudharsan Rajendiran -/

namespace OMA.P211439
open OMA.S_oeis_a211439

/-- `{-n, …, n}`. -/
noncomputable def B (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) n

/-- pairs `(x, y)` with `|3 (x + y)| ≤ n`. -/
noncomputable def P (n : ℕ) : Finset (ℤ × ℤ) :=
  (B n ×ˢ B n).filter (fun p => -(n : ℤ) ≤ 3 * (p.1 + p.2) ∧ 3 * (p.1 + p.2) ≤ n)

lemma a_eq_P (n : ℕ) : a n = (P n).card := by
  unfold a P
  apply Finset.card_nbij' (fun t => (t.2.1, t.2.2)) (fun p => (-3 * (p.1 + p.2), p.1, p.2))
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, B, Finset.mem_Icc] at ht ⊢
    omega
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, B, Finset.mem_Icc] at hp ⊢
    omega
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, B, Finset.mem_Icc] at ht
    ext <;> simp <;> omega
  · intro p _; rfl

lemma fiber_card (n : ℕ) (s : ℤ) (hs : |s| ≤ n) :
    (((B n ×ˢ B n).filter (fun p : ℤ × ℤ => p.1 + p.2 = s)).card : ℤ) = 2 * n + 1 - |s| := by
  have h1 : ((B n ×ˢ B n).filter (fun p : ℤ × ℤ => p.1 + p.2 = s)).card =
      ((B n).filter (fun x => -(n : ℤ) ≤ s - x ∧ s - x ≤ n)).card := by
    apply Finset.card_nbij' (fun p => p.1) (fun x => (x, s - x))
    · intro p hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, B, Finset.mem_Icc] at hp ⊢
      omega
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, B, Finset.mem_Icc] at hx ⊢
      omega
    · intro p hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, B, Finset.mem_Icc] at hp
      ext <;> simp <;> omega
    · intro x _; rfl
  rw [h1]
  rcases le_or_gt 0 s with h | h
  · have : (B n).filter (fun x => -(n : ℤ) ≤ s - x ∧ s - x ≤ n) = Finset.Icc (s - n) n := by
      ext x; simp only [B, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Int.card_Icc, abs_of_nonneg h]
    rw [abs_of_nonneg h] at hs
    omega
  · have : (B n).filter (fun x => -(n : ℤ) ≤ s - x ∧ s - x ≤ n) = Finset.Icc (-(n : ℤ)) (s + n) := by
      ext x; simp only [B, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Int.card_Icc, abs_of_neg h]
    rw [abs_of_neg h] at hs
    omega

lemma sum_abs (n : ℤ) (Q : ℕ) :
    ∑ s ∈ Finset.Icc (-(Q : ℤ)) Q, (2 * n + 1 - |s|) = (2 * Q + 1) * (2 * n + 1) - Q * (Q + 1) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have e : Finset.Icc (-((Q + 1 : ℕ) : ℤ)) ((Q + 1 : ℕ) : ℤ) =
        insert (-((Q : ℤ) + 1)) (insert ((Q : ℤ) + 1) (Finset.Icc (-(Q : ℤ)) Q)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    rw [abs_of_neg (by omega), abs_of_pos (by omega)]
    push_cast; ring

lemma closed (n : ℕ) : (a n : ℤ) = (2 * ((n / 3 : ℕ) : ℤ) + 1) * (2 * n + 1) -
    ((n / 3 : ℕ) : ℤ) * ((n / 3 : ℕ) + 1) := by
  rw [a_eq_P]
  have hP : (P n).card = ∑ s ∈ Finset.Icc (-((n / 3 : ℕ) : ℤ)) ((n / 3 : ℕ) : ℤ),
      ((B n ×ˢ B n).filter (fun p : ℤ × ℤ => p.1 + p.2 = s)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.1 + p.2)
      (t := Finset.Icc (-((n / 3 : ℕ) : ℤ)) ((n / 3 : ℕ) : ℤ))]
    · apply Finset.sum_congr rfl
      intro s hs
      congr 1
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product] at hs ⊢
      constructor
      · rintro ⟨⟨hp, -⟩, rfl⟩; exact ⟨hp, rfl⟩
      · rintro ⟨hp, rfl⟩
        refine ⟨⟨hp, ?_⟩, rfl⟩
        omega
    · intro p hp
      simp only [Finset.mem_coe, P, Finset.mem_filter] at hp
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
  rw [hP]; push_cast
  rw [Finset.sum_congr rfl (fun s hs => fiber_card n s (by
    simp only [Finset.mem_Icc] at hs; rw [abs_le]; omega))]
  exact sum_abs n (n / 3)

lemma rec (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = a (n - 1) + 2 * a (n - 3) - 2 * a (n - 4) - a (n - 6) + a (n - 7) := by
  simp only [OMA.P211439.closed]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  simp only [show k + 7 - 1 = k + 6 by omega, show k + 7 - 3 = k + 4 by omega,
    show k + 7 - 4 = k + 3 by omega, show k + 7 - 6 = k + 1 by omega, Nat.add_sub_cancel]
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  set m := k / 3 with hm
  rcases hr with h | h | h
  · rw [show (k + 7) / 3 = m + 2 by omega, show (k + 6) / 3 = m + 2 by omega,
      show (k + 4) / 3 = m + 1 by omega, show (k + 3) / 3 = m + 1 by omega,
      show (k + 1) / 3 = m by omega,
      show k = 3 * m by omega]
    push_cast; ring
  · rw [show (k + 7) / 3 = m + 2 by omega, show (k + 6) / 3 = m + 2 by omega,
      show (k + 4) / 3 = m + 1 by omega, show (k + 3) / 3 = m + 1 by omega,
      show (k + 1) / 3 = m by omega,
      show k = 3 * m + 1 by omega]
    push_cast; ring
  · rw [show (k + 7) / 3 = m + 3 by omega, show (k + 6) / 3 = m + 2 by omega,
      show (k + 4) / 3 = m + 2 by omega, show (k + 3) / 3 = m + 1 by omega,
      show (k + 1) / 3 = m + 1 by omega,
      show k = 3 * m + 2 by omega]
    push_cast; ring

open PowerSeries in
lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) *
    ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 2 : PowerSeries ℤ) =
    1 + 2 * X + 2 * X ^ 2 + 12 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 := by
  ext m
  have hX : ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 2 : PowerSeries ℤ) = C (1 : ℤ) * X ^ 0 +
      C (-1 : ℤ) * X ^ 1 + C (-2 : ℤ) * X ^ 3 + C (2 : ℤ) * X ^ 4 + C (1 : ℤ) * X ^ 6 +
      C (-1 : ℤ) * X ^ 7 := by
    simp only [map_neg, map_one, map_ofNat]; ring
  have hN : (1 + 2 * X + 2 * X ^ 2 + 12 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 : PowerSeries ℤ) =
      X ^ 0 * C (1 : ℤ) + X ^ 1 * C (2 : ℤ) + X ^ 2 * C (2 : ℤ) + X ^ 3 * C (12 : ℤ) +
      X ^ 4 * C (2 : ℤ) + X ^ 5 * C (2 : ℤ) + X ^ 6 * C (1 : ℤ) := by
    simp only [map_one, map_ofNat]; ring
  rw [hX, hN]
  simp only [mul_add, map_add, coeff_mk, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow',
    coeff_X_pow, coeff_mul_C, Nat.zero_le, if_true, Nat.sub_zero]
  have v : ∀ k, k ≤ 6 → (a k : ℤ) = [1, 3, 5, 19, 25, 31, 59].getD k 0 := by
    intro k hk; rw [closed]; interval_cases k <;> norm_num
  rcases Nat.lt_or_ge m 7 with hm | hm
  · interval_cases m <;> simp [v] <;> norm_num [v]
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 7 := ⟨m - 7, by omega⟩
    have r := rec (p + 7) (by omega)
    simp only [show p + 7 - 1 = p + 6 by omega, show p + 7 - 3 = p + 4 by omega,
      show p + 7 - 4 = p + 3 by omega, show p + 7 - 6 = p + 1 by omega,
      show p + 7 - 7 = p by omega] at r ⊢
    simp only [if_pos (show 1 ≤ p + 7 by omega), if_pos (show 3 ≤ p + 7 by omega),
      if_pos (show 4 ≤ p + 7 by omega), if_pos (show 6 ≤ p + 7 by omega),
      if_pos (show 7 ≤ p + 7 by omega)]
    simp only [if_neg (show ¬ (p + 7 = 0) by omega), if_neg (show ¬ (p + 7 = 1) by omega),
      if_neg (show ¬ (p + 7 = 2) by omega), if_neg (show ¬ (p + 7 = 3) by omega),
      if_neg (show ¬ (p + 7 = 4) by omega), if_neg (show ¬ (p + 7 = 5) by omega),
      if_neg (show ¬ (p + 7 = 6) by omega)]
    linarith

end OMA.P211439

theorem OMA.solution : type_of% @OMA.S_oeis_a211439.main :=
  ⟨OMA.P211439.gf, OMA.P211439.rec⟩
