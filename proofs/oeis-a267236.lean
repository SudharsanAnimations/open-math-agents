import OMAStatements.S_oeis_a267236
import Mathlib

/-! Proof for OEIS A267236: splitting on the first two entries: if `x_1 ≠ x_2` the rest must
itself be valid, and if `x_1 = x_2 = r` the remaining entries are free below `r`. So the count of
length-`L` arrays satisfies `f(L) = n f(L-1) + Σ_(r ≤ n) r^(L-2)`, `f(1) = n + 1`; with Faulhaber's
formulas this gives an explicit polynomial for `a(n)`, and the g.f. follows coefficientwise.
Credit: Sudharsan Rajendiran -/

namespace OMA.P267236
open OMA.S_oeis_a267236 Finset

lemma ok_cons (x h : ℕ) (t : List ℕ) : ok (x :: h :: t) = if h = x then t.all (· < h) else ok (h :: t) := rfl

abbrev arr (n L : ℕ) : Finset (Fin L → ℕ) := Fintype.piFinset fun _ : Fin L => range (n + 1)

lemma card_cons (n L : ℕ) (Q : ℕ → (Fin L → ℕ) → Bool) :
    ((arr n (L + 1)).filter (fun v => Q (v 0) (Fin.tail v))).card =
      ∑ w ∈ arr n L, ((range (n + 1)).filter (fun x => Q x w)).card := by
  rw [← card_sigma]
  apply card_nbij' (fun v => (⟨Fin.tail v, v 0⟩ : (_ : Fin L → ℕ) × ℕ)) (fun p => Fin.cons p.2 p.1)
  · intro v hv
    simp only [coe_filter, Fintype.mem_piFinset, mem_range, Set.mem_ofPred_eq] at hv
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, Fintype.mem_piFinset, mem_range, mem_filter]
    exact ⟨fun i => hv.1 _, hv.1 0, hv.2⟩
  · intro p hp
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, Fintype.mem_piFinset, mem_range, mem_filter] at hp
    simp only [coe_filter, Fintype.mem_piFinset, mem_range, Set.mem_ofPred_eq]
    refine ⟨fun i => ?_, by simpa using hp.2.2⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.2.1
    · simpa using hp.1 j
  · intro v _; simp
  · intro p _; simp

lemma ofFn_eq {L : ℕ} (v : Fin (L + 1) → ℕ) : List.ofFn v = v 0 :: List.ofFn (Fin.tail v) := by
  rw [List.ofFn_succ]; rfl

def cnt (n L : ℕ) : ℕ := ((arr n L).filter (fun v => ok (List.ofFn v))).card

lemma card_below (n L : ℕ) :
    ((arr n (L + 1)).filter (fun v => (List.ofFn (Fin.tail v)).all (· < v 0))).card =
      ∑ r ∈ range (n + 1), r ^ L := by
  rw [card_cons n L (fun x w => (List.ofFn w).all (· < x))]
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro r hr
  simp only [mem_range] at hr
  rw [← card_filter]
  rw [show (arr n L).filter (fun w => (List.ofFn w).all (· < r)) =
      Fintype.piFinset fun _ : Fin L => range r by
    ext w; simp only [mem_filter, Fintype.mem_piFinset, mem_range, List.all_eq_true, List.mem_ofFn,
      forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨fun i => by have := h i; omega, h⟩]
  simp

lemma cnt_x (n h : ℕ) (hh : h ≤ n) (A B : Bool) :
    ((range (n + 1)).filter (fun x => (if h = x then A else B) = true)).card =
      (if A then 1 else 0) + (if B then n else 0) := by
  rw [card_filter, ← add_sum_erase _ _ (show h ∈ range (n + 1) by simp; omega)]
  simp only [if_pos rfl]
  congr 1
  rw [sum_congr rfl (fun x hx => by rw [if_neg (Ne.symm (ne_of_mem_erase hx))]),
    sum_const, card_erase_of_mem (by simp; omega), card_range, smul_eq_mul]
  cases B <;> simp

lemma step (n L : ℕ) : cnt n (L + 2) = n * cnt n (L + 1) + ∑ r ∈ range (n + 1), r ^ L := by
  have e1 : cnt n (L + 2) = ((arr n (L + 2)).filter (fun v => ok (v 0 :: List.ofFn (Fin.tail v)))).card := by
    unfold cnt; congr 1; apply filter_congr; intro v _; rw [ofFn_eq]
  rw [e1, ← card_below n L, card_cons n (L + 1) (fun x w => ok (x :: List.ofFn w)),
    cnt, card_filter, card_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro w hw
  have hh : w 0 ≤ n := by simp only [Fintype.mem_piFinset, mem_range] at hw; have := hw 0; omega
  rw [ofFn_eq w]
  have e : (range (n + 1)).filter (fun x => ok (x :: w 0 :: List.ofFn (Fin.tail w)) = true) =
      (range (n + 1)).filter (fun x => (if w 0 = x then (List.ofFn (Fin.tail w)).all (· < w 0)
        else ok (w 0 :: List.ofFn (Fin.tail w))) = true) :=
    filter_congr (fun x _ => by rw [ok_cons])
  rw [e, cnt_x n (w 0) hh]
  cases (List.ofFn (Fin.tail w)).all (· < w 0) <;> cases ok (w 0 :: List.ofFn (Fin.tail w)) <;> simp <;> omega

lemma base (n : ℕ) : cnt n 1 = n + 1 := by
  unfold cnt
  rw [filter_true_of_mem (fun v _ => by rw [ofFn_eq]; simp [ok])]
  simp

lemma F0 (n : ℕ) : (∑ r ∈ range (n + 1), ((r : ℚ) ^ 0)) = (1 : ℚ) * (n : ℚ) ^ 0 + (1 : ℚ) * (n : ℚ) ^ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma F1 (n : ℕ) : (∑ r ∈ range (n + 1), ((r : ℚ) ^ 1)) = (1/2 : ℚ) * (n : ℚ) ^ 1 + (1/2 : ℚ) * (n : ℚ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma F2 (n : ℕ) : (∑ r ∈ range (n + 1), ((r : ℚ) ^ 2)) = (1/6 : ℚ) * (n : ℚ) ^ 1 + (1/2 : ℚ) * (n : ℚ) ^ 2 + (1/3 : ℚ) * (n : ℚ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma F3 (n : ℕ) : (∑ r ∈ range (n + 1), ((r : ℚ) ^ 3)) = (1/4 : ℚ) * (n : ℚ) ^ 2 + (1/2 : ℚ) * (n : ℚ) ^ 3 + (1/4 : ℚ) * (n : ℚ) ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma F4 (n : ℕ) : (∑ r ∈ range (n + 1), ((r : ℚ) ^ 4)) = (-1/30 : ℚ) * (n : ℚ) ^ 1 + (1/3 : ℚ) * (n : ℚ) ^ 3 + (1/2 : ℚ) * (n : ℚ) ^ 4 + (1/5 : ℚ) * (n : ℚ) ^ 5 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma F5 (n : ℕ) : (∑ r ∈ range (n + 1), ((r : ℚ) ^ 5)) = (-1/12 : ℚ) * (n : ℚ) ^ 2 + (5/12 : ℚ) * (n : ℚ) ^ 4 + (1/2 : ℚ) * (n : ℚ) ^ 5 + (1/6 : ℚ) * (n : ℚ) ^ 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma closed (n : ℕ) : (a n : ℚ) = (-7/60 : ℚ) * (n : ℚ) ^ 2 + (7/6 : ℚ) * (n : ℚ) ^ 4 + (7/2 : ℚ) * (n : ℚ) ^ 5 + (69/20 : ℚ) * (n : ℚ) ^ 6 + (1 : ℚ) * (n : ℚ) ^ 7 := by
  have ha : a n = cnt n 7 := rfl
  rw [ha]
  rw [show cnt n 7 = n * cnt n 6 + ∑ r ∈ range (n + 1), r ^ 5 from step n 5]
  rw [show cnt n 6 = n * cnt n 5 + ∑ r ∈ range (n + 1), r ^ 4 from step n 4]
  rw [show cnt n 5 = n * cnt n 4 + ∑ r ∈ range (n + 1), r ^ 3 from step n 3]
  rw [show cnt n 4 = n * cnt n 3 + ∑ r ∈ range (n + 1), r ^ 2 from step n 2]
  rw [show cnt n 3 = n * cnt n 2 + ∑ r ∈ range (n + 1), r ^ 1 from step n 1]
  rw [show cnt n 2 = n * cnt n 1 + ∑ r ∈ range (n + 1), r ^ 0 from step n 0]
  rw [base]
  push_cast
  rw [F5, F4, F3, F2, F1, F0]
  ring

end OMA.P267236

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267236.main := by
  ext m
  have hX : ((1 - X) ^ 8 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (-8 : ℚ) * X ^ 1 + C (28 : ℚ) * X ^ 2 + C (-56 : ℚ) * X ^ 3 + C (70 : ℚ) * X ^ 4 + C (-56 : ℚ) * X ^ 5 + C (28 : ℚ) * X ^ 6 + C (-8 : ℚ) * X ^ 7 + C (1 : ℚ) * X ^ 8 := by
    simp only [map_neg, map_one, map_ofNat, map_natCast]; ring
  rw [hX]
  have hN : (X * (9 + 407 * X + 2066 * X ^ 2 + 2136 * X ^ 3 + 421 * X ^ 4 + X ^ 5) : PowerSeries ℚ) = X ^ 1 * C (9 : ℚ) + X ^ 2 * C (407 : ℚ) + X ^ 3 * C (2066 : ℚ) + X ^ 4 * C (2136 : ℚ) + X ^ 5 * C (421 : ℚ) + X ^ 6 * C (1 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hN]
  simp only [mul_add, map_add, coeff_mk, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mul_C, coeff_X,
    Nat.zero_le, if_true, Nat.sub_zero]
  have t0 : (OMA.S_oeis_a267236.a 0 : ℚ) = 0 := by rw [OMA.P267236.closed]; norm_num
  have t1 : (OMA.S_oeis_a267236.a 1 : ℚ) = 9 := by rw [OMA.P267236.closed]; norm_num
  have t2 : (OMA.S_oeis_a267236.a 2 : ℚ) = 479 := by rw [OMA.P267236.closed]; norm_num
  have t3 : (OMA.S_oeis_a267236.a 3 : ℚ) = 5646 := by rw [OMA.P267236.closed]; norm_num
  have t4 : (OMA.S_oeis_a267236.a 4 : ℚ) = 34396 := by rw [OMA.P267236.closed]; norm_num
  have t5 : (OMA.S_oeis_a267236.a 5 : ℚ) = 143695 := by rw [OMA.P267236.closed]; norm_num
  have t6 : (OMA.S_oeis_a267236.a 6 : ℚ) = 469623 := by rw [OMA.P267236.closed]; norm_num
  have t7 : (OMA.S_oeis_a267236.a 7 : ℚ) = 1291052 := by rw [OMA.P267236.closed]; norm_num
  have t8 : (OMA.S_oeis_a267236.a 8 : ℚ) = 3121008 := by rw [OMA.P267236.closed]; norm_num
  rcases Nat.lt_or_ge m 9 with hm | hm
  · interval_cases m <;> norm_num [t0, t1, t2, t3, t4, t5, t6, t7, t8, ]
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 9 := ⟨m - 9, by omega⟩
    simp only [if_pos (show 1 ≤ p + 9 by omega), if_pos (show 2 ≤ p + 9 by omega), if_pos (show 3 ≤ p + 9 by omega), if_pos (show 4 ≤ p + 9 by omega), if_pos (show 5 ≤ p + 9 by omega), if_pos (show 6 ≤ p + 9 by omega), if_pos (show 7 ≤ p + 9 by omega), if_pos (show 8 ≤ p + 9 by omega)]
    try simp only [if_neg (show ¬ (p + 9 = 0) by omega), if_neg (show ¬ (p + 9 = 1) by omega), if_neg (show ¬ (p + 9 = 2) by omega), if_neg (show ¬ (p + 9 = 3) by omega), if_neg (show ¬ (p + 9 = 4) by omega), if_neg (show ¬ (p + 9 = 5) by omega), if_neg (show ¬ (p + 9 = 6) by omega)]
    rw [show p + 9 - 1 = p + 8 by omega, show p + 9 - 2 = p + 7 by omega, show p + 9 - 3 = p + 6 by omega, show p + 9 - 4 = p + 5 by omega, show p + 9 - 5 = p + 4 by omega, show p + 9 - 6 = p + 3 by omega, show p + 9 - 7 = p + 2 by omega, show p + 9 - 8 = p + 1 by omega]
    rw [OMA.P267236.closed (p + 9), OMA.P267236.closed (p + 8), OMA.P267236.closed (p + 7), OMA.P267236.closed (p + 6), OMA.P267236.closed (p + 5), OMA.P267236.closed (p + 4), OMA.P267236.closed (p + 3), OMA.P267236.closed (p + 2), OMA.P267236.closed (p + 1)]
    push_cast
    ring
