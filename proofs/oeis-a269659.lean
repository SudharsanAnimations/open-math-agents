import OMAStatements.S_oeis_a269659
import Mathlib

/-! Proof for OEIS A269659: inclusion–exclusion. An array is bad iff two of the five adjacent slots carry the same pattern
`x, x+1`; only the 6 non-adjacent slot pairs can do this, each in `n (n+1)^2` arrays. The only overlaps are
`(x, x+1, x, x+1, x, x+1)` (shared by three of the events, `n` arrays) and `(x, x+1, x+2, x, x+1, x+2)`
(`n - 1` arrays), so for `n ≥ 1` there are `6n(n+1)^2 - 3n + 1` bad arrays and
`a(n) = n^6 + 6n^5 + 15n^4 + 14n^3 + 3n^2 + 3n`; the g.f. follows coefficientwise.
Credit: Sudharsan Rajendiran -/

namespace OMA.P269659
open OMA.S_oeis_a269659 Finset

abbrev arr (n : ℕ) : Finset (Fin 6 → ℕ) := Fintype.piFinset fun _ : Fin 6 => range (n + 1)

lemma bnd {n : ℕ} {v : Fin 6 → ℕ} (hv : v ∈ arr n) (i : Fin 6) : v i ≤ n := by
  simp only [Fintype.mem_piFinset, mem_range] at hv; have := hv i; omega

def A02 (v : Fin 6 → ℕ) : Prop := v 0 = v 2 ∧ v 1 = v 0 + 1 ∧ v 3 = v 2 + 1
def A03 (v : Fin 6 → ℕ) : Prop := v 0 = v 3 ∧ v 1 = v 0 + 1 ∧ v 4 = v 3 + 1
def A04 (v : Fin 6 → ℕ) : Prop := v 0 = v 4 ∧ v 1 = v 0 + 1 ∧ v 5 = v 4 + 1
def A13 (v : Fin 6 → ℕ) : Prop := v 1 = v 3 ∧ v 2 = v 1 + 1 ∧ v 4 = v 3 + 1
def A14 (v : Fin 6 → ℕ) : Prop := v 1 = v 4 ∧ v 2 = v 1 + 1 ∧ v 5 = v 4 + 1
def A24 (v : Fin 6 → ℕ) : Prop := v 2 = v 4 ∧ v 3 = v 2 + 1 ∧ v 5 = v 4 + 1
def TT (v : Fin 6 → ℕ) : Prop := v 0 = v 2 ∧ v 2 = v 4 ∧ v 1 = v 0 + 1 ∧ v 3 = v 0 + 1 ∧ v 5 = v 0 + 1
def UU (v : Fin 6 → ℕ) : Prop := v 3 = v 0 ∧ v 4 = v 0 + 1 ∧ v 1 = v 0 + 1 ∧ v 2 = v 0 + 2 ∧ v 5 = v 0 + 2

lemma ofFn6 (v : Fin 6 → ℕ) : List.ofFn v = [v 0, v 1, v 2, v 3, v 4, v 5] := by
  simp [List.ofFn_succ]

set_option maxHeartbeats 4000000 in
lemma valid_iff (v : Fin 6 → ℕ) : (adjUp (List.ofFn v)).Nodup ↔
    ¬ (A02 v ∨ A03 v ∨ A04 v ∨ A13 v ∨ A14 v ∨ A24 v) := by
  rw [ofFn6]
  simp only [adjUp, A02, A03, A04, A13, A14, A24]
  split_ifs <;> simp <;> omega

open Classical in
lemma card_split (n : ℕ) : ((arr n).filter (fun v => A02 v ∨ A03 v ∨ A04 v ∨ A13 v ∨ A14 v ∨ A24 v)).card =
    ((arr n).filter A02).card + ((arr n).filter A03).card + ((arr n).filter (fun v => A04 v ∧ ¬ TT v)).card +
    ((arr n).filter A13).card + ((arr n).filter (fun v => A14 v ∧ ¬ UU v)).card +
    ((arr n).filter (fun v => A24 v ∧ ¬ TT v)).card := by
  have hU : (arr n).filter (fun v => A02 v ∨ A03 v ∨ A04 v ∨ A13 v ∨ A14 v ∨ A24 v) =
      (arr n).filter A02 ∪ (arr n).filter A03 ∪ (arr n).filter (fun v => A04 v ∧ ¬ TT v) ∪
      (arr n).filter A13 ∪ (arr n).filter (fun v => A14 v ∧ ¬ UU v) ∪
      (arr n).filter (fun v => A24 v ∧ ¬ TT v) := by
    simp only [← filter_or]
    apply filter_congr; intro v _
    have hT : TT v → A02 v := fun h => by simp only [TT, A02] at *; omega
    have hU' : UU v → A03 v := fun h => by simp only [UU, A03] at *; omega
    constructor
    · rintro (h | h | h | h | h | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · by_cases ht : TT v
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hT ht)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h, ht⟩)))
      · exact Or.inl (Or.inl (Or.inr h))
      · by_cases hu : UU v
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hU' hu)))))
        · exact Or.inl (Or.inr ⟨h, hu⟩)
      · by_cases ht : TT v
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hT ht)))))
        · exact Or.inr ⟨h, ht⟩
    · rintro (((((h | h) | h) | h) | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h.1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.1))))
  have d : ∀ (P Q : (Fin 6 → ℕ) → Prop), (∀ v, P v → Q v → False) →
      Disjoint ((arr n).filter P) ((arr n).filter Q) := fun P Q h =>
    disjoint_filter.2 (fun v _ hp hq => h v hp hq)
  rw [hU, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
    card_union_of_disjoint]
  all_goals
    rw [disjoint_left]; intro v h1 h2
    simp only [mem_union, mem_filter] at h1 h2
    simp only [A02, A03, A04, A13, A14, A24, TT, UU] at h1 h2
    omega

open Classical in
lemma card_diff (n : ℕ) (P Q : (Fin 6 → ℕ) → Prop) (h : ∀ v, Q v → P v) :
    ((arr n).filter (fun v => P v ∧ ¬ Q v)).card = ((arr n).filter P).card - ((arr n).filter Q).card := by
  have e := card_filter_add_card_filter_not (s := (arr n).filter P) Q
  rw [filter_filter, filter_filter] at e
  rw [show (arr n).filter (fun v => P v ∧ Q v) = (arr n).filter Q by
    apply filter_congr; intro v _; exact ⟨fun h' => h'.2, fun h' => ⟨h v h', h'⟩⟩] at e
  omega

open Classical in
lemma card_A02 (n : ℕ) : ((arr n).filter A02).card = n * (n + 1) * (n + 1) := by
  rw [show n * (n + 1) * (n + 1) = (range n ×ˢ range (n + 1) ×ˢ range (n + 1)).card by simp [card_product]; ring]
  apply card_nbij' (fun v => (v 0, v 4, v 5)) (fun t => ![t.1, t.1 + 1, t.1, t.1 + 1, t.2.1, t.2.2])
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, A02] at hv
    have := bnd hv.1 0; have := bnd hv.1 1; have := bnd hv.1 2; have := bnd hv.1 3; have := bnd hv.1 4
    have := bnd hv.1 5
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range]; omega
  · intro t ht
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at ht
    simp only [coe_filter, Set.mem_ofPred_eq, A02, Fintype.mem_piFinset, mem_range]
    refine ⟨fun q => ?_, ?_⟩
    · fin_cases q <;> simp <;> omega
    · simp
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, A02] at hv
    funext q; fin_cases q <;> simp <;> omega
  · intro t _; simp

open Classical in
lemma card_A03 (n : ℕ) : ((arr n).filter A03).card = n * (n + 1) * (n + 1) := by
  rw [show n * (n + 1) * (n + 1) = (range n ×ˢ range (n + 1) ×ˢ range (n + 1)).card by simp [card_product]; ring]
  apply card_nbij' (fun v => (v 0, v 2, v 5)) (fun t => ![t.1, t.1 + 1, t.2.1, t.1, t.1 + 1, t.2.2])
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, A03] at hv
    have := bnd hv.1 0; have := bnd hv.1 1; have := bnd hv.1 2; have := bnd hv.1 3; have := bnd hv.1 4
    have := bnd hv.1 5
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range]; omega
  · intro t ht
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at ht
    simp only [coe_filter, Set.mem_ofPred_eq, A03, Fintype.mem_piFinset, mem_range]
    refine ⟨fun q => ?_, ?_⟩
    · fin_cases q <;> simp <;> omega
    · simp
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, A03] at hv
    funext q; fin_cases q <;> simp <;> omega
  · intro t _; simp

open Classical in
lemma card_A04 (n : ℕ) : ((arr n).filter A04).card = n * (n + 1) * (n + 1) := by
  rw [show n * (n + 1) * (n + 1) = (range n ×ˢ range (n + 1) ×ˢ range (n + 1)).card by simp [card_product]; ring]
  apply card_nbij' (fun v => (v 0, v 2, v 3)) (fun t => ![t.1, t.1 + 1, t.2.1, t.2.2, t.1, t.1 + 1])
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, A04] at hv
    have := bnd hv.1 0; have := bnd hv.1 1; have := bnd hv.1 2; have := bnd hv.1 3; have := bnd hv.1 4
    have := bnd hv.1 5
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range]; omega
  · intro t ht
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at ht
    simp only [coe_filter, Set.mem_ofPred_eq, A04, Fintype.mem_piFinset, mem_range]
    refine ⟨fun q => ?_, ?_⟩
    · fin_cases q <;> simp <;> omega
    · simp
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, A04] at hv
    funext q; fin_cases q <;> simp <;> omega
  · intro t _; simp

open Classical in
lemma card_A13 (n : ℕ) : ((arr n).filter A13).card = n * (n + 1) * (n + 1) := by
  rw [show n * (n + 1) * (n + 1) = (range n ×ˢ range (n + 1) ×ˢ range (n + 1)).card by simp [card_product]; ring]
  apply card_nbij' (fun v => (v 1, v 0, v 5)) (fun t => ![t.2.1, t.1, t.1 + 1, t.1, t.1 + 1, t.2.2])
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, A13] at hv
    have := bnd hv.1 0; have := bnd hv.1 1; have := bnd hv.1 2; have := bnd hv.1 3; have := bnd hv.1 4
    have := bnd hv.1 5
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range]; omega
  · intro t ht
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at ht
    simp only [coe_filter, Set.mem_ofPred_eq, A13, Fintype.mem_piFinset, mem_range]
    refine ⟨fun q => ?_, ?_⟩
    · fin_cases q <;> simp <;> omega
    · simp
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, A13] at hv
    funext q; fin_cases q <;> simp <;> omega
  · intro t _; simp

open Classical in
lemma card_A14 (n : ℕ) : ((arr n).filter A14).card = n * (n + 1) * (n + 1) := by
  rw [show n * (n + 1) * (n + 1) = (range n ×ˢ range (n + 1) ×ˢ range (n + 1)).card by simp [card_product]; ring]
  apply card_nbij' (fun v => (v 1, v 0, v 3)) (fun t => ![t.2.1, t.1, t.1 + 1, t.2.2, t.1, t.1 + 1])
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, A14] at hv
    have := bnd hv.1 0; have := bnd hv.1 1; have := bnd hv.1 2; have := bnd hv.1 3; have := bnd hv.1 4
    have := bnd hv.1 5
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range]; omega
  · intro t ht
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at ht
    simp only [coe_filter, Set.mem_ofPred_eq, A14, Fintype.mem_piFinset, mem_range]
    refine ⟨fun q => ?_, ?_⟩
    · fin_cases q <;> simp <;> omega
    · simp
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, A14] at hv
    funext q; fin_cases q <;> simp <;> omega
  · intro t _; simp

open Classical in
lemma card_A24 (n : ℕ) : ((arr n).filter A24).card = n * (n + 1) * (n + 1) := by
  rw [show n * (n + 1) * (n + 1) = (range n ×ˢ range (n + 1) ×ˢ range (n + 1)).card by simp [card_product]; ring]
  apply card_nbij' (fun v => (v 2, v 0, v 1)) (fun t => ![t.2.1, t.2.2, t.1, t.1 + 1, t.1, t.1 + 1])
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, A24] at hv
    have := bnd hv.1 0; have := bnd hv.1 1; have := bnd hv.1 2; have := bnd hv.1 3; have := bnd hv.1 4
    have := bnd hv.1 5
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range]; omega
  · intro t ht
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at ht
    simp only [coe_filter, Set.mem_ofPred_eq, A24, Fintype.mem_piFinset, mem_range]
    refine ⟨fun q => ?_, ?_⟩
    · fin_cases q <;> simp <;> omega
    · simp
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, A24] at hv
    funext q; fin_cases q <;> simp <;> omega
  · intro t _; simp

open Classical in
lemma card_TT (n : ℕ) : ((arr n).filter TT).card = n := by
  suffices h : ((arr n).filter TT).card = (range n).card by simpa using h
  apply card_nbij' (fun v => v 0) (fun x => ![x, x + 1, x, x + 1, x, x + 1])
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, TT] at hv
    have := bnd hv.1 1
    simp only [mem_coe, mem_range]; omega
  · intro x hx
    simp only [mem_coe, mem_range] at hx
    simp only [coe_filter, Set.mem_ofPred_eq, TT, Fintype.mem_piFinset, mem_range]
    refine ⟨fun q => ?_, ?_⟩
    · fin_cases q <;> simp <;> omega
    · simp
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, TT] at hv
    funext q; fin_cases q <;> simp <;> omega
  · intro x _; simp

open Classical in
lemma card_UU (n : ℕ) : ((arr n).filter UU).card = n - 1 := by
  suffices h : ((arr n).filter UU).card = (range (n - 1)).card by simpa using h
  apply card_nbij' (fun v => v 0) (fun x => ![x, x + 1, x + 2, x, x + 1, x + 2])
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, UU] at hv
    have := bnd hv.1 2
    simp only [mem_coe, mem_range]; omega
  · intro x hx
    simp only [mem_coe, mem_range] at hx
    simp only [coe_filter, Set.mem_ofPred_eq, UU, Fintype.mem_piFinset, mem_range]
    refine ⟨fun q => ?_, ?_⟩
    · fin_cases q <;> simp <;> omega
    · simp
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, UU] at hv
    funext q; fin_cases q <;> simp <;> omega
  · intro x _; simp

open Classical in
lemma closed (n : ℕ) (hn : 1 ≤ n) : (a n : ℤ) = (n + 1) ^ 6 - (6 * n * (n + 1) ^ 2 - 3 * n + 1) := by
  have htot : (arr n).card = (n + 1) ^ 6 := by simp
  have e := card_filter_add_card_filter_not (s := arr n)
    (fun v => A02 v ∨ A03 v ∨ A04 v ∨ A13 v ∨ A14 v ∨ A24 v)
  have ha : a n = ((arr n).filter (fun v => ¬ (A02 v ∨ A03 v ∨ A04 v ∨ A13 v ∨ A14 v ∨ A24 v))).card := by
    unfold a; congr 1; apply filter_congr; intro v _; exact valid_iff v
  rw [card_split, card_diff n A04 TT (fun v h => by simp only [TT, A04] at *; omega),
    card_diff n A14 UU (fun v h => by simp only [UU, A14] at *; omega),
    card_diff n A24 TT (fun v h => by simp only [TT, A24] at *; omega),
    card_A02, card_A03, card_A04, card_A13, card_A14, card_A24, card_TT, card_UU, htot] at e
  rw [ha]
  have h1 : n ≤ n * (n + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by positivity) |>.trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  have h2 : n - 1 ≤ n * (n + 1) * (n + 1) := (Nat.sub_le n 1).trans h1
  zify [h1, h2, hn] at e
  linarith

end OMA.P269659

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a269659.main := by
  have hc : ∀ k : ℕ, 1 ≤ k → (OMA.S_oeis_a269659.a k : ℚ) = (3) * (k : ℚ) ^ 1 + (3) * (k : ℚ) ^ 2 + (14) * (k : ℚ) ^ 3 + (15) * (k : ℚ) ^ 4 + (6) * (k : ℚ) ^ 5 + (1) * (k : ℚ) ^ 6 := by
    intro k hk
    have := OMA.P269659.closed k hk
    have h' : ((OMA.S_oeis_a269659.a k : ℤ) : ℚ) = (((k + 1) ^ 6 - (6 * k * (k + 1) ^ 2 - 3 * k + 1) : ℤ) : ℚ) := by
      rw [this]
    push_cast at h'
    rw [h']; ring
  ext m
  have hX : ((1 - X) ^ 7 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (-7 : ℚ) * X ^ 1 + C (21 : ℚ) * X ^ 2 + C (-35 : ℚ) * X ^ 3 + C (35 : ℚ) * X ^ 4 + C (-21 : ℚ) * X ^ 5 + C (7 : ℚ) * X ^ 6 + C (-1 : ℚ) * X ^ 7 := by
    simp only [map_neg, map_one, map_ofNat, map_natCast]; ring
  rw [hX]
  have hN : (2 * X * (21 + 166 * X + 158 * X ^ 2 + 17 * X ^ 4 - 2 * X ^ 5) : PowerSeries ℚ) = X ^ 1 * C (42 : ℚ) + X ^ 2 * C (332 : ℚ) + X ^ 3 * C (316 : ℚ) + X ^ 5 * C (34 : ℚ) + X ^ 6 * C (-4 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hN]
  simp only [mul_add, map_add, coeff_mk, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow', coeff_X_pow,
    coeff_mul_C, coeff_X, Nat.zero_le, if_true, Nat.sub_zero]
  have t1 : (OMA.S_oeis_a269659.a 1 : ℚ) = 42 := by rw [hc 1 (by norm_num)]; norm_num
  have t2 : (OMA.S_oeis_a269659.a 2 : ℚ) = 626 := by rw [hc 2 (by norm_num)]; norm_num
  have t3 : (OMA.S_oeis_a269659.a 3 : ℚ) = 3816 := by rw [hc 3 (by norm_num)]; norm_num
  have t4 : (OMA.S_oeis_a269659.a 4 : ℚ) = 15036 := by rw [hc 4 (by norm_num)]; norm_num
  have t5 : (OMA.S_oeis_a269659.a 5 : ℚ) = 45590 := by rw [hc 5 (by norm_num)]; norm_num
  have t6 : (OMA.S_oeis_a269659.a 6 : ℚ) = 115902 := by rw [hc 6 (by norm_num)]; norm_num
  have t7 : (OMA.S_oeis_a269659.a 7 : ℚ) = 259476 := by rw [hc 7 (by norm_num)]; norm_num
  rcases Nat.lt_or_ge m 8 with hm | hm
  · interval_cases m <;> norm_num [t1, t2, t3, t4, t5, t6, t7]
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 8 := ⟨m - 8, by omega⟩
    simp only [if_pos (show 1 ≤ p + 8 by omega), if_pos (show 2 ≤ p + 8 by omega), if_pos (show 3 ≤ p + 8 by omega), if_pos (show 4 ≤ p + 8 by omega), if_pos (show 5 ≤ p + 8 by omega), if_pos (show 6 ≤ p + 8 by omega), if_pos (show 7 ≤ p + 8 by omega)]
    try simp only [if_neg (show ¬ (p + 8 = 0) by omega), if_neg (show ¬ (p + 8 = 1) by omega), if_neg (show ¬ (p + 8 = 2) by omega), if_neg (show ¬ (p + 8 = 3) by omega), if_neg (show ¬ (p + 8 = 4) by omega), if_neg (show ¬ (p + 8 = 5) by omega), if_neg (show ¬ (p + 8 = 6) by omega)]
    rw [show p + 8 - 1 = p + 7 by omega, show p + 8 - 2 = p + 6 by omega, show p + 8 - 3 = p + 5 by omega, show p + 8 - 4 = p + 4 by omega, show p + 8 - 5 = p + 3 by omega, show p + 8 - 6 = p + 2 by omega, show p + 8 - 7 = p + 1 by omega]
    simp only [if_neg (show ¬ (p + 8 = 0) by omega), if_neg (show ¬ (p + 7 = 0) by omega), if_neg (show ¬ (p + 6 = 0) by omega), if_neg (show ¬ (p + 5 = 0) by omega), if_neg (show ¬ (p + 4 = 0) by omega), if_neg (show ¬ (p + 3 = 0) by omega), if_neg (show ¬ (p + 2 = 0) by omega), if_neg (show ¬ (p + 1 = 0) by omega)]
    rw [hc (p + 8) (by omega), hc (p + 7) (by omega), hc (p + 6) (by omega), hc (p + 5) (by omega), hc (p + 4) (by omega), hc (p + 3) (by omega), hc (p + 2) (by omega), hc (p + 1) (by omega)]
    push_cast
    ring
