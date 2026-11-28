import OMAStatements.S_oeis_a199531
import Mathlib

/-! Proof for OEIS A199531: all zero-sum arrays minus the bad ones. Zero-sum 4-arrays number
`(2n + 1)(8n^2 + 8n + 3)/3` (fiber sums over `x_0 + x_1`). A bad array has zeros in positions
`{0,1}`, `{1,2}` or `{2,3}`, hence is `(0,0,c,-c)`, `(c,0,0,-c)` or `(c,-c,0,0)`; these three families
of size `2n + 1` meet only in the zero array, so there are `6n + 1` bad arrays and
`3a(n) = 16n^3 + 24n^2 - 4n`. The g.f. follows coefficientwise.
Credit: Sudharsan Rajendiran -/

namespace OMA.P199531
open OMA.S_oeis_a199531

/-- `{-n, …, n}`. -/
noncomputable abbrev B (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) n

/-- zero-sum 4-arrays in `-n..n`. -/
noncomputable abbrev L (n : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ => B n).filter (fun v => ∑ i, v i = 0)

lemma mem_L {n : ℕ} {v : Fin 4 → ℤ} :
    v ∈ L n ↔ (∀ i, -(n : ℤ) ≤ v i ∧ v i ≤ n) ∧ v 0 + v 1 + v 2 + v 3 = 0 := by
  simp [L, B, Fintype.mem_piFinset, Fin.sum_univ_four]

lemma zero_mem (n : ℕ) : (0 : Fin 4 → ℤ) ∈ L n := by
  rw [mem_L]; simp

/-- triples `(a, b, c)` whose negated sum is also in range. -/
noncomputable def Q (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (B n ×ˢ B n ×ˢ B n).filter (fun t => -(n : ℤ) ≤ t.1 + t.2.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ n)

lemma L_eq_Q (n : ℕ) : (L n).card = (Q n).card := by
  apply Finset.card_nbij' (fun v => (v 0, v 1, v 2)) (fun t => ![t.1, t.2.1, t.2.2, -(t.1 + t.2.1 + t.2.2)])
  · intro v hv
    rw [Finset.mem_coe, mem_L] at hv
    have h0 := hv.1 0; have h1 := hv.1 1; have h2 := hv.1 2; have h3 := hv.1 3
    simp only [Finset.mem_coe, Q, Finset.mem_filter, Finset.mem_product, B, Finset.mem_Icc]
    omega
  · intro t ht
    simp only [Finset.mem_coe, Q, Finset.mem_filter, Finset.mem_product, B, Finset.mem_Icc] at ht
    rw [Finset.mem_coe, mem_L]
    refine ⟨fun i => ?_, by simp⟩
    fin_cases i <;> simp <;> omega
  · intro v hv
    rw [Finset.mem_coe, mem_L] at hv
    funext i; fin_cases i <;> simp; linarith [hv.2]
  · intro t _; simp

lemma pair_fiber (n : ℕ) (s : ℤ) (hs : |s| ≤ 2 * n) :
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

lemma third_count (n : ℕ) (s : ℤ) (hs : |s| ≤ 2 * n) :
    (((B n).filter (fun c => -(n : ℤ) ≤ s + c ∧ s + c ≤ n)).card : ℤ) = 2 * n + 1 - |s| := by
  rcases le_or_gt 0 s with h | h
  · have : (B n).filter (fun c => -(n : ℤ) ≤ s + c ∧ s + c ≤ n) = Finset.Icc (-(n : ℤ)) (n - s) := by
      ext x; simp only [B, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Int.card_Icc, abs_of_nonneg h]
    rw [abs_of_nonneg h] at hs
    omega
  · have : (B n).filter (fun c => -(n : ℤ) ≤ s + c ∧ s + c ≤ n) = Finset.Icc (-(n : ℤ) - s) n := by
      ext x; simp only [B, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Int.card_Icc, abs_of_neg h]
    rw [abs_of_neg h] at hs
    omega

lemma sum_sq (K : ℤ) (M : ℕ) :
    3 * ∑ s ∈ Finset.Icc (-(M : ℤ)) M, (K - |s|) ^ 2 =
      3 * (2 * M + 1) * K ^ 2 - 6 * K * M * (M + 1) + M * (M + 1) * (2 * M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M : ℤ) + 1)) (insert ((M : ℤ) + 1) (Finset.Icc (-(M : ℤ)) M)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), mul_add, mul_add, ih]
    rw [abs_of_neg (by omega), abs_of_pos (by omega)]
    push_cast; ring

lemma card_L (n : ℕ) : 3 * ((L n).card : ℤ) = 16 * n ^ 3 + 24 * n ^ 2 + 14 * n + 3 := by
  rw [L_eq_Q]
  have hQ : (Q n).card = ∑ p ∈ B n ×ˢ B n,
      ((B n).filter (fun c => -(n : ℤ) ≤ (p.1 + p.2) + c ∧ (p.1 + p.2) + c ≤ n)).card := by
    have : Q n = Finset.map
        ⟨fun x => (x.1.1, x.1.2, x.2), fun x y h => by
          simp only [Prod.mk.injEq] at h
          obtain ⟨⟨a1, b1⟩, c1⟩ := x; obtain ⟨⟨a2, b2⟩, c2⟩ := y
          simp only at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl⟩
        ((B n ×ˢ B n).sigma (fun p => (B n).filter
          (fun c => -(n : ℤ) ≤ (p.1 + p.2) + c ∧ (p.1 + p.2) + c ≤ n))) := by
      ext ⟨a, b, c⟩
      simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_sigma,
        Sigma.exists, Prod.exists]
      constructor
      · rintro ⟨⟨ha, hb, hc⟩, h⟩
        exact ⟨a, b, c, ⟨⟨ha, hb⟩, hc, by simpa [add_assoc] using h⟩, rfl⟩
      · rintro ⟨a', b', c', ⟨⟨ha, hb⟩, hc, h⟩, he⟩
        have he' : (a', b', c') = (a, b, c) := he
        obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ b' = b ∧ c' = c := by simpa using he'
        exact ⟨⟨ha, hb, hc⟩, by simpa [add_assoc] using h⟩
    rw [this, Finset.card_map, Finset.card_sigma]
  have hB : ∀ p ∈ B n ×ˢ B n, |p.1 + p.2| ≤ 2 * (n : ℤ) := by
    intro p hp
    simp only [Finset.mem_product, B, Finset.mem_Icc] at hp
    rw [abs_le]; constructor <;> omega
  rw [hQ]; push_cast
  rw [Finset.sum_congr rfl (fun p hp => third_count n (p.1 + p.2) (hB p hp))]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1 + p.2)
    (t := Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ)) (fun p hp => by
      have := hB p hp
      rw [abs_le] at this
      simp only [Finset.mem_Icc]; push_cast; omega)]
  have hfib : ∀ s ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ),
      (∑ p ∈ (B n ×ˢ B n).filter (fun p : ℤ × ℤ => p.1 + p.2 = s), (2 * (n : ℤ) + 1 - |p.1 + p.2|)) =
        (2 * (n : ℤ) + 1 - |s|) ^ 2 := by
    intro s hs
    have hs' : |s| ≤ 2 * (n : ℤ) := by
      simp only [Finset.mem_Icc] at hs; push_cast at hs; rw [abs_le]; constructor <;> omega
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2]),
      Finset.sum_const, nsmul_eq_mul, pair_fiber n s hs', sq]
  rw [Finset.sum_congr rfl hfib, sum_sq]
  push_cast; ring


/-! ## The bad arrays: some two consecutive entries are zero -/

noncomputable def S1 (n : ℕ) : Finset (Fin 4 → ℤ) := (B n).image (fun c => ![0, 0, c, -c])
noncomputable def S2 (n : ℕ) : Finset (Fin 4 → ℤ) := (B n).image (fun c => ![c, 0, 0, -c])
noncomputable def S3 (n : ℕ) : Finset (Fin 4 → ℤ) := (B n).image (fun c => ![c, -c, 0, 0])

lemma card_S (n : ℕ) : (S1 n).card = 2 * n + 1 ∧ (S2 n).card = 2 * n + 1 ∧ (S3 n).card = 2 * n + 1 := by
  have hB : (B n).card = 2 * n + 1 := by simp only [B, Int.card_Icc]; omega
  refine ⟨?_, ?_, ?_⟩ <;> rw [← hB] <;> apply Finset.card_image_of_injective <;> intro c d h
  · simpa using congrFun h 2
  · simpa using congrFun h 0
  · simpa using congrFun h 0

lemma mem_S2 {n : ℕ} {v : Fin 4 → ℤ} : v ∈ S2 n ↔
    (-(n : ℤ) ≤ v 0 ∧ v 0 ≤ n ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = -v 0) := by
  simp only [S2, Finset.mem_image, B, Finset.mem_Icc]
  constructor
  · rintro ⟨c, hc, rfl⟩; simp; omega
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨v 0, ⟨h1, h2⟩, ?_⟩
    funext i; fin_cases i <;> simp [h3, h4, h5]

lemma mem_S3 {n : ℕ} {v : Fin 4 → ℤ} : v ∈ S3 n ↔
    (-(n : ℤ) ≤ v 0 ∧ v 0 ≤ n ∧ v 1 = -v 0 ∧ v 2 = 0 ∧ v 3 = 0) := by
  simp only [S3, Finset.mem_image, B, Finset.mem_Icc]
  constructor
  · rintro ⟨c, hc, rfl⟩; simp; omega
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨v 0, ⟨h1, h2⟩, ?_⟩
    funext i; fin_cases i <;> simp [h3, h4, h5]

lemma mem_S1' {n : ℕ} {v : Fin 4 → ℤ} : v ∈ S1 n ↔
    (-(n : ℤ) ≤ v 2 ∧ v 2 ≤ n ∧ v 0 = 0 ∧ v 1 = 0 ∧ v 3 = -v 2) := by
  simp only [S1, Finset.mem_image, B, Finset.mem_Icc]
  constructor
  · rintro ⟨c, hc, rfl⟩; simp; omega
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨v 2, ⟨h1, h2⟩, ?_⟩
    funext i; fin_cases i <;> simp [h3, h4, h5]

lemma zero_iff (v : Fin 4 → ℤ) : v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2, h3⟩; funext i; fin_cases i <;> simp [h0, h1, h2, h3]

lemma inter23 (n : ℕ) : S2 n ∩ S3 n = {0} := by
  ext v; rw [Finset.mem_inter, mem_S2, mem_S3, Finset.mem_singleton, zero_iff]; omega

lemma inter1 (n : ℕ) : S1 n ∩ (S2 n ∪ S3 n) = {0} := by
  ext v; rw [Finset.mem_inter, Finset.mem_union, mem_S1', mem_S2, mem_S3, Finset.mem_singleton, zero_iff]
  omega

lemma card_bad (n : ℕ) : (S1 n ∪ (S2 n ∪ S3 n)).card = 6 * n + 1 := by
  have h1 := Finset.card_union_add_card_inter (S1 n) (S2 n ∪ S3 n)
  have h2 := Finset.card_union_add_card_inter (S2 n) (S3 n)
  rw [inter1, Finset.card_singleton] at h1
  rw [inter23, Finset.card_singleton] at h2
  obtain ⟨c1, c2, c3⟩ := card_S n
  omega

lemma good_iff (v : Fin 4 → ℤ) : (∀ i : Fin 3, ¬ (v i.castSucc = 0 ∧ v i.succ = 0)) ↔
    ¬ (v 0 = 0 ∧ v 1 = 0) ∧ ¬ (v 1 = 0 ∧ v 2 = 0) ∧ ¬ (v 2 = 0 ∧ v 3 = 0) := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2

lemma bad_eq (n : ℕ) : (L n).filter (fun v => ¬ ∀ i : Fin 3, ¬ (v i.castSucc = 0 ∧ v i.succ = 0)) =
    S1 n ∪ (S2 n ∪ S3 n) := by
  ext v
  rw [Finset.mem_filter, mem_L, good_iff, Finset.mem_union, Finset.mem_union, mem_S1', mem_S2, mem_S3]
  constructor
  · rintro ⟨⟨hb, hs⟩, hz⟩
    have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
    omega
  · intro h
    refine ⟨⟨fun i => ?_, by omega⟩, by omega⟩
    fin_cases i <;> simp <;> omega

lemma closed (n : ℕ) : 3 * (a n : ℤ) = 16 * n ^ 3 + 24 * n ^ 2 - 4 * n := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := L n)
    (fun v : Fin 4 → ℤ => ∀ i : Fin 3, ¬ (v i.castSucc = 0 ∧ v i.succ = 0))
  rw [bad_eq, card_bad] at hsplit
  have ha : a n = ((L n).filter (fun v : Fin 4 → ℤ => ∀ i : Fin 3, ¬ (v i.castSucc = 0 ∧ v i.succ = 0))).card := by
    unfold a; rw [Finset.filter_filter]
  have hL := card_L n
  rw [ha]
  have : (((L n).filter (fun v : Fin 4 → ℤ => ∀ i : Fin 3, ¬ (v i.castSucc = 0 ∧ v i.succ = 0))).card : ℤ)
      + (6 * n + 1) = (L n).card := by exact_mod_cast hsplit
  linarith

end OMA.P199531

set_option maxRecDepth 20000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a199531.main := by
  ext m
  have hX : ((1 - X) ^ 4 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (-4 : ℚ) * X ^ 1 + C (6 : ℚ) * X ^ 2 +
      C (-4 : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4 := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hX]
  have hN : (4 * X * (3 + 6 * X - X ^ 2) : PowerSeries ℚ) =
      X ^ 1 * C (12 : ℚ) + X ^ 2 * C (24 : ℚ) + X ^ 3 * C (-4 : ℚ) := by
    simp only [map_neg, map_ofNat]; ring
  rw [hN]
  simp only [mul_add, map_add, coeff_mk, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow', coeff_X_pow,
    coeff_mul_C, coeff_X, Nat.zero_le, if_true, Nat.sub_zero]
  have hc : ∀ k : ℕ, (OMA.S_oeis_a199531.a k : ℚ) = (16 * (k : ℚ) ^ 3 + 24 * k ^ 2 - 4 * k) / 3 := by
    intro k; have h := OMA.P199531.closed k
    have h' : 3 * (OMA.S_oeis_a199531.a k : ℚ) = 16 * (k : ℚ) ^ 3 + 24 * k ^ 2 - 4 * k := by exact_mod_cast h
    linarith
  have t0 : (OMA.S_oeis_a199531.a 0 : ℚ) = 0 := by rw [hc]; norm_num
  have t1 : (OMA.S_oeis_a199531.a 1 : ℚ) = 12 := by rw [hc]; norm_num
  have t2 : (OMA.S_oeis_a199531.a 2 : ℚ) = 72 := by rw [hc]; norm_num
  have t3 : (OMA.S_oeis_a199531.a 3 : ℚ) = 212 := by rw [hc]; norm_num
  have t4 : (OMA.S_oeis_a199531.a 4 : ℚ) = 464 := by rw [hc]; norm_num
  rcases Nat.lt_or_ge m 5 with hm | hm
  · interval_cases m <;> norm_num [t0, t1, t2, t3, t4]
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 5 := ⟨m - 5, by omega⟩
    simp only [if_pos (show 1 ≤ p + 5 by omega), if_pos (show 2 ≤ p + 5 by omega),
      if_pos (show 3 ≤ p + 5 by omega), if_pos (show 4 ≤ p + 5 by omega)]
    try simp only [if_neg (show ¬ (p + 5 = 1) by omega), if_neg (show ¬ (p + 5 = 2) by omega),
      if_neg (show ¬ (p + 5 = 3) by omega)]
    rw [show p + 5 - 1 = p + 4 by omega, show p + 5 - 2 = p + 3 by omega, show p + 5 - 3 = p + 2 by omega,
      show p + 5 - 4 = p + 1 by omega]
    rw [hc (p + 5), hc (p + 4), hc (p + 3), hc (p + 2), hc (p + 1)]
    push_cast
    ring
