import OMAStatements.S_oeis_a269471
import Mathlib

/-! Proof for OEIS A269471: a 3-state automaton read from the front. A list is in state S0 (no
repeat yet), S1 (valid, head equal to the first repeated value) or S2 (valid, head different from
it). Prepending one of the `n + 1` values gives `S0 ← n·S0`, `S1 ← S0 + 2·S2`,
`S2 ← n·S1 + (n - 1)·S2`, starting from `(n + 1, 0, 0)` at length 1. This yields an explicit
polynomial of degree 7 for `a(n)`, `n ≥ 1`, and the g.f. follows coefficientwise.
Credit: Sudharsan Rajendiran -/

namespace OMA.P269471
open OMA.S_oeis_a269471 Finset Classical

lemma repVals_cons (x h : ℕ) (t : List ℕ) :
    repVals (x :: h :: t) = (if h = x then [h] else []) ++ repVals (h :: t) := rfl

def S0 (l : List ℕ) : Prop := l ≠ [] ∧ repVals l = []
def S1 (l : List ℕ) : Prop := (repVals l).IsChain (· ≠ ·) ∧ repVals l ≠ [] ∧ (repVals l).head? = l.head?
def S2 (l : List ℕ) : Prop := (repVals l).IsChain (· ≠ ·) ∧ repVals l ≠ [] ∧ (repVals l).head? ≠ l.head?

lemma mem_rep {l : List ℕ} {r : ℕ} (h : r ∈ repVals l) : r ∈ l := by
  induction l with
  | nil => simp [repVals] at h
  | cons a t ih =>
    cases t with
    | nil => simp [repVals] at h
    | cons b t =>
      rw [repVals_cons] at h
      simp only [List.mem_append] at h
      rcases h with h | h
      · split_ifs at h <;> simp_all
      · exact List.mem_cons_of_mem _ (ih h)

/-- the set of good extensions, by cases on the repeated values of `h :: t`. -/
lemma ext0 (h : ℕ) (t : List ℕ) (x : ℕ) : S0 (x :: h :: t) ↔ x ≠ h ∧ S0 (h :: t) := by
  unfold S0; rw [repVals_cons]
  by_cases hx : h = x
  · subst hx; simp
  · simp [hx, Ne.symm hx]

lemma ext1 (h : ℕ) (t : List ℕ) (x : ℕ) : S1 (x :: h :: t) ↔
    (x = h ∧ (S0 (h :: t) ∨ S2 (h :: t))) ∨ (x ≠ h ∧ S2 (h :: t) ∧ (repVals (h :: t)).head? = some x) := by
  unfold S0 S1 S2; rw [repVals_cons]
  rcases hR : repVals (h :: t) with _ | ⟨r, R⟩
  · by_cases hx : h = x
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  · by_cases hx : h = x
    · subst hx; simp [List.isChain_cons_cons]; tauto
    · simp [hx, Ne.symm hx]
      intro e _; subst e; exact Ne.symm hx

lemma ext2 (h : ℕ) (t : List ℕ) (x : ℕ) : S2 (x :: h :: t) ↔
    x ≠ h ∧ (S1 (h :: t) ∨ S2 (h :: t)) ∧ (repVals (h :: t)).head? ≠ some x := by
  unfold S1 S2; rw [repVals_cons]
  rcases hR : repVals (h :: t) with _ | ⟨r, R⟩
  · by_cases hx : h = x
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  · by_cases hx : h = x
    · subst hx; simp
    · simp [hx, Ne.symm hx]; tauto



lemma c0 (n h : ℕ) (t : List ℕ) (hh : h ≤ n) :
    ((range (n + 1)).filter (fun x => S0 (x :: h :: t))).card = if S0 (h :: t) then n else 0 := by
  simp only [ext0]
  split_ifs with h0
  · rw [show (range (n + 1)).filter (fun x => x ≠ h ∧ S0 (h :: t)) = (range (n + 1)).erase h by
      ext x; simp [h0, and_comm]]
    rw [card_erase_of_mem (by simp; omega), card_range]; simp
  · simp [h0]

lemma head_S1 {h : ℕ} {t : List ℕ} (h1 : S1 (h :: t)) : (repVals (h :: t)).head? = some h := h1.2.2

lemma head_S2 {h : ℕ} {t : List ℕ} (h2 : S2 (h :: t)) :
    ∃ r, (repVals (h :: t)).head? = some r ∧ r ≠ h ∧ r ∈ h :: t := by
  obtain ⟨-, hne, hhd⟩ := h2
  rcases hR : repVals (h :: t) with _ | ⟨r, R⟩
  · exact absurd hR hne
  · refine ⟨r, rfl, fun e => hhd (by rw [hR, e]; rfl), mem_rep (by rw [hR]; simp)⟩

lemma not_S0_S2 {l : List ℕ} (h0 : S0 l) : ¬ S2 l := fun h2 => h2.2.1 h0.2
lemma not_S0_S1 {l : List ℕ} (h0 : S0 l) : ¬ S1 l := fun h1 => h1.2.1 h0.2
lemma not_S1_S2 {l : List ℕ} (h1 : S1 l) : ¬ S2 l := fun h2 => h2.2.2 h1.2.2

lemma c1 (n h : ℕ) (t : List ℕ) (hh : ∀ y ∈ h :: t, y ≤ n) :
    ((range (n + 1)).filter (fun x => S1 (x :: h :: t))).card =
      if S0 (h :: t) then 1 else if S2 (h :: t) then 2 else 0 := by
  simp only [ext1]
  have hhn := hh h (by simp)
  by_cases h0 : S0 (h :: t)
  · rw [if_pos h0, card_eq_one]; refine ⟨h, ?_⟩
    ext x; simp only [mem_filter, mem_range, mem_singleton, not_S0_S2 h0, h0, true_or, and_true,
      false_and, and_false, or_false]
    constructor
    · exact fun h' => h'.2
    · rintro rfl; exact ⟨by omega, rfl⟩
  · rw [if_neg h0]
    by_cases h2 : S2 (h :: t)
    · rw [if_pos h2]
      obtain ⟨r, hr, hrh, hrm⟩ := head_S2 h2
      have hrn := hh r hrm
      rw [card_eq_two]; refine ⟨h, r, Ne.symm hrh, ?_⟩
      ext x; simp only [mem_filter, mem_range, mem_insert, mem_singleton, h2, or_true, and_true,
        true_and, hr, Option.some.injEq]
      constructor
      · rintro ⟨-, (h' | ⟨-, h'⟩)⟩
        · exact Or.inl h'
        · exact Or.inr h'.symm
      · rintro (rfl | rfl)
        · exact ⟨by omega, Or.inl rfl⟩
        · exact ⟨by omega, Or.inr ⟨hrh, rfl⟩⟩
    · rw [if_neg h2, card_eq_zero, filter_eq_empty_iff]
      intro x _
      simp [h0, h2]

lemma c2 (n h : ℕ) (t : List ℕ) (hh : ∀ y ∈ h :: t, y ≤ n) :
    ((range (n + 1)).filter (fun x => S2 (x :: h :: t))).card =
      if S1 (h :: t) then n else if S2 (h :: t) then n - 1 else 0 := by
  simp only [ext2]
  have hhn := hh h (by simp)
  by_cases h1 : S1 (h :: t)
  · rw [if_pos h1, show (range (n + 1)).filter (fun x => x ≠ h ∧ (S1 (h :: t) ∨ S2 (h :: t)) ∧
        (repVals (h :: t)).head? ≠ some x) = (range (n + 1)).erase h by
      ext x; simp only [mem_filter, mem_erase, mem_range, head_S1 h1, h1, true_or, true_and, ne_eq,
        Option.some.injEq]
      constructor
      · rintro ⟨h', h'', -⟩; exact ⟨h'', h'⟩
      · rintro ⟨h', h''⟩; exact ⟨h'', h', fun e => h' e.symm⟩]
    rw [card_erase_of_mem (by simp; omega), card_range]; simp
  · rw [if_neg h1]
    by_cases h2 : S2 (h :: t)
    · rw [if_pos h2]
      obtain ⟨r, hr, hrh, hrm⟩ := head_S2 h2
      have hrn := hh r hrm
      rw [show (range (n + 1)).filter (fun x => x ≠ h ∧ (S1 (h :: t) ∨ S2 (h :: t)) ∧
          (repVals (h :: t)).head? ≠ some x) = ((range (n + 1)).erase h).erase r by
        ext x; simp only [mem_filter, mem_erase, mem_range, hr, h2, or_true, true_and, ne_eq,
          Option.some.injEq]
        constructor
        · rintro ⟨h', h'', h3⟩; exact ⟨fun e => h3 e.symm, h'', h'⟩
        · rintro ⟨h3, h'', h'⟩; exact ⟨h', h'', fun e => h3 e.symm⟩]
      rw [card_erase_of_mem (by simp; omega), card_erase_of_mem (by simp; omega), card_range]
      omega
    · rw [if_neg h2, card_eq_zero, filter_eq_empty_iff]
      intro x _
      simp [h1, h2]

/-! ## Counting arrays -/

abbrev arr (n L : ℕ) : Finset (Fin L → ℕ) := Fintype.piFinset fun _ : Fin L => range (n + 1)

lemma card_cons (n L : ℕ) (Q : List ℕ → Prop) :
    ((arr n (L + 1)).filter (fun v => Q (List.ofFn v))).card =
      ∑ w ∈ arr n L, ((range (n + 1)).filter (fun x => Q (x :: List.ofFn w))).card := by
  rw [← card_sigma]
  apply card_nbij' (fun v => (⟨Fin.tail v, v 0⟩ : (_ : Fin L → ℕ) × ℕ)) (fun p => Fin.cons p.2 p.1)
  · intro v hv
    simp only [coe_filter, Fintype.mem_piFinset, mem_range, Set.mem_ofPred_eq] at hv
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, Fintype.mem_piFinset, mem_range, mem_filter]
    refine ⟨fun i => hv.1 _, hv.1 0, ?_⟩
    have := hv.2; rw [List.ofFn_succ] at this; exact this
  · intro p hp
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, Fintype.mem_piFinset, mem_range, mem_filter] at hp
    simp only [coe_filter, Fintype.mem_piFinset, mem_range, Set.mem_ofPred_eq]
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hp.2.1
      · simpa using hp.1 j
    · rw [List.ofFn_succ]; simpa using hp.2.2
  · intro v _; simp
  · intro p _; simp

lemma mem_of_arr {n L : ℕ} {w : Fin L → ℕ} (hw : w ∈ arr n L) : ∀ y ∈ List.ofFn w, y ≤ n := by
  intro y hy
  rw [List.mem_ofFn] at hy
  obtain ⟨i, rfl⟩ := hy
  simp only [Fintype.mem_piFinset, mem_range] at hw
  have := hw i; omega

noncomputable def cnt (Q : List ℕ → Prop) (n L : ℕ) : ℕ :=
  ((arr n L).filter (fun v => Q (List.ofFn v))).card

lemma cnt_eq (Q : List ℕ → Prop) (n L : ℕ) :
    cnt Q n L = ∑ w ∈ arr n L, if Q (List.ofFn w) then 1 else 0 := by
  unfold cnt; rw [card_filter]

lemma ofFn_cons {L : ℕ} (w : Fin (L + 1) → ℕ) : ∃ h t, List.ofFn w = h :: t :=
  ⟨w 0, _, List.ofFn_succ (f := w)⟩

lemma step0 (n L : ℕ) : cnt S0 n (L + 2) = n * cnt S0 n (L + 1) := by
  rw [cnt, card_cons, cnt_eq, mul_sum]
  apply sum_congr rfl; intro w hw
  obtain ⟨h, t, e⟩ := ofFn_cons w
  rw [e, c0 n h t (mem_of_arr hw h (by rw [e]; simp))]
  split_ifs <;> simp

lemma step1 (n L : ℕ) : cnt S1 n (L + 2) = cnt S0 n (L + 1) + 2 * cnt S2 n (L + 1) := by
  rw [cnt, card_cons, cnt_eq, cnt_eq, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro w hw
  obtain ⟨h, t, e⟩ := ofFn_cons w
  rw [e, c1 n h t (by rw [← e]; exact mem_of_arr hw)]
  by_cases h0 : S0 (h :: t)
  · simp [h0, not_S0_S2 h0]
  · by_cases h2 : S2 (h :: t) <;> simp [h0, h2]

lemma step2 (n L : ℕ) : cnt S2 n (L + 2) = n * cnt S1 n (L + 1) + (n - 1) * cnt S2 n (L + 1) := by
  rw [cnt, card_cons, cnt_eq, cnt_eq, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro w hw
  obtain ⟨h, t, e⟩ := ofFn_cons w
  rw [e, c2 n h t (by rw [← e]; exact mem_of_arr hw)]
  by_cases h1 : S1 (h :: t)
  · simp [h1, not_S1_S2 h1]
  · by_cases h2 : S2 (h :: t) <;> simp [h1, h2]

lemma base (n : ℕ) : cnt S0 n 1 = n + 1 ∧ cnt S1 n 1 = 0 ∧ cnt S2 n 1 = 0 := by
  have e : ∀ v : Fin 1 → ℕ, List.ofFn v = [v 0] := fun v => by simp [List.ofFn_succ]
  refine ⟨?_, ?_, ?_⟩ <;> rw [cnt_eq] <;> simp only [e]
  · rw [sum_congr rfl (fun v _ => if_pos ⟨by simp, rfl⟩)]; simp
  · rw [sum_congr rfl (fun v _ => if_neg (fun h => h.2.1 rfl))]; simp
  · rw [sum_congr rfl (fun v _ => if_neg (fun h => h.2.1 rfl))]; simp

lemma valid_iff (l : List ℕ) (hl : l ≠ []) :
    (repVals l).IsChain (· ≠ ·) ↔ S0 l ∨ S1 l ∨ S2 l := by
  constructor
  · intro hc
    by_cases hR : repVals l = []
    · exact Or.inl ⟨hl, hR⟩
    · by_cases hh : (repVals l).head? = l.head?
      · exact Or.inr (Or.inl ⟨hc, hR, hh⟩)
      · exact Or.inr (Or.inr ⟨hc, hR, hh⟩)
  · rintro (h | h | h)
    · rw [h.2]; exact List.isChain_nil
    · exact h.1
    · exact h.1

lemma total (n L : ℕ) : ((arr n (L + 1)).filter (fun v => (repVals (List.ofFn v)).IsChain (· ≠ ·))).card =
    cnt S0 n (L + 1) + cnt S1 n (L + 1) + cnt S2 n (L + 1) := by
  rw [card_filter, cnt_eq, cnt_eq, cnt_eq, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro w _
  obtain ⟨h, t, e⟩ := ofFn_cons w
  rw [e]; simp only [valid_iff (h :: t) (by simp)]
  by_cases h0 : S0 (h :: t)
  · simp [h0, not_S0_S1 h0, not_S0_S2 h0]
  · by_cases h1 : S1 (h :: t)
    · simp [h0, h1, not_S1_S2 h1]
    · by_cases h2 : S2 (h :: t) <;> simp [h0, h1, h2]



lemma a_eq (n : ℕ) : a n = cnt S0 n 7 + cnt S1 n 7 + cnt S2 n 7 := total n 6

lemma closed (n : ℕ) (hn : 1 ≤ n) : (a n : ℤ) = (-1) * (n : ℤ) ^ 1 + (-1) * (n : ℤ) ^ 3 + (8) * (n : ℤ) ^ 4 + (16) * (n : ℤ) ^ 5 + (7) * (n : ℤ) ^ 6 + (1) * (n : ℤ) ^ 7 := by
  rw [a_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have b := base (m + 1)
  have s0_1 : cnt S0 (m + 1) 2 = (m + 1) * cnt S0 (m + 1) 1 := step0 (m + 1) 0
  have s1_1 : cnt S1 (m + 1) 2 = cnt S0 (m + 1) 1 + 2 * cnt S2 (m + 1) 1 := step1 (m + 1) 0
  have s2_1 : cnt S2 (m + 1) 2 = (m + 1) * cnt S1 (m + 1) 1 + (m + 1 - 1) * cnt S2 (m + 1) 1 := step2 (m + 1) 0
  have s0_2 : cnt S0 (m + 1) 3 = (m + 1) * cnt S0 (m + 1) 2 := step0 (m + 1) 1
  have s1_2 : cnt S1 (m + 1) 3 = cnt S0 (m + 1) 2 + 2 * cnt S2 (m + 1) 2 := step1 (m + 1) 1
  have s2_2 : cnt S2 (m + 1) 3 = (m + 1) * cnt S1 (m + 1) 2 + (m + 1 - 1) * cnt S2 (m + 1) 2 := step2 (m + 1) 1
  have s0_3 : cnt S0 (m + 1) 4 = (m + 1) * cnt S0 (m + 1) 3 := step0 (m + 1) 2
  have s1_3 : cnt S1 (m + 1) 4 = cnt S0 (m + 1) 3 + 2 * cnt S2 (m + 1) 3 := step1 (m + 1) 2
  have s2_3 : cnt S2 (m + 1) 4 = (m + 1) * cnt S1 (m + 1) 3 + (m + 1 - 1) * cnt S2 (m + 1) 3 := step2 (m + 1) 2
  have s0_4 : cnt S0 (m + 1) 5 = (m + 1) * cnt S0 (m + 1) 4 := step0 (m + 1) 3
  have s1_4 : cnt S1 (m + 1) 5 = cnt S0 (m + 1) 4 + 2 * cnt S2 (m + 1) 4 := step1 (m + 1) 3
  have s2_4 : cnt S2 (m + 1) 5 = (m + 1) * cnt S1 (m + 1) 4 + (m + 1 - 1) * cnt S2 (m + 1) 4 := step2 (m + 1) 3
  have s0_5 : cnt S0 (m + 1) 6 = (m + 1) * cnt S0 (m + 1) 5 := step0 (m + 1) 4
  have s1_5 : cnt S1 (m + 1) 6 = cnt S0 (m + 1) 5 + 2 * cnt S2 (m + 1) 5 := step1 (m + 1) 4
  have s2_5 : cnt S2 (m + 1) 6 = (m + 1) * cnt S1 (m + 1) 5 + (m + 1 - 1) * cnt S2 (m + 1) 5 := step2 (m + 1) 4
  have s0_6 : cnt S0 (m + 1) 7 = (m + 1) * cnt S0 (m + 1) 6 := step0 (m + 1) 5
  have s1_6 : cnt S1 (m + 1) 7 = cnt S0 (m + 1) 6 + 2 * cnt S2 (m + 1) 6 := step1 (m + 1) 5
  have s2_6 : cnt S2 (m + 1) 7 = (m + 1) * cnt S1 (m + 1) 6 + (m + 1 - 1) * cnt S2 (m + 1) 6 := step2 (m + 1) 5
  simp only [Nat.add_sub_cancel] at *
  simp only [s0_6, s1_6, s2_6, s0_5, s1_5, s2_5, s0_4, s1_4, s2_4, s0_3, s1_3, s2_3, s0_2, s1_2, s2_2, s0_1, s1_1, s2_1, b.1, b.2.1, b.2.2]
  push_cast
  ring

lemma a_zero : a 0 = 0 := by
  rw [a_eq]
  have b := base 0
  have s0_1 : cnt S0 0 2 = 0 * cnt S0 0 1 := step0 0 0
  have s1_1 : cnt S1 0 2 = cnt S0 0 1 + 2 * cnt S2 0 1 := step1 0 0
  have s2_1 : cnt S2 0 2 = 0 * cnt S1 0 1 + (0 - 1) * cnt S2 0 1 := step2 0 0
  have s0_2 : cnt S0 0 3 = 0 * cnt S0 0 2 := step0 0 1
  have s1_2 : cnt S1 0 3 = cnt S0 0 2 + 2 * cnt S2 0 2 := step1 0 1
  have s2_2 : cnt S2 0 3 = 0 * cnt S1 0 2 + (0 - 1) * cnt S2 0 2 := step2 0 1
  have s0_3 : cnt S0 0 4 = 0 * cnt S0 0 3 := step0 0 2
  have s1_3 : cnt S1 0 4 = cnt S0 0 3 + 2 * cnt S2 0 3 := step1 0 2
  have s2_3 : cnt S2 0 4 = 0 * cnt S1 0 3 + (0 - 1) * cnt S2 0 3 := step2 0 2
  have s0_4 : cnt S0 0 5 = 0 * cnt S0 0 4 := step0 0 3
  have s1_4 : cnt S1 0 5 = cnt S0 0 4 + 2 * cnt S2 0 4 := step1 0 3
  have s2_4 : cnt S2 0 5 = 0 * cnt S1 0 4 + (0 - 1) * cnt S2 0 4 := step2 0 3
  have s0_5 : cnt S0 0 6 = 0 * cnt S0 0 5 := step0 0 4
  have s1_5 : cnt S1 0 6 = cnt S0 0 5 + 2 * cnt S2 0 5 := step1 0 4
  have s2_5 : cnt S2 0 6 = 0 * cnt S1 0 5 + (0 - 1) * cnt S2 0 5 := step2 0 4
  have s0_6 : cnt S0 0 7 = 0 * cnt S0 0 6 := step0 0 5
  have s1_6 : cnt S1 0 7 = cnt S0 0 6 + 2 * cnt S2 0 6 := step1 0 5
  have s2_6 : cnt S2 0 7 = 0 * cnt S1 0 6 + (0 - 1) * cnt S2 0 6 := step2 0 5
  simp only [s0_6, s1_6, s2_6, s0_5, s1_5, s2_5, s0_4, s1_4, s2_4, s0_3, s1_3, s2_3, s0_2, s1_2, s2_2, s0_1, s1_1, s2_1, b.1, b.2.1, b.2.2]

end OMA.P269471

set_option maxRecDepth 20000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a269471.main := by
  ext m
  have hX : ((1 - X) ^ 8 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (-8 : ℚ) * X ^ 1 + C (28 : ℚ) * X ^ 2 + C (-56 : ℚ) * X ^ 3 + C (70 : ℚ) * X ^ 4 + C (-56 : ℚ) * X ^ 5 + C (28 : ℚ) * X ^ 6 + C (-8 : ℚ) * X ^ 7 + C (1 : ℚ) * X ^ 8 := by
    simp only [map_neg, map_one, map_ofNat, map_natCast]; ring
  rw [hX]
  have hN : (6 * X * (5 + 161 * X + 498 * X ^ 2 + 190 * X ^ 3 - 23 * X ^ 4 + 9 * X ^ 5) : PowerSeries ℚ) = X ^ 1 * C (30 : ℚ) + X ^ 2 * C (966 : ℚ) + X ^ 3 * C (2988 : ℚ) + X ^ 4 * C (1140 : ℚ) + X ^ 5 * C (-138 : ℚ) + X ^ 6 * C (54 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hN]
  simp only [mul_add, map_add, coeff_mk, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mul_C, coeff_X,
    Nat.zero_le, if_true, Nat.sub_zero]
  have hc : ∀ k : ℕ, 1 ≤ k → (OMA.S_oeis_a269471.a k : ℚ) = (-1) * (k : ℚ) ^ 1 + (-1) * (k : ℚ) ^ 3 + (8) * (k : ℚ) ^ 4 + (16) * (k : ℚ) ^ 5 + (7) * (k : ℚ) ^ 6 + (1) * (k : ℚ) ^ 7 := by
    intro k hk; have := OMA.P269471.closed k hk; exact_mod_cast this
  have h0 : (OMA.S_oeis_a269471.a 0 : ℚ) = 0 := by rw [OMA.P269471.a_zero]; simp
  rcases Nat.lt_or_ge m 9 with hm | hm
  have t1 : (OMA.S_oeis_a269471.a 1 : ℚ) = 30 := by rw [hc 1 (by norm_num)]; norm_num
  have t2 : (OMA.S_oeis_a269471.a 2 : ℚ) = 1206 := by rw [hc 2 (by norm_num)]; norm_num
  have t3 : (OMA.S_oeis_a269471.a 3 : ℚ) = 11796 := by rw [hc 3 (by norm_num)]; norm_num
  have t4 : (OMA.S_oeis_a269471.a 4 : ℚ) = 63420 := by rw [hc 4 (by norm_num)]; norm_num
  have t5 : (OMA.S_oeis_a269471.a 5 : ℚ) = 242370 := by rw [hc 5 (by norm_num)]; norm_num
  have t6 : (OMA.S_oeis_a269471.a 6 : ℚ) = 741090 := by rw [hc 6 (by norm_num)]; norm_num
  have t7 : (OMA.S_oeis_a269471.a 7 : ℚ) = 1934856 := by rw [hc 7 (by norm_num)]; norm_num
  have t8 : (OMA.S_oeis_a269471.a 8 : ℚ) = 4488696 := by rw [hc 8 (by norm_num)]; norm_num
  · interval_cases m <;> norm_num [t1, t2, t3, t4, t5, t6, t7, t8, h0]
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 9 := ⟨m - 9, by omega⟩
    simp only [if_pos (show 1 ≤ p + 9 by omega), if_pos (show 2 ≤ p + 9 by omega), if_pos (show 3 ≤ p + 9 by omega), if_pos (show 4 ≤ p + 9 by omega), if_pos (show 5 ≤ p + 9 by omega), if_pos (show 6 ≤ p + 9 by omega), if_pos (show 7 ≤ p + 9 by omega), if_pos (show 8 ≤ p + 9 by omega)]
    try simp only [if_neg (show ¬ (p + 9 = 0) by omega), if_neg (show ¬ (p + 9 = 1) by omega), if_neg (show ¬ (p + 9 = 2) by omega), if_neg (show ¬ (p + 9 = 3) by omega), if_neg (show ¬ (p + 9 = 4) by omega), if_neg (show ¬ (p + 9 = 5) by omega), if_neg (show ¬ (p + 9 = 6) by omega)]
    rw [show p + 9 - 1 = p + 8 by omega, show p + 9 - 2 = p + 7 by omega, show p + 9 - 3 = p + 6 by omega, show p + 9 - 4 = p + 5 by omega, show p + 9 - 5 = p + 4 by omega, show p + 9 - 6 = p + 3 by omega, show p + 9 - 7 = p + 2 by omega, show p + 9 - 8 = p + 1 by omega]
    rw [hc (p + 9) (by omega), hc (p + 8) (by omega), hc (p + 7) (by omega), hc (p + 6) (by omega), hc (p + 5) (by omega), hc (p + 4) (by omega), hc (p + 3) (by omega), hc (p + 2) (by omega), hc (p + 1) (by omega)]
    push_cast
    ring
