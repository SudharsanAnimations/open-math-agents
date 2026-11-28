import OMAStatements.S_oeis_a211439
import Mathlib

/-! Proof for OEIS A211439: a triple is determined by `(x, y)` with `|3(x + y)| ≤ n`; grouping by `s = x + y` with `|s| ≤ q = ⌊n/3⌋`
gives `2n + 1 - |s|` pairs each, so `a(n) = (2q + 1)(2n + 1) - q(q + 1)`, and the recurrence follows
by cases on `n mod 3`.
Credit: @SudharsanAnimations -/

namespace OMA.P211439
open OMA.S_oeis_a211439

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

end OMA.P211439

theorem OMA.solution : type_of% @OMA.S_oeis_a211439.main := by
  intro n hn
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
