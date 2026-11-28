import OMAStatements.S_oeis_a211433
import Mathlib

/-! Proof for OEIS A211433: a triple is determined by `(x, y)` with `|2x + 4y| ≤ n`; grouping by `t = x + 2y` (`|t| ≤ ⌊n/2⌋`), each
fiber has `n + 1 - ((n + t) mod 2)` elements, which gives a closed form with
`a(n + 4) - a(n) = 8⌊n/2⌋ + 4n + 22`; the recurrence follows from this identity at four
consecutive values.
Credit: Sudharsan Rajendiran -/

namespace OMA.P211433
open OMA.S_oeis_a211433

noncomputable def P (n : ℕ) : Finset (ℤ × ℤ) :=
  (B n ×ˢ B n).filter (fun p => -(n : ℤ) ≤ 2 * p.1 + 4 * p.2 ∧ 2 * p.1 + 4 * p.2 ≤ n)

lemma a_eq_P (n : ℕ) : a n = (P n).card := by
  unfold a P
  apply Finset.card_nbij' (fun t => (t.2.1, t.2.2)) (fun p => (-2 * p.1 - 4 * p.2, p.1, p.2))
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

lemma fiber_card (n : ℕ) (s : ℤ) (hs : -((n : ℤ) / 2) ≤ s ∧ s ≤ (n : ℤ) / 2) :
    (((B n ×ˢ B n).filter (fun p : ℤ × ℤ => p.1 + 2 * p.2 = s)).card : ℤ) =
      n + 1 - (n + s) % 2 := by
  have h1 : ((B n ×ˢ B n).filter (fun p : ℤ × ℤ => p.1 + 2 * p.2 = s)).card =
      (Finset.Icc ((s - n + 1) / 2) ((s + n) / 2)).card := by
    apply Finset.card_nbij' (fun p => p.2) (fun y => (s - 2 * y, y))
    · intro p hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, B, Finset.mem_Icc,
        Finset.coe_Icc, Set.mem_Icc] at hp ⊢
      omega
    · intro y hy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, B, Finset.mem_Icc,
        Finset.coe_Icc, Set.mem_Icc] at hy ⊢
      omega
    · intro p hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, B, Finset.mem_Icc] at hp
      ext <;> simp <;> omega
    · intro y _; rfl
  rw [h1, Int.card_Icc]
  omega

/-- the sum of the fiber sizes. -/
lemma sum_fib (n : ℕ) (H : ℕ) :
    ∑ s ∈ Finset.Icc (-(H : ℤ)) H, ((n : ℤ) + 1 - (n + s) % 2) =
      (2 * H + 1) * (n + 1) - (n : ℤ) % 2 -
        2 * (if (n : ℤ) % 2 = 0 then ((H : ℤ) + 1) / 2 else (H : ℤ) / 2) := by
  induction H with
  | zero => simp
  | succ H ih =>
    have e : Finset.Icc (-((H + 1 : ℕ) : ℤ)) ((H + 1 : ℕ) : ℤ) =
        insert (-((H : ℤ) + 1)) (insert ((H : ℤ) + 1) (Finset.Icc (-(H : ℤ)) H)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    have k1 : ((n : ℤ) + -((H : ℤ) + 1)) % 2 = ((n : ℤ) + ((H : ℤ) + 1)) % 2 := by omega
    rw [k1]
    push_cast
    split_ifs with hn
    · have : ((H : ℤ) + 1 + 1) / 2 - ((H : ℤ) + 1) / 2 = ((n : ℤ) + ((H : ℤ) + 1)) % 2 := by omega
      linear_combination (2 : ℤ) * this
    · have : ((H : ℤ) + 1) / 2 - (H : ℤ) / 2 = ((n : ℤ) + ((H : ℤ) + 1)) % 2 := by omega
      linear_combination (2 : ℤ) * this

lemma closed (n : ℕ) : (a n : ℤ) = (2 * ((n / 2 : ℕ) : ℤ) + 1) * (n + 1) - (n : ℤ) % 2 -
    2 * (if (n : ℤ) % 2 = 0 then (((n / 2 : ℕ) : ℤ) + 1) / 2 else ((n / 2 : ℕ) : ℤ) / 2) := by
  rw [a_eq_P]
  have hP : (P n).card = ∑ s ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ),
      ((B n ×ˢ B n).filter (fun p : ℤ × ℤ => p.1 + 2 * p.2 = s)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.1 + 2 * p.2)
      (t := Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ))]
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
    simp only [Finset.mem_Icc] at hs; omega))]
  exact sum_fib n (n / 2)

lemma step4 (n : ℕ) : (a (n + 4) : ℤ) - a n = 8 * ((n / 2 : ℕ) : ℤ) + 4 * n + 22 := by
  rw [closed, closed, show (n + 4) / 2 = n / 2 + 2 by omega]
  have hp : ((n + 4 : ℕ) : ℤ) % 2 = (n : ℤ) % 2 := by push_cast; omega
  rw [hp]
  push_cast
  split_ifs with h
  · have : ((n : ℤ) / 2 + 2 + 1) / 2 = ((n : ℤ) / 2 + 1) / 2 + 1 := by omega
    rw [this]; ring
  · have : ((n : ℤ) / 2 + 2) / 2 = (n : ℤ) / 2 / 2 + 1 := by omega
    rw [this]; ring

end OMA.P211433

theorem OMA.solution : type_of% @OMA.S_oeis_a211433.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  simp only [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
    show k + 7 - 3 = k + 4 by omega, show k + 7 - 4 = k + 3 by omega,
    show k + 7 - 5 = k + 2 by omega, show k + 7 - 6 = k + 1 by omega, Nat.add_sub_cancel]
  have f0 := OMA.P211433.step4 k
  have f1 := OMA.P211433.step4 (k + 1)
  have f2 := OMA.P211433.step4 (k + 2)
  have f3 := OMA.P211433.step4 (k + 3)
  have e2 : (((k + 2) / 2 : ℕ) : ℤ) = ((k / 2 : ℕ) : ℤ) + 1 := by
    rw [show (k + 2) / 2 = k / 2 + 1 by omega]; push_cast; ring
  have e3 : (((k + 3) / 2 : ℕ) : ℤ) = (((k + 1) / 2 : ℕ) : ℤ) + 1 := by
    rw [show (k + 3) / 2 = (k + 1) / 2 + 1 by omega]; push_cast; ring
  simp only [show k + 2 + 4 = k + 6 by omega, show k + 3 + 4 = k + 7 by omega,
    show k + 1 + 4 = k + 5 by omega] at f1 f2 f3
  push_cast at f0 f1 f2 f3 e2 e3 ⊢
  linarith
