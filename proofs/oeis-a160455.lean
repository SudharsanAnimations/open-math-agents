import OMAStatements.S_oeis_a160455
import Mathlib

/-! Proof for OEIS A160455: (1) Realizability. Call a triple admissible if no two of its parts are
both 1 and no two are both 2. By induction on n, every admissible triple summing to n(n+1)/2 is the
triple of sums of a split of the rods 1..n into three disjoint groups: put rod n into a part of size
at least n chosen so that the remaining triple stays admissible (such a part exists, checked by
omega using n(n+1)/2 at least 4n for n at least 7 and the exact values for small n). Conversely the
sums of any split add up to n(n+1)/2 and are admissible, since a group with sum 1 or 2 must contain
that number. Hence for n at least 4, a(n) is the number tri(T) of integer triangles with perimeter
T = n(n+1)/2, and a(n) = 0 for n below 4. (2) Counting. The Ravi substitution gives bijections
tri(2k+3) = Q(k) and tri(2k+6) = Q(k), where Q(s) counts solutions of u + 2v + 3w = s; splitting by
w gives Q(s+6) = Q(s) + s + 6, so Q(6j+r) = 3j^2 + (r+3)j + Q(r). Writing n = 24(q+1) + r0 gives
a(n) as an explicit degree 4 polynomial in q for each residue r0, which satisfies the order 17
recurrence of the denominator; the g.f. identity follows coefficientwise (small n checked directly).
Credit: Sudharsan Rajendiran -/

namespace OMA.P160455
open Finset OMA.S_oeis_a160455

lemma Icc_succ (n : ℕ) : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
  ext i; simp only [mem_Icc, mem_insert]; omega

lemma sum_Icc (n : ℕ) : (∑ i ∈ Icc 1 n, i) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Icc_succ, sum_insert (by simp), add_mul, ih]; ring

lemma half (n : ℕ) : n * (n + 1) / 2 * 2 = n * (n + 1) :=
  Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd

lemma b_swap {n x y z : ℕ} (h : Buildable n x y z) : Buildable n y x z := by
  obtain ⟨A, B, C, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨B, A, C, h1.symm, h3, h2, by rw [← h4, union_comm B A], h6, h5, h7⟩

lemma b_rot {n x y z : ℕ} (h : Buildable n x y z) : Buildable n y z x := by
  obtain ⟨A, B, C, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨B, C, A, h3, h1.symm, h2.symm, by rw [← h4, union_comm _ A, ← union_assoc], h6, h7, h5⟩

lemma b_ins {n x y z : ℕ} (h : Buildable n x y z) : Buildable (n + 1) (x + (n + 1)) y z := by
  obtain ⟨A, B, C, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have sub : ∀ i, i ∈ A ∪ B ∪ C → i ≤ n := by
    intro i hi; rw [h4] at hi; simp at hi; omega
  have nA : n + 1 ∉ A := fun hh => by have := sub (n + 1) (by simp [hh]); omega
  have nB : n + 1 ∉ B := fun hh => by have := sub (n + 1) (by simp [hh]); omega
  have nC : n + 1 ∉ C := fun hh => by have := sub (n + 1) (by simp [hh]); omega
  refine ⟨insert (n + 1) A, B, C, disjoint_insert_left.2 ⟨nB, h1⟩,
    disjoint_insert_left.2 ⟨nC, h2⟩, h3, ?_, ?_, h6, h7⟩
  · rw [Icc_succ, ← h4, insert_union, insert_union]
  · rw [sum_insert nA, h5]; ring

/-- No two parts both equal to 1, and no two parts both equal to 2. -/
def Cnd (x y z : ℕ) : Prop := ¬ (x = 1 ∧ y = 1) ∧ ¬ (x = 1 ∧ z = 1) ∧ ¬ (y = 1 ∧ z = 1) ∧
  ¬ (x = 2 ∧ y = 2) ∧ ¬ (x = 2 ∧ z = 2) ∧ ¬ (y = 2 ∧ z = 2)

lemma tfacts (n : ℕ) : (n = 0 ∧ n * (n + 1) / 2 = 0) ∨ (n = 1 ∧ n * (n + 1) / 2 = 1) ∨
    (n = 2 ∧ n * (n + 1) / 2 = 3) ∨ (n = 3 ∧ n * (n + 1) / 2 = 6) ∨
    (n = 4 ∧ n * (n + 1) / 2 = 10) ∨ (n = 5 ∧ n * (n + 1) / 2 = 15) ∨
    (6 ≤ n ∧ 3 * (n + 1) ≤ n * (n + 1) / 2) := by
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> simp
  · right; right; right; right; right; right
    refine ⟨h, ?_⟩
    have := half n
    have : 6 * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ h
    omega

lemma realize : ∀ n x y z, x + y + z = n * (n + 1) / 2 → Cnd x y z → Buildable n x y z := by
  intro n
  induction n with
  | zero =>
    intro x y z h _
    obtain ⟨rfl, rfl, rfl⟩ : x = 0 ∧ y = 0 ∧ z = 0 := by simp at h; omega
    exact ⟨∅, ∅, ∅, by simp⟩
  | succ n ih =>
    intro x y z h hc
    have hT : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ (by norm_num)]
    rw [hT] at h
    have tf := tfacts n
    have key : (n + 1 ≤ x ∧ Cnd (x - (n + 1)) y z) ∨ (n + 1 ≤ y ∧ Cnd x (y - (n + 1)) z) ∨
        (n + 1 ≤ z ∧ Cnd x y (z - (n + 1))) := by
      unfold Cnd at *; omega
    rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := b_ins (ih (x - (n + 1)) y z (by omega) h2)
      rwa [Nat.sub_add_cancel h1] at this
    · have := b_ins (b_swap (ih x (y - (n + 1)) z (by omega) h2))
      rw [Nat.sub_add_cancel h1] at this
      exact b_swap this
    · have := b_ins (b_rot (b_rot (ih x y (z - (n + 1)) (by omega) h2)))
      rw [Nat.sub_add_cancel h1] at this
      exact b_rot this

lemma build_sum {n x y z : ℕ} (h : Buildable n x y z) : (x + y + z) * 2 = n * (n + 1) := by
  obtain ⟨A, B, C, h1, h2, h3, h4, rfl, rfl, rfl⟩ := h
  rw [← sum_Icc, ← h4, sum_union (disjoint_union_left.2 ⟨h2, h3⟩), sum_union h1]

lemma mem_of_sum (k : ℕ) (hk : k = 1 ∨ k = 2) (A : Finset ℕ) (hA : ∀ i ∈ A, 1 ≤ i)
    (sA : ∑ i ∈ A, i = k) : k ∈ A := by
  by_contra hn
  have hsub : A ⊆ {1} := by
    intro i hi
    have h1 := hA i hi
    have h2 : i ≤ k := sA ▸ single_le_sum (fun j _ => Nat.zero_le j) hi
    have : i ≠ k := fun e => hn (e ▸ hi)
    simp; omega
  have hle := sum_le_sum_of_subset (f := fun i => i) hsub
  rcases hk with rfl | rfl
  · have : A = ∅ := by
      ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
      have := hsub hi; simp at this; subst this; exact hn hi
    simp [this] at sA
  · simp at hle; omega

lemma no_two {n x y z : ℕ} (h : Buildable n x y z) : Cnd x y z := by
  obtain ⟨A, B, C, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have pos : ∀ S : Finset ℕ, S ⊆ A ∪ B ∪ C → ∀ i ∈ S, 1 ≤ i := by
    intro S hS i hi; have := hS hi; rw [h4] at this; simp at this; omega
  have pA := pos A (by intro i hi; simp [hi])
  have pB := pos B (by intro i hi; simp [hi])
  have pC := pos C (by intro i hi; simp [hi])
  have dd : ∀ (S U : Finset ℕ), Disjoint S U → (∀ i ∈ S, 1 ≤ i) → (∀ i ∈ U, 1 ≤ i) →
      ∀ k, (k = 1 ∨ k = 2) → ∑ i ∈ S, i = k → ∑ i ∈ U, i = k → False := by
    intro S U hd hS hU k hk e1 e2
    exact disjoint_left.1 hd (mem_of_sum k hk S hS e1) (mem_of_sum k hk U hU e2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨rfl, rfl⟩
  · exact dd A B h1 pA pB 1 (by simp) h5 h6
  · exact dd A C h2 pA pC 1 (by simp) h5 h7
  · exact dd B C h3 pB pC 1 (by simp) h6 h7
  · exact dd A B h1 pA pB 2 (by simp) h5 h6
  · exact dd A C h2 pA pC 2 (by simp) h5 h7
  · exact dd B C h3 pB pC 2 (by simp) h6 h7

/-- Integer triangles with perimeter `m`. -/
def tri (m : ℕ) : ℕ :=
  ((range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).filter (fun t : ℕ × ℕ × ℕ =>
    0 < t.2.2 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧ t.1 < t.2.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 = m)).card

lemma a_tri (n : ℕ) (hn : 4 ≤ n) : a n = tri (n * (n + 1) / 2) := by
  unfold a tri
  have h2 := half n
  have h20 : 4 * 5 ≤ n * (n + 1) := Nat.mul_le_mul hn (by omega)
  congr 1; ext ⟨x, y, z⟩
  simp only [mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨hb, h1, h2', h3, h4, hB⟩
    have := build_sum hB
    exact ⟨hb, h1, h2', h3, h4, by omega⟩
  · rintro ⟨hb, h1, h2', h3, h4, hs⟩
    refine ⟨hb, h1, h2', h3, h4, realize n x y z hs ?_⟩
    unfold Cnd; omega

lemma a_small (n : ℕ) (hn : n < 4) : a n = 0 := by
  classical
  unfold a
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro ⟨x, y, z⟩ - ⟨h1, h2, h3, h4, hB⟩
  have hs := build_sum hB
  have hc := no_two hB
  unfold Cnd at hc
  interval_cases n <;> omega

/-- Partitions of `s` into parts 1, 2, 3. -/
def Q (s : ℕ) : ℕ :=
  ((range (s + 1) ×ˢ range (s + 1) ×ˢ range (s + 1)).filter (fun t : ℕ × ℕ × ℕ =>
    t.1 + 2 * t.2.1 + 3 * t.2.2 = s)).card

lemma tri_odd (k : ℕ) : tri (2 * k + 3) = Q k := by
  unfold tri Q
  apply card_nbij' (fun t => (t.2.1 - t.2.2, t.1 - t.2.1, (t.2.1 + t.2.2 - t.1 - 1) / 2))
    (fun t => (2 * t.2.2 + t.2.1 + 1 + t.1 + t.2.1, 2 * t.2.2 + t.2.1 + 1 + t.1, 2 * t.2.2 + t.2.1 + 1))
  · rintro ⟨x, y, z⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h ⊢
    omega
  · rintro ⟨x, y, z⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h ⊢
    omega
  · rintro ⟨x, y, z⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq, Prod.mk.injEq, true_and, and_true] at h ⊢
    omega
  · rintro ⟨x, y, z⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq, Prod.mk.injEq, true_and, and_true] at h ⊢
    omega

lemma tri_even (k : ℕ) : tri (2 * k + 6) = Q k := by
  unfold tri Q
  apply card_nbij' (fun t => (t.2.1 - t.2.2, t.1 - t.2.1, (t.2.1 + t.2.2 - t.1 - 2) / 2))
    (fun t => (2 * t.2.2 + t.2.1 + 2 + t.1 + t.2.1, 2 * t.2.2 + t.2.1 + 2 + t.1, 2 * t.2.2 + t.2.1 + 2))
  · rintro ⟨x, y, z⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h ⊢
    omega
  · rintro ⟨x, y, z⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h ⊢
    omega
  · rintro ⟨x, y, z⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq, Prod.mk.injEq, true_and, and_true] at h ⊢
    omega
  · rintro ⟨x, y, z⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq, Prod.mk.injEq, true_and, and_true] at h ⊢
    omega


lemma Q_rec (s : ℕ) : Q (s + 6) = Q s + (s + 6) := by
  unfold Q
  rw [← card_filter_add_card_filter_not (fun t : ℕ × ℕ × ℕ => 2 ≤ t.2.2), filter_filter,
    filter_filter]
  congr 1
  · apply card_nbij' (fun t => (t.1, t.2.1, t.2.2 - 2)) (fun t => (t.1, t.2.1, t.2.2 + 2))
    · rintro ⟨x, y, z⟩ h
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h ⊢
      omega
    · rintro ⟨x, y, z⟩ h
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h ⊢
      omega
    · rintro ⟨x, y, z⟩ h
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq, Prod.mk.injEq, true_and, and_true] at h ⊢
      omega
    · rintro ⟨x, y, z⟩ h
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq, Prod.mk.injEq, true_and, and_true] at h ⊢
      omega
  · conv_rhs => rw [← card_range (s + 6)]
    apply card_nbij' (fun t => if t.2.2 = 0 then t.2.1 else (s + 6) / 2 + 1 + t.2.1)
      (fun i => if i ≤ (s + 6) / 2 then (s + 6 - 2 * i, i, 0) else
        (s + 3 - 2 * (i - (s + 6) / 2 - 1), i - (s + 6) / 2 - 1, 1))
    · rintro ⟨x, y, z⟩ h
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at h ⊢
      split_ifs <;> omega
    · intro i h
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at h ⊢
      split_ifs <;> simp only <;> omega
    · rintro ⟨x, y, z⟩ h
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h
      by_cases hz : z = 0
      · simp only [hz, if_true]
        rw [if_pos (by omega)]; simp only [Prod.mk.injEq, true_and, and_true]; omega
      · simp only [hz, if_false]
        rw [if_neg (by omega)]; simp only [Prod.mk.injEq, true_and, and_true]; omega
    · intro i h
      simp only [coe_range, Set.mem_Iio] at h
      dsimp only
      split_ifs with h1 h2 h2 <;> simp_all <;> omega

lemma Q_closed (r j : ℕ) : Q (6 * j + r) = 3 * j ^ 2 + (r + 3) * j + Q r := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 6 * (j + 1) + r = (6 * j + r) + 6 by ring, Q_rec, ih]; ring

lemma Q0 : Q 0 = 1 := by decide
lemma Q1 : Q 1 = 1 := by decide
lemma Q2 : Q 2 = 2 := by decide
lemma Q3 : Q 3 = 3 := by decide
lemma Q4 : Q 4 = 4 := by decide
lemma Q5 : Q 5 = 5 := by decide

lemma a_even (n j r : ℕ) (hn : 4 ≤ n) (h : n * (n + 1) = 2 * (2 * (6 * j + r) + 6)) :
    a n = 3 * j ^ 2 + (r + 3) * j + Q r := by
  rw [a_tri n hn, h, Nat.mul_div_cancel_left _ (by norm_num), tri_even, Q_closed]

lemma a_odd (n j r : ℕ) (hn : 4 ≤ n) (h : n * (n + 1) = 2 * (2 * (6 * j + r) + 3)) :
    a n = 3 * j ^ 2 + (r + 3) * j + Q r := by
  rw [a_tri n hn, h, Nat.mul_div_cancel_left _ (by norm_num), tri_odd, Q_closed]

end OMA.P160455

namespace OMA.P160455
open OMA.S_oeis_a160455
lemma H0 (q : ℕ) : (a (24 * q + 0 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 49 * (q : ℚ) + 24) ^ 2 + 6 * (24 * (q : ℚ) ^ 2 + 49 * (q : ℚ) + 24) + 3 := by
  rw [a_even (24 * q + 0 + 24) (24 * q ^ 2 + 49 * q + 24) 3 (by omega) (by ring), Q3]
  push_cast; ring

lemma H1 (q : ℕ) : (a (24 * q + 1 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 51 * (q : ℚ) + 26) ^ 2 + 8 * (24 * (q : ℚ) ^ 2 + 51 * (q : ℚ) + 26) + 5 := by
  rw [a_odd (24 * q + 1 + 24) (24 * q ^ 2 + 51 * q + 26) 5 (by omega) (by ring), Q5]
  push_cast; ring

lemma H2 (q : ℕ) : (a (24 * q + 2 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 53 * (q : ℚ) + 29) ^ 2 + 3 * (24 * (q : ℚ) ^ 2 + 53 * (q : ℚ) + 29) + 1 := by
  rw [a_odd (24 * q + 2 + 24) (24 * q ^ 2 + 53 * q + 29) 0 (by omega) (by ring), Q0]
  push_cast; ring

lemma H3 (q : ℕ) : (a (24 * q + 3 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 55 * (q : ℚ) + 31) ^ 2 + 3 * (24 * (q : ℚ) ^ 2 + 55 * (q : ℚ) + 31) + 1 := by
  rw [a_even (24 * q + 3 + 24) (24 * q ^ 2 + 55 * q + 31) 0 (by omega) (by ring), Q0]
  push_cast; ring

lemma H4 (q : ℕ) : (a (24 * q + 4 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 57 * (q : ℚ) + 33) ^ 2 + 5 * (24 * (q : ℚ) ^ 2 + 57 * (q : ℚ) + 33) + 2 := by
  rw [a_even (24 * q + 4 + 24) (24 * q ^ 2 + 57 * q + 33) 2 (by omega) (by ring), Q2]
  push_cast; ring

lemma H5 (q : ℕ) : (a (24 * q + 5 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 59 * (q : ℚ) + 36) ^ 2 + 3 * (24 * (q : ℚ) ^ 2 + 59 * (q : ℚ) + 36) + 1 := by
  rw [a_odd (24 * q + 5 + 24) (24 * q ^ 2 + 59 * q + 36) 0 (by omega) (by ring), Q0]
  push_cast; ring

lemma H6 (q : ℕ) : (a (24 * q + 6 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 61 * (q : ℚ) + 38) ^ 2 + 6 * (24 * (q : ℚ) ^ 2 + 61 * (q : ℚ) + 38) + 3 := by
  rw [a_odd (24 * q + 6 + 24) (24 * q ^ 2 + 61 * q + 38) 3 (by omega) (by ring), Q3]
  push_cast; ring

lemma H7 (q : ℕ) : (a (24 * q + 7 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 63 * (q : ℚ) + 40) ^ 2 + 8 * (24 * (q : ℚ) ^ 2 + 63 * (q : ℚ) + 40) + 5 := by
  rw [a_even (24 * q + 7 + 24) (24 * q ^ 2 + 63 * q + 40) 5 (by omega) (by ring), Q5]
  push_cast; ring

lemma H8 (q : ℕ) : (a (24 * q + 8 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 65 * (q : ℚ) + 43) ^ 2 + 6 * (24 * (q : ℚ) ^ 2 + 65 * (q : ℚ) + 43) + 3 := by
  rw [a_even (24 * q + 8 + 24) (24 * q ^ 2 + 65 * q + 43) 3 (by omega) (by ring), Q3]
  push_cast; ring

lemma H9 (q : ℕ) : (a (24 * q + 9 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 67 * (q : ℚ) + 46) ^ 2 + 6 * (24 * (q : ℚ) ^ 2 + 67 * (q : ℚ) + 46) + 3 := by
  rw [a_odd (24 * q + 9 + 24) (24 * q ^ 2 + 67 * q + 46) 3 (by omega) (by ring), Q3]
  push_cast; ring

lemma H10 (q : ℕ) : (a (24 * q + 10 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 69 * (q : ℚ) + 49) ^ 2 + 5 * (24 * (q : ℚ) ^ 2 + 69 * (q : ℚ) + 49) + 2 := by
  rw [a_odd (24 * q + 10 + 24) (24 * q ^ 2 + 69 * q + 49) 2 (by omega) (by ring), Q2]
  push_cast; ring

lemma H11 (q : ℕ) : (a (24 * q + 11 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 71 * (q : ℚ) + 52) ^ 2 + 3 * (24 * (q : ℚ) ^ 2 + 71 * (q : ℚ) + 52) + 1 := by
  rw [a_even (24 * q + 11 + 24) (24 * q ^ 2 + 71 * q + 52) 0 (by omega) (by ring), Q0]
  push_cast; ring

lemma H12 (q : ℕ) : (a (24 * q + 12 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 73 * (q : ℚ) + 55) ^ 2 + 3 * (24 * (q : ℚ) ^ 2 + 73 * (q : ℚ) + 55) + 1 := by
  rw [a_even (24 * q + 12 + 24) (24 * q ^ 2 + 73 * q + 55) 0 (by omega) (by ring), Q0]
  push_cast; ring

lemma H13 (q : ℕ) : (a (24 * q + 13 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 75 * (q : ℚ) + 58) ^ 2 + 5 * (24 * (q : ℚ) ^ 2 + 75 * (q : ℚ) + 58) + 2 := by
  rw [a_odd (24 * q + 13 + 24) (24 * q ^ 2 + 75 * q + 58) 2 (by omega) (by ring), Q2]
  push_cast; ring

lemma H14 (q : ℕ) : (a (24 * q + 14 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 77 * (q : ℚ) + 61) ^ 2 + 6 * (24 * (q : ℚ) ^ 2 + 77 * (q : ℚ) + 61) + 3 := by
  rw [a_odd (24 * q + 14 + 24) (24 * q ^ 2 + 77 * q + 61) 3 (by omega) (by ring), Q3]
  push_cast; ring

lemma H15 (q : ℕ) : (a (24 * q + 15 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 79 * (q : ℚ) + 64) ^ 2 + 6 * (24 * (q : ℚ) ^ 2 + 79 * (q : ℚ) + 64) + 3 := by
  rw [a_even (24 * q + 15 + 24) (24 * q ^ 2 + 79 * q + 64) 3 (by omega) (by ring), Q3]
  push_cast; ring

lemma H16 (q : ℕ) : (a (24 * q + 16 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 81 * (q : ℚ) + 67) ^ 2 + 8 * (24 * (q : ℚ) ^ 2 + 81 * (q : ℚ) + 67) + 5 := by
  rw [a_even (24 * q + 16 + 24) (24 * q ^ 2 + 81 * q + 67) 5 (by omega) (by ring), Q5]
  push_cast; ring

lemma H17 (q : ℕ) : (a (24 * q + 17 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 83 * (q : ℚ) + 71) ^ 2 + 6 * (24 * (q : ℚ) ^ 2 + 83 * (q : ℚ) + 71) + 3 := by
  rw [a_odd (24 * q + 17 + 24) (24 * q ^ 2 + 83 * q + 71) 3 (by omega) (by ring), Q3]
  push_cast; ring

lemma H18 (q : ℕ) : (a (24 * q + 18 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 85 * (q : ℚ) + 75) ^ 2 + 3 * (24 * (q : ℚ) ^ 2 + 85 * (q : ℚ) + 75) + 1 := by
  rw [a_odd (24 * q + 18 + 24) (24 * q ^ 2 + 85 * q + 75) 0 (by omega) (by ring), Q0]
  push_cast; ring

lemma H19 (q : ℕ) : (a (24 * q + 19 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 87 * (q : ℚ) + 78) ^ 2 + 5 * (24 * (q : ℚ) ^ 2 + 87 * (q : ℚ) + 78) + 2 := by
  rw [a_even (24 * q + 19 + 24) (24 * q ^ 2 + 87 * q + 78) 2 (by omega) (by ring), Q2]
  push_cast; ring

lemma H20 (q : ℕ) : (a (24 * q + 20 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 89 * (q : ℚ) + 82) ^ 2 + 3 * (24 * (q : ℚ) ^ 2 + 89 * (q : ℚ) + 82) + 1 := by
  rw [a_even (24 * q + 20 + 24) (24 * q ^ 2 + 89 * q + 82) 0 (by omega) (by ring), Q0]
  push_cast; ring

lemma H21 (q : ℕ) : (a (24 * q + 21 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 91 * (q : ℚ) + 86) ^ 2 + 3 * (24 * (q : ℚ) ^ 2 + 91 * (q : ℚ) + 86) + 1 := by
  rw [a_odd (24 * q + 21 + 24) (24 * q ^ 2 + 91 * q + 86) 0 (by omega) (by ring), Q0]
  push_cast; ring

lemma H22 (q : ℕ) : (a (24 * q + 22 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 93 * (q : ℚ) + 89) ^ 2 + 8 * (24 * (q : ℚ) ^ 2 + 93 * (q : ℚ) + 89) + 5 := by
  rw [a_odd (24 * q + 22 + 24) (24 * q ^ 2 + 93 * q + 89) 5 (by omega) (by ring), Q5]
  push_cast; ring

lemma H23 (q : ℕ) : (a (24 * q + 23 + 24) : ℚ) = 3 * (24 * (q : ℚ) ^ 2 + 95 * (q : ℚ) + 93) ^ 2 + 6 * (24 * (q : ℚ) ^ 2 + 95 * (q : ℚ) + 93) + 3 := by
  rw [a_even (24 * q + 23 + 24) (24 * q ^ 2 + 95 * q + 93) 3 (by omega) (by ring), Q3]
  push_cast; ring

lemma t0 : (a 0 : ℚ) = 0 := by
  rw [a_small 0 (by norm_num)]; norm_num

lemma t1 : (a 1 : ℚ) = 0 := by
  rw [a_small 1 (by norm_num)]; norm_num

lemma t2 : (a 2 : ℚ) = 0 := by
  rw [a_small 2 (by norm_num)]; norm_num

lemma t3 : (a 3 : ℚ) = 0 := by
  rw [a_small 3 (by norm_num)]; norm_num

lemma t4 : (a 4 : ℚ) = 2 := by
  rw [a_even 4 0 2 (by norm_num) (by norm_num), Q2]; norm_num

lemma t5 : (a 5 : ℚ) = 7 := by
  rw [a_odd 5 1 0 (by norm_num) (by norm_num), Q0]; norm_num

lemma t6 : (a 6 : ℚ) = 12 := by
  rw [a_odd 6 1 3 (by norm_num) (by norm_num), Q3]; norm_num

lemma t7 : (a 7 : ℚ) = 16 := by
  rw [a_even 7 1 5 (by norm_num) (by norm_num), Q5]; norm_num

lemma t8 : (a 8 : ℚ) = 27 := by
  rw [a_even 8 2 3 (by norm_num) (by norm_num), Q3]; norm_num

lemma t9 : (a 9 : ℚ) = 48 := by
  rw [a_odd 9 3 3 (by norm_num) (by norm_num), Q3]; norm_num

lemma t10 : (a 10 : ℚ) = 70 := by
  rw [a_odd 10 4 2 (by norm_num) (by norm_num), Q2]; norm_num

lemma t11 : (a 11 : ℚ) = 91 := by
  rw [a_even 11 5 0 (by norm_num) (by norm_num), Q0]; norm_num

lemma t12 : (a 12 : ℚ) = 127 := by
  rw [a_even 12 6 0 (by norm_num) (by norm_num), Q0]; norm_num

lemma t13 : (a 13 : ℚ) = 184 := by
  rw [a_odd 13 7 2 (by norm_num) (by norm_num), Q2]; norm_num

lemma t14 : (a 14 : ℚ) = 243 := by
  rw [a_odd 14 8 3 (by norm_num) (by norm_num), Q3]; norm_num

lemma t15 : (a 15 : ℚ) = 300 := by
  rw [a_even 15 9 3 (by norm_num) (by norm_num), Q3]; norm_num

lemma t16 : (a 16 : ℚ) = 385 := by
  rw [a_even 16 10 5 (by norm_num) (by norm_num), Q5]; norm_num

lemma t17 : (a 17 : ℚ) = 507 := by
  rw [a_odd 17 12 3 (by norm_num) (by norm_num), Q3]; norm_num

lemma t18 : (a 18 : ℚ) = 631 := by
  rw [a_odd 18 14 0 (by norm_num) (by norm_num), Q0]; norm_num

lemma t19 : (a 19 : ℚ) = 752 := by
  rw [a_even 19 15 2 (by norm_num) (by norm_num), Q2]; norm_num

lemma t20 : (a 20 : ℚ) = 919 := by
  rw [a_even 20 17 0 (by norm_num) (by norm_num), Q0]; norm_num

lemma t21 : (a 21 : ℚ) = 1141 := by
  rw [a_odd 21 19 0 (by norm_num) (by norm_num), Q0]; norm_num

lemma t22 : (a 22 : ℚ) = 1365 := by
  rw [a_odd 22 20 5 (by norm_num) (by norm_num), Q5]; norm_num

lemma t23 : (a 23 : ℚ) = 1587 := by
  rw [a_even 23 22 3 (by norm_num) (by norm_num), Q3]; norm_num

lemma t24 : (a 24 : ℚ) = 1875 := by
  rw [show (24 : ℕ) = 24 * 0 + 0 + 24 from rfl, H0]; norm_num

lemma t25 : (a 25 : ℚ) = 2241 := by
  rw [show (25 : ℕ) = 24 * 0 + 1 + 24 from rfl, H1]; norm_num

lemma t26 : (a 26 : ℚ) = 2611 := by
  rw [show (26 : ℕ) = 24 * 0 + 2 + 24 from rfl, H2]; norm_num

lemma t27 : (a 27 : ℚ) = 2977 := by
  rw [show (27 : ℕ) = 24 * 0 + 3 + 24 from rfl, H3]; norm_num

lemma t28 : (a 28 : ℚ) = 3434 := by
  rw [show (28 : ℕ) = 24 * 0 + 4 + 24 from rfl, H4]; norm_num

lemma t29 : (a 29 : ℚ) = 3997 := by
  rw [show (29 : ℕ) = 24 * 0 + 5 + 24 from rfl, H5]; norm_num

lemma t30 : (a 30 : ℚ) = 4563 := by
  rw [show (30 : ℕ) = 24 * 0 + 6 + 24 from rfl, H6]; norm_num

lemma t31 : (a 31 : ℚ) = 5125 := by
  rw [show (31 : ℕ) = 24 * 0 + 7 + 24 from rfl, H7]; norm_num

lemma t32 : (a 32 : ℚ) = 5808 := by
  rw [show (32 : ℕ) = 24 * 0 + 8 + 24 from rfl, H8]; norm_num

lemma t33 : (a 33 : ℚ) = 6627 := by
  rw [show (33 : ℕ) = 24 * 0 + 9 + 24 from rfl, H9]; norm_num

lemma t34 : (a 34 : ℚ) = 7450 := by
  rw [show (34 : ℕ) = 24 * 0 + 10 + 24 from rfl, H10]; norm_num

lemma t35 : (a 35 : ℚ) = 8269 := by
  rw [show (35 : ℕ) = 24 * 0 + 11 + 24 from rfl, H11]; norm_num

lemma t36 : (a 36 : ℚ) = 9241 := by
  rw [show (36 : ℕ) = 24 * 0 + 12 + 24 from rfl, H12]; norm_num

lemma t37 : (a 37 : ℚ) = 10384 := by
  rw [show (37 : ℕ) = 24 * 0 + 13 + 24 from rfl, H13]; norm_num

lemma t38 : (a 38 : ℚ) = 11532 := by
  rw [show (38 : ℕ) = 24 * 0 + 14 + 24 from rfl, H14]; norm_num

lemma t39 : (a 39 : ℚ) = 12675 := by
  rw [show (39 : ℕ) = 24 * 0 + 15 + 24 from rfl, H15]; norm_num

lemma t40 : (a 40 : ℚ) = 14008 := by
  rw [show (40 : ℕ) = 24 * 0 + 16 + 24 from rfl, H16]; norm_num

lemma rec0 (q : ℕ) : (1 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (-4 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (9 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (-17 : ℚ) * (a (24 * q + 14 + 24) : ℚ) + (27 : ℚ) * (a (24 * q + 13 + 24) : ℚ) + (-37 : ℚ) * (a (24 * q + 12 + 24) : ℚ) + (47 : ℚ) * (a (24 * q + 11 + 24) : ℚ) + (-55 : ℚ) * (a (24 * q + 10 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 9 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 8 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 7 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 6 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 5 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 4 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 3 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 2 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 1 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 0 + 24) : ℚ) = 0 := by
  rw [H17 q, H16 q, H15 q, H14 q, H13 q, H12 q, H11 q, H10 q, H9 q, H8 q, H7 q, H6 q, H5 q, H4 q, H3 q, H2 q, H1 q, H0 q]
  push_cast; ring

lemma rec1 (q : ℕ) : (1 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (-4 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (9 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (-17 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (27 : ℚ) * (a (24 * q + 14 + 24) : ℚ) + (-37 : ℚ) * (a (24 * q + 13 + 24) : ℚ) + (47 : ℚ) * (a (24 * q + 12 + 24) : ℚ) + (-55 : ℚ) * (a (24 * q + 11 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 10 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 9 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 8 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 7 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 6 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 5 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 4 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 3 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 2 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 1 + 24) : ℚ) = 0 := by
  rw [H18 q, H17 q, H16 q, H15 q, H14 q, H13 q, H12 q, H11 q, H10 q, H9 q, H8 q, H7 q, H6 q, H5 q, H4 q, H3 q, H2 q, H1 q]
  push_cast; ring

lemma rec2 (q : ℕ) : (1 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (-4 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (9 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (-17 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (27 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (-37 : ℚ) * (a (24 * q + 14 + 24) : ℚ) + (47 : ℚ) * (a (24 * q + 13 + 24) : ℚ) + (-55 : ℚ) * (a (24 * q + 12 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 11 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 10 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 9 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 8 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 7 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 6 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 5 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 4 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 3 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 2 + 24) : ℚ) = 0 := by
  rw [H19 q, H18 q, H17 q, H16 q, H15 q, H14 q, H13 q, H12 q, H11 q, H10 q, H9 q, H8 q, H7 q, H6 q, H5 q, H4 q, H3 q, H2 q]
  push_cast; ring

lemma rec3 (q : ℕ) : (1 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (-4 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (9 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (-17 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (27 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (-37 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (47 : ℚ) * (a (24 * q + 14 + 24) : ℚ) + (-55 : ℚ) * (a (24 * q + 13 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 12 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 11 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 10 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 9 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 8 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 7 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 6 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 5 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 4 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 3 + 24) : ℚ) = 0 := by
  rw [H20 q, H19 q, H18 q, H17 q, H16 q, H15 q, H14 q, H13 q, H12 q, H11 q, H10 q, H9 q, H8 q, H7 q, H6 q, H5 q, H4 q, H3 q]
  push_cast; ring

lemma rec4 (q : ℕ) : (1 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (-4 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (9 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (-17 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (27 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (-37 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (47 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (-55 : ℚ) * (a (24 * q + 14 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 13 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 12 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 11 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 10 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 9 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 8 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 7 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 6 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 5 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 4 + 24) : ℚ) = 0 := by
  rw [H21 q, H20 q, H19 q, H18 q, H17 q, H16 q, H15 q, H14 q, H13 q, H12 q, H11 q, H10 q, H9 q, H8 q, H7 q, H6 q, H5 q, H4 q]
  push_cast; ring

lemma rec5 (q : ℕ) : (1 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (-4 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (9 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (-17 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (27 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (-37 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (47 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (-55 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 14 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 13 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 12 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 11 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 10 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 9 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 8 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 7 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 6 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 5 + 24) : ℚ) = 0 := by
  rw [H22 q, H21 q, H20 q, H19 q, H18 q, H17 q, H16 q, H15 q, H14 q, H13 q, H12 q, H11 q, H10 q, H9 q, H8 q, H7 q, H6 q, H5 q]
  push_cast; ring

lemma rec6 (q : ℕ) : (1 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (-4 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (9 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (-17 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (27 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (-37 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (47 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (-55 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 14 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 13 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 12 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 11 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 10 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 9 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 8 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 7 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 6 + 24) : ℚ) = 0 := by
  rw [H23 q, H22 q, H21 q, H20 q, H19 q, H18 q, H17 q, H16 q, H15 q, H14 q, H13 q, H12 q, H11 q, H10 q, H9 q, H8 q, H7 q, H6 q]
  push_cast; ring

lemma rec7 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (-4 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (9 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (-17 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (27 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (-37 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (47 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (-55 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 14 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 13 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 12 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 11 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 10 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 9 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 8 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 7 + 24) : ℚ) = 0 := by
  rw [H0 (q + 1), H23 q, H22 q, H21 q, H20 q, H19 q, H18 q, H17 q, H16 q, H15 q, H14 q, H13 q, H12 q, H11 q, H10 q, H9 q, H8 q, H7 q]
  push_cast; ring

lemma rec8 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (9 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (-17 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (27 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (-37 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (47 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (-55 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 14 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 13 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 12 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 11 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 10 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 9 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 8 + 24) : ℚ) = 0 := by
  rw [H1 (q + 1), H0 (q + 1), H23 q, H22 q, H21 q, H20 q, H19 q, H18 q, H17 q, H16 q, H15 q, H14 q, H13 q, H12 q, H11 q, H10 q, H9 q, H8 q]
  push_cast; ring

lemma rec9 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (-17 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (27 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (-37 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (47 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (-55 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 14 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 13 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 12 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 11 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 10 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 9 + 24) : ℚ) = 0 := by
  rw [H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q, H22 q, H21 q, H20 q, H19 q, H18 q, H17 q, H16 q, H15 q, H14 q, H13 q, H12 q, H11 q, H10 q, H9 q]
  push_cast; ring

lemma rec10 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 3 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (-17 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (27 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (-37 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (47 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (-55 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 14 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 13 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 12 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 11 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 10 + 24) : ℚ) = 0 := by
  rw [H3 (q + 1), H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q, H22 q, H21 q, H20 q, H19 q, H18 q, H17 q, H16 q, H15 q, H14 q, H13 q, H12 q, H11 q, H10 q]
  push_cast; ring

lemma rec11 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 4 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 3 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (-17 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (27 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (-37 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (47 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (-55 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 14 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 13 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 12 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 11 + 24) : ℚ) = 0 := by
  rw [H4 (q + 1), H3 (q + 1), H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q, H22 q, H21 q, H20 q, H19 q, H18 q, H17 q, H16 q, H15 q, H14 q, H13 q, H12 q, H11 q]
  push_cast; ring

lemma rec12 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 5 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 4 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 3 + 24) : ℚ) + (-17 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (27 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (-37 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (47 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (-55 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 14 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 13 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 12 + 24) : ℚ) = 0 := by
  rw [H5 (q + 1), H4 (q + 1), H3 (q + 1), H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q, H22 q, H21 q, H20 q, H19 q, H18 q, H17 q, H16 q, H15 q, H14 q, H13 q, H12 q]
  push_cast; ring

lemma rec13 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 6 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 5 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 4 + 24) : ℚ) + (-17 : ℚ) * (a (24 * (q + 1) + 3 + 24) : ℚ) + (27 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (-37 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (47 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (-55 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 14 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 13 + 24) : ℚ) = 0 := by
  rw [H6 (q + 1), H5 (q + 1), H4 (q + 1), H3 (q + 1), H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q, H22 q, H21 q, H20 q, H19 q, H18 q, H17 q, H16 q, H15 q, H14 q, H13 q]
  push_cast; ring

lemma rec14 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 7 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 6 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 5 + 24) : ℚ) + (-17 : ℚ) * (a (24 * (q + 1) + 4 + 24) : ℚ) + (27 : ℚ) * (a (24 * (q + 1) + 3 + 24) : ℚ) + (-37 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (47 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (-55 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (59 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 15 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 14 + 24) : ℚ) = 0 := by
  rw [H7 (q + 1), H6 (q + 1), H5 (q + 1), H4 (q + 1), H3 (q + 1), H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q, H22 q, H21 q, H20 q, H19 q, H18 q, H17 q, H16 q, H15 q, H14 q]
  push_cast; ring

lemma rec15 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 8 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 7 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 6 + 24) : ℚ) + (-17 : ℚ) * (a (24 * (q + 1) + 5 + 24) : ℚ) + (27 : ℚ) * (a (24 * (q + 1) + 4 + 24) : ℚ) + (-37 : ℚ) * (a (24 * (q + 1) + 3 + 24) : ℚ) + (47 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (-55 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (59 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (-59 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 16 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 15 + 24) : ℚ) = 0 := by
  rw [H8 (q + 1), H7 (q + 1), H6 (q + 1), H5 (q + 1), H4 (q + 1), H3 (q + 1), H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q, H22 q, H21 q, H20 q, H19 q, H18 q, H17 q, H16 q, H15 q]
  push_cast; ring

lemma rec16 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 9 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 8 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 7 + 24) : ℚ) + (-17 : ℚ) * (a (24 * (q + 1) + 6 + 24) : ℚ) + (27 : ℚ) * (a (24 * (q + 1) + 5 + 24) : ℚ) + (-37 : ℚ) * (a (24 * (q + 1) + 4 + 24) : ℚ) + (47 : ℚ) * (a (24 * (q + 1) + 3 + 24) : ℚ) + (-55 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (59 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (-59 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (55 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 17 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 16 + 24) : ℚ) = 0 := by
  rw [H9 (q + 1), H8 (q + 1), H7 (q + 1), H6 (q + 1), H5 (q + 1), H4 (q + 1), H3 (q + 1), H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q, H22 q, H21 q, H20 q, H19 q, H18 q, H17 q, H16 q]
  push_cast; ring

lemma rec17 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 10 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 9 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 8 + 24) : ℚ) + (-17 : ℚ) * (a (24 * (q + 1) + 7 + 24) : ℚ) + (27 : ℚ) * (a (24 * (q + 1) + 6 + 24) : ℚ) + (-37 : ℚ) * (a (24 * (q + 1) + 5 + 24) : ℚ) + (47 : ℚ) * (a (24 * (q + 1) + 4 + 24) : ℚ) + (-55 : ℚ) * (a (24 * (q + 1) + 3 + 24) : ℚ) + (59 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (-59 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (55 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (-47 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 18 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 17 + 24) : ℚ) = 0 := by
  rw [H10 (q + 1), H9 (q + 1), H8 (q + 1), H7 (q + 1), H6 (q + 1), H5 (q + 1), H4 (q + 1), H3 (q + 1), H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q, H22 q, H21 q, H20 q, H19 q, H18 q, H17 q]
  push_cast; ring

lemma rec18 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 11 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 10 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 9 + 24) : ℚ) + (-17 : ℚ) * (a (24 * (q + 1) + 8 + 24) : ℚ) + (27 : ℚ) * (a (24 * (q + 1) + 7 + 24) : ℚ) + (-37 : ℚ) * (a (24 * (q + 1) + 6 + 24) : ℚ) + (47 : ℚ) * (a (24 * (q + 1) + 5 + 24) : ℚ) + (-55 : ℚ) * (a (24 * (q + 1) + 4 + 24) : ℚ) + (59 : ℚ) * (a (24 * (q + 1) + 3 + 24) : ℚ) + (-59 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (55 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (-47 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (37 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 19 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 18 + 24) : ℚ) = 0 := by
  rw [H11 (q + 1), H10 (q + 1), H9 (q + 1), H8 (q + 1), H7 (q + 1), H6 (q + 1), H5 (q + 1), H4 (q + 1), H3 (q + 1), H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q, H22 q, H21 q, H20 q, H19 q, H18 q]
  push_cast; ring

lemma rec19 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 12 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 11 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 10 + 24) : ℚ) + (-17 : ℚ) * (a (24 * (q + 1) + 9 + 24) : ℚ) + (27 : ℚ) * (a (24 * (q + 1) + 8 + 24) : ℚ) + (-37 : ℚ) * (a (24 * (q + 1) + 7 + 24) : ℚ) + (47 : ℚ) * (a (24 * (q + 1) + 6 + 24) : ℚ) + (-55 : ℚ) * (a (24 * (q + 1) + 5 + 24) : ℚ) + (59 : ℚ) * (a (24 * (q + 1) + 4 + 24) : ℚ) + (-59 : ℚ) * (a (24 * (q + 1) + 3 + 24) : ℚ) + (55 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (-47 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (37 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (-27 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 20 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 19 + 24) : ℚ) = 0 := by
  rw [H12 (q + 1), H11 (q + 1), H10 (q + 1), H9 (q + 1), H8 (q + 1), H7 (q + 1), H6 (q + 1), H5 (q + 1), H4 (q + 1), H3 (q + 1), H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q, H22 q, H21 q, H20 q, H19 q]
  push_cast; ring

lemma rec20 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 13 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 12 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 11 + 24) : ℚ) + (-17 : ℚ) * (a (24 * (q + 1) + 10 + 24) : ℚ) + (27 : ℚ) * (a (24 * (q + 1) + 9 + 24) : ℚ) + (-37 : ℚ) * (a (24 * (q + 1) + 8 + 24) : ℚ) + (47 : ℚ) * (a (24 * (q + 1) + 7 + 24) : ℚ) + (-55 : ℚ) * (a (24 * (q + 1) + 6 + 24) : ℚ) + (59 : ℚ) * (a (24 * (q + 1) + 5 + 24) : ℚ) + (-59 : ℚ) * (a (24 * (q + 1) + 4 + 24) : ℚ) + (55 : ℚ) * (a (24 * (q + 1) + 3 + 24) : ℚ) + (-47 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (37 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (-27 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (17 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 21 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 20 + 24) : ℚ) = 0 := by
  rw [H13 (q + 1), H12 (q + 1), H11 (q + 1), H10 (q + 1), H9 (q + 1), H8 (q + 1), H7 (q + 1), H6 (q + 1), H5 (q + 1), H4 (q + 1), H3 (q + 1), H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q, H22 q, H21 q, H20 q]
  push_cast; ring

lemma rec21 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 14 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 13 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 12 + 24) : ℚ) + (-17 : ℚ) * (a (24 * (q + 1) + 11 + 24) : ℚ) + (27 : ℚ) * (a (24 * (q + 1) + 10 + 24) : ℚ) + (-37 : ℚ) * (a (24 * (q + 1) + 9 + 24) : ℚ) + (47 : ℚ) * (a (24 * (q + 1) + 8 + 24) : ℚ) + (-55 : ℚ) * (a (24 * (q + 1) + 7 + 24) : ℚ) + (59 : ℚ) * (a (24 * (q + 1) + 6 + 24) : ℚ) + (-59 : ℚ) * (a (24 * (q + 1) + 5 + 24) : ℚ) + (55 : ℚ) * (a (24 * (q + 1) + 4 + 24) : ℚ) + (-47 : ℚ) * (a (24 * (q + 1) + 3 + 24) : ℚ) + (37 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (-27 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (17 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (-9 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 22 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 21 + 24) : ℚ) = 0 := by
  rw [H14 (q + 1), H13 (q + 1), H12 (q + 1), H11 (q + 1), H10 (q + 1), H9 (q + 1), H8 (q + 1), H7 (q + 1), H6 (q + 1), H5 (q + 1), H4 (q + 1), H3 (q + 1), H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q, H22 q, H21 q]
  push_cast; ring

lemma rec22 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 15 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 14 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 13 + 24) : ℚ) + (-17 : ℚ) * (a (24 * (q + 1) + 12 + 24) : ℚ) + (27 : ℚ) * (a (24 * (q + 1) + 11 + 24) : ℚ) + (-37 : ℚ) * (a (24 * (q + 1) + 10 + 24) : ℚ) + (47 : ℚ) * (a (24 * (q + 1) + 9 + 24) : ℚ) + (-55 : ℚ) * (a (24 * (q + 1) + 8 + 24) : ℚ) + (59 : ℚ) * (a (24 * (q + 1) + 7 + 24) : ℚ) + (-59 : ℚ) * (a (24 * (q + 1) + 6 + 24) : ℚ) + (55 : ℚ) * (a (24 * (q + 1) + 5 + 24) : ℚ) + (-47 : ℚ) * (a (24 * (q + 1) + 4 + 24) : ℚ) + (37 : ℚ) * (a (24 * (q + 1) + 3 + 24) : ℚ) + (-27 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (17 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (-9 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (4 : ℚ) * (a (24 * q + 23 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 22 + 24) : ℚ) = 0 := by
  rw [H15 (q + 1), H14 (q + 1), H13 (q + 1), H12 (q + 1), H11 (q + 1), H10 (q + 1), H9 (q + 1), H8 (q + 1), H7 (q + 1), H6 (q + 1), H5 (q + 1), H4 (q + 1), H3 (q + 1), H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q, H22 q]
  push_cast; ring

lemma rec23 (q : ℕ) : (1 : ℚ) * (a (24 * (q + 1) + 16 + 24) : ℚ) + (-4 : ℚ) * (a (24 * (q + 1) + 15 + 24) : ℚ) + (9 : ℚ) * (a (24 * (q + 1) + 14 + 24) : ℚ) + (-17 : ℚ) * (a (24 * (q + 1) + 13 + 24) : ℚ) + (27 : ℚ) * (a (24 * (q + 1) + 12 + 24) : ℚ) + (-37 : ℚ) * (a (24 * (q + 1) + 11 + 24) : ℚ) + (47 : ℚ) * (a (24 * (q + 1) + 10 + 24) : ℚ) + (-55 : ℚ) * (a (24 * (q + 1) + 9 + 24) : ℚ) + (59 : ℚ) * (a (24 * (q + 1) + 8 + 24) : ℚ) + (-59 : ℚ) * (a (24 * (q + 1) + 7 + 24) : ℚ) + (55 : ℚ) * (a (24 * (q + 1) + 6 + 24) : ℚ) + (-47 : ℚ) * (a (24 * (q + 1) + 5 + 24) : ℚ) + (37 : ℚ) * (a (24 * (q + 1) + 4 + 24) : ℚ) + (-27 : ℚ) * (a (24 * (q + 1) + 3 + 24) : ℚ) + (17 : ℚ) * (a (24 * (q + 1) + 2 + 24) : ℚ) + (-9 : ℚ) * (a (24 * (q + 1) + 1 + 24) : ℚ) + (4 : ℚ) * (a (24 * (q + 1) + 0 + 24) : ℚ) + (-1 : ℚ) * (a (24 * q + 23 + 24) : ℚ) = 0 := by
  rw [H16 (q + 1), H15 (q + 1), H14 (q + 1), H13 (q + 1), H12 (q + 1), H11 (q + 1), H10 (q + 1), H9 (q + 1), H8 (q + 1), H7 (q + 1), H6 (q + 1), H5 (q + 1), H4 (q + 1), H3 (q + 1), H2 (q + 1), H1 (q + 1), H0 (q + 1), H23 q]
  push_cast; ring

end OMA.P160455

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a160455.main := by
  ext m
  have hX : ((1 - X) ^ 5 * (1 + X ^ 2) ^ 3 * (1 + X + X ^ 2) * (1 + X ^ 4) : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (-4 : ℚ) * X ^ 1 + C (9 : ℚ) * X ^ 2 + C (-17 : ℚ) * X ^ 3 + C (27 : ℚ) * X ^ 4 + C (-37 : ℚ) * X ^ 5 + C (47 : ℚ) * X ^ 6 + C (-55 : ℚ) * X ^ 7 + C (59 : ℚ) * X ^ 8 + C (-59 : ℚ) * X ^ 9 + C (55 : ℚ) * X ^ 10 + C (-47 : ℚ) * X ^ 11 + C (37 : ℚ) * X ^ 12 + C (-27 : ℚ) * X ^ 13 + C (17 : ℚ) * X ^ 14 + C (-9 : ℚ) * X ^ 15 + C (4 : ℚ) * X ^ 16 + C (-1 : ℚ) * X ^ 17 := by
    simp only [map_neg, map_one, map_ofNat, map_natCast]; ring
  rw [hX]
  have hN : (X ^ 4 * (2 - X + 2 * X ^ 2 - 3 * X ^ 3 + 6 * X ^ 4 - 5 * X ^ 5 + 8 * X ^ 6 - 9 * X ^ 7 + 11 * X ^ 8 - 11 * X ^ 9 + 11 * X ^ 10 - 10 * X ^ 11 + 10 * X ^ 12 - 8 * X ^ 13 + 5 * X ^ 14 - 3 * X ^ 15 + X ^ 16) : PowerSeries ℚ) = X ^ 4 * C (2 : ℚ) + X ^ 5 * C (-1 : ℚ) + X ^ 6 * C (2 : ℚ) + X ^ 7 * C (-3 : ℚ) + X ^ 8 * C (6 : ℚ) + X ^ 9 * C (-5 : ℚ) + X ^ 10 * C (8 : ℚ) + X ^ 11 * C (-9 : ℚ) + X ^ 12 * C (11 : ℚ) + X ^ 13 * C (-11 : ℚ) + X ^ 14 * C (11 : ℚ) + X ^ 15 * C (-10 : ℚ) + X ^ 16 * C (10 : ℚ) + X ^ 17 * C (-8 : ℚ) + X ^ 18 * C (5 : ℚ) + X ^ 19 * C (-3 : ℚ) + X ^ 20 * C (1 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hN]
  simp only [mul_add, map_add, coeff_mk, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mul_C, coeff_X,
    Nat.zero_le, if_true, Nat.sub_zero]
  rcases Nat.lt_or_ge m 41 with hm | hm
  · interval_cases m <;> norm_num only [OMA.P160455.t0, OMA.P160455.t1, OMA.P160455.t2, OMA.P160455.t3, OMA.P160455.t4, OMA.P160455.t5, OMA.P160455.t6, OMA.P160455.t7, OMA.P160455.t8, OMA.P160455.t9, OMA.P160455.t10, OMA.P160455.t11, OMA.P160455.t12, OMA.P160455.t13, OMA.P160455.t14, OMA.P160455.t15, OMA.P160455.t16, OMA.P160455.t17, OMA.P160455.t18, OMA.P160455.t19, OMA.P160455.t20, OMA.P160455.t21, OMA.P160455.t22, OMA.P160455.t23, OMA.P160455.t24, OMA.P160455.t25, OMA.P160455.t26, OMA.P160455.t27, OMA.P160455.t28, OMA.P160455.t29, OMA.P160455.t30, OMA.P160455.t31, OMA.P160455.t32, OMA.P160455.t33, OMA.P160455.t34, OMA.P160455.t35, OMA.P160455.t36, OMA.P160455.t37, OMA.P160455.t38, OMA.P160455.t39, OMA.P160455.t40, if_true, if_false, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
  · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 24 ∧ m = 24 * q + r + 41 := ⟨(m - 41) / 24, (m - 41) % 24, Nat.mod_lt _ (by norm_num), by omega⟩
    simp only [if_pos (show 1 ≤ 24 * q + r + 41 by omega), if_pos (show 2 ≤ 24 * q + r + 41 by omega), if_pos (show 3 ≤ 24 * q + r + 41 by omega), if_pos (show 4 ≤ 24 * q + r + 41 by omega), if_pos (show 5 ≤ 24 * q + r + 41 by omega), if_pos (show 6 ≤ 24 * q + r + 41 by omega), if_pos (show 7 ≤ 24 * q + r + 41 by omega), if_pos (show 8 ≤ 24 * q + r + 41 by omega), if_pos (show 9 ≤ 24 * q + r + 41 by omega), if_pos (show 10 ≤ 24 * q + r + 41 by omega), if_pos (show 11 ≤ 24 * q + r + 41 by omega), if_pos (show 12 ≤ 24 * q + r + 41 by omega), if_pos (show 13 ≤ 24 * q + r + 41 by omega), if_pos (show 14 ≤ 24 * q + r + 41 by omega), if_pos (show 15 ≤ 24 * q + r + 41 by omega), if_pos (show 16 ≤ 24 * q + r + 41 by omega), if_pos (show 17 ≤ 24 * q + r + 41 by omega)]
    try simp only [if_neg (show ¬ (24 * q + r + 41 = 4) by omega), if_neg (show ¬ (24 * q + r + 41 = 5) by omega), if_neg (show ¬ (24 * q + r + 41 = 6) by omega), if_neg (show ¬ (24 * q + r + 41 = 7) by omega), if_neg (show ¬ (24 * q + r + 41 = 8) by omega), if_neg (show ¬ (24 * q + r + 41 = 9) by omega), if_neg (show ¬ (24 * q + r + 41 = 10) by omega), if_neg (show ¬ (24 * q + r + 41 = 11) by omega), if_neg (show ¬ (24 * q + r + 41 = 12) by omega), if_neg (show ¬ (24 * q + r + 41 = 13) by omega), if_neg (show ¬ (24 * q + r + 41 = 14) by omega), if_neg (show ¬ (24 * q + r + 41 = 15) by omega), if_neg (show ¬ (24 * q + r + 41 = 16) by omega), if_neg (show ¬ (24 * q + r + 41 = 17) by omega), if_neg (show ¬ (24 * q + r + 41 = 18) by omega), if_neg (show ¬ (24 * q + r + 41 = 19) by omega), if_neg (show ¬ (24 * q + r + 41 = 20) by omega)]
    try simp only [zero_add, add_zero, sub_zero, mul_zero]
    interval_cases r
    · rw [show 24 * q + 0 + 41 - 17 = 24 * q + 0 + 24 by omega, show 24 * q + 0 + 41 - 16 = 24 * q + 1 + 24 by omega, show 24 * q + 0 + 41 - 15 = 24 * q + 2 + 24 by omega, show 24 * q + 0 + 41 - 14 = 24 * q + 3 + 24 by omega, show 24 * q + 0 + 41 - 13 = 24 * q + 4 + 24 by omega, show 24 * q + 0 + 41 - 12 = 24 * q + 5 + 24 by omega, show 24 * q + 0 + 41 - 11 = 24 * q + 6 + 24 by omega, show 24 * q + 0 + 41 - 10 = 24 * q + 7 + 24 by omega, show 24 * q + 0 + 41 - 9 = 24 * q + 8 + 24 by omega, show 24 * q + 0 + 41 - 8 = 24 * q + 9 + 24 by omega, show 24 * q + 0 + 41 - 7 = 24 * q + 10 + 24 by omega, show 24 * q + 0 + 41 - 6 = 24 * q + 11 + 24 by omega, show 24 * q + 0 + 41 - 5 = 24 * q + 12 + 24 by omega, show 24 * q + 0 + 41 - 4 = 24 * q + 13 + 24 by omega, show 24 * q + 0 + 41 - 3 = 24 * q + 14 + 24 by omega, show 24 * q + 0 + 41 - 2 = 24 * q + 15 + 24 by omega, show 24 * q + 0 + 41 - 1 = 24 * q + 16 + 24 by omega, show 24 * q + 0 + 41 = 24 * q + 17 + 24 by omega]
      linear_combination OMA.P160455.rec0 q
    · rw [show 24 * q + 1 + 41 - 17 = 24 * q + 1 + 24 by omega, show 24 * q + 1 + 41 - 16 = 24 * q + 2 + 24 by omega, show 24 * q + 1 + 41 - 15 = 24 * q + 3 + 24 by omega, show 24 * q + 1 + 41 - 14 = 24 * q + 4 + 24 by omega, show 24 * q + 1 + 41 - 13 = 24 * q + 5 + 24 by omega, show 24 * q + 1 + 41 - 12 = 24 * q + 6 + 24 by omega, show 24 * q + 1 + 41 - 11 = 24 * q + 7 + 24 by omega, show 24 * q + 1 + 41 - 10 = 24 * q + 8 + 24 by omega, show 24 * q + 1 + 41 - 9 = 24 * q + 9 + 24 by omega, show 24 * q + 1 + 41 - 8 = 24 * q + 10 + 24 by omega, show 24 * q + 1 + 41 - 7 = 24 * q + 11 + 24 by omega, show 24 * q + 1 + 41 - 6 = 24 * q + 12 + 24 by omega, show 24 * q + 1 + 41 - 5 = 24 * q + 13 + 24 by omega, show 24 * q + 1 + 41 - 4 = 24 * q + 14 + 24 by omega, show 24 * q + 1 + 41 - 3 = 24 * q + 15 + 24 by omega, show 24 * q + 1 + 41 - 2 = 24 * q + 16 + 24 by omega, show 24 * q + 1 + 41 - 1 = 24 * q + 17 + 24 by omega, show 24 * q + 1 + 41 = 24 * q + 18 + 24 by omega]
      linear_combination OMA.P160455.rec1 q
    · rw [show 24 * q + 2 + 41 - 17 = 24 * q + 2 + 24 by omega, show 24 * q + 2 + 41 - 16 = 24 * q + 3 + 24 by omega, show 24 * q + 2 + 41 - 15 = 24 * q + 4 + 24 by omega, show 24 * q + 2 + 41 - 14 = 24 * q + 5 + 24 by omega, show 24 * q + 2 + 41 - 13 = 24 * q + 6 + 24 by omega, show 24 * q + 2 + 41 - 12 = 24 * q + 7 + 24 by omega, show 24 * q + 2 + 41 - 11 = 24 * q + 8 + 24 by omega, show 24 * q + 2 + 41 - 10 = 24 * q + 9 + 24 by omega, show 24 * q + 2 + 41 - 9 = 24 * q + 10 + 24 by omega, show 24 * q + 2 + 41 - 8 = 24 * q + 11 + 24 by omega, show 24 * q + 2 + 41 - 7 = 24 * q + 12 + 24 by omega, show 24 * q + 2 + 41 - 6 = 24 * q + 13 + 24 by omega, show 24 * q + 2 + 41 - 5 = 24 * q + 14 + 24 by omega, show 24 * q + 2 + 41 - 4 = 24 * q + 15 + 24 by omega, show 24 * q + 2 + 41 - 3 = 24 * q + 16 + 24 by omega, show 24 * q + 2 + 41 - 2 = 24 * q + 17 + 24 by omega, show 24 * q + 2 + 41 - 1 = 24 * q + 18 + 24 by omega, show 24 * q + 2 + 41 = 24 * q + 19 + 24 by omega]
      linear_combination OMA.P160455.rec2 q
    · rw [show 24 * q + 3 + 41 - 17 = 24 * q + 3 + 24 by omega, show 24 * q + 3 + 41 - 16 = 24 * q + 4 + 24 by omega, show 24 * q + 3 + 41 - 15 = 24 * q + 5 + 24 by omega, show 24 * q + 3 + 41 - 14 = 24 * q + 6 + 24 by omega, show 24 * q + 3 + 41 - 13 = 24 * q + 7 + 24 by omega, show 24 * q + 3 + 41 - 12 = 24 * q + 8 + 24 by omega, show 24 * q + 3 + 41 - 11 = 24 * q + 9 + 24 by omega, show 24 * q + 3 + 41 - 10 = 24 * q + 10 + 24 by omega, show 24 * q + 3 + 41 - 9 = 24 * q + 11 + 24 by omega, show 24 * q + 3 + 41 - 8 = 24 * q + 12 + 24 by omega, show 24 * q + 3 + 41 - 7 = 24 * q + 13 + 24 by omega, show 24 * q + 3 + 41 - 6 = 24 * q + 14 + 24 by omega, show 24 * q + 3 + 41 - 5 = 24 * q + 15 + 24 by omega, show 24 * q + 3 + 41 - 4 = 24 * q + 16 + 24 by omega, show 24 * q + 3 + 41 - 3 = 24 * q + 17 + 24 by omega, show 24 * q + 3 + 41 - 2 = 24 * q + 18 + 24 by omega, show 24 * q + 3 + 41 - 1 = 24 * q + 19 + 24 by omega, show 24 * q + 3 + 41 = 24 * q + 20 + 24 by omega]
      linear_combination OMA.P160455.rec3 q
    · rw [show 24 * q + 4 + 41 - 17 = 24 * q + 4 + 24 by omega, show 24 * q + 4 + 41 - 16 = 24 * q + 5 + 24 by omega, show 24 * q + 4 + 41 - 15 = 24 * q + 6 + 24 by omega, show 24 * q + 4 + 41 - 14 = 24 * q + 7 + 24 by omega, show 24 * q + 4 + 41 - 13 = 24 * q + 8 + 24 by omega, show 24 * q + 4 + 41 - 12 = 24 * q + 9 + 24 by omega, show 24 * q + 4 + 41 - 11 = 24 * q + 10 + 24 by omega, show 24 * q + 4 + 41 - 10 = 24 * q + 11 + 24 by omega, show 24 * q + 4 + 41 - 9 = 24 * q + 12 + 24 by omega, show 24 * q + 4 + 41 - 8 = 24 * q + 13 + 24 by omega, show 24 * q + 4 + 41 - 7 = 24 * q + 14 + 24 by omega, show 24 * q + 4 + 41 - 6 = 24 * q + 15 + 24 by omega, show 24 * q + 4 + 41 - 5 = 24 * q + 16 + 24 by omega, show 24 * q + 4 + 41 - 4 = 24 * q + 17 + 24 by omega, show 24 * q + 4 + 41 - 3 = 24 * q + 18 + 24 by omega, show 24 * q + 4 + 41 - 2 = 24 * q + 19 + 24 by omega, show 24 * q + 4 + 41 - 1 = 24 * q + 20 + 24 by omega, show 24 * q + 4 + 41 = 24 * q + 21 + 24 by omega]
      linear_combination OMA.P160455.rec4 q
    · rw [show 24 * q + 5 + 41 - 17 = 24 * q + 5 + 24 by omega, show 24 * q + 5 + 41 - 16 = 24 * q + 6 + 24 by omega, show 24 * q + 5 + 41 - 15 = 24 * q + 7 + 24 by omega, show 24 * q + 5 + 41 - 14 = 24 * q + 8 + 24 by omega, show 24 * q + 5 + 41 - 13 = 24 * q + 9 + 24 by omega, show 24 * q + 5 + 41 - 12 = 24 * q + 10 + 24 by omega, show 24 * q + 5 + 41 - 11 = 24 * q + 11 + 24 by omega, show 24 * q + 5 + 41 - 10 = 24 * q + 12 + 24 by omega, show 24 * q + 5 + 41 - 9 = 24 * q + 13 + 24 by omega, show 24 * q + 5 + 41 - 8 = 24 * q + 14 + 24 by omega, show 24 * q + 5 + 41 - 7 = 24 * q + 15 + 24 by omega, show 24 * q + 5 + 41 - 6 = 24 * q + 16 + 24 by omega, show 24 * q + 5 + 41 - 5 = 24 * q + 17 + 24 by omega, show 24 * q + 5 + 41 - 4 = 24 * q + 18 + 24 by omega, show 24 * q + 5 + 41 - 3 = 24 * q + 19 + 24 by omega, show 24 * q + 5 + 41 - 2 = 24 * q + 20 + 24 by omega, show 24 * q + 5 + 41 - 1 = 24 * q + 21 + 24 by omega, show 24 * q + 5 + 41 = 24 * q + 22 + 24 by omega]
      linear_combination OMA.P160455.rec5 q
    · rw [show 24 * q + 6 + 41 - 17 = 24 * q + 6 + 24 by omega, show 24 * q + 6 + 41 - 16 = 24 * q + 7 + 24 by omega, show 24 * q + 6 + 41 - 15 = 24 * q + 8 + 24 by omega, show 24 * q + 6 + 41 - 14 = 24 * q + 9 + 24 by omega, show 24 * q + 6 + 41 - 13 = 24 * q + 10 + 24 by omega, show 24 * q + 6 + 41 - 12 = 24 * q + 11 + 24 by omega, show 24 * q + 6 + 41 - 11 = 24 * q + 12 + 24 by omega, show 24 * q + 6 + 41 - 10 = 24 * q + 13 + 24 by omega, show 24 * q + 6 + 41 - 9 = 24 * q + 14 + 24 by omega, show 24 * q + 6 + 41 - 8 = 24 * q + 15 + 24 by omega, show 24 * q + 6 + 41 - 7 = 24 * q + 16 + 24 by omega, show 24 * q + 6 + 41 - 6 = 24 * q + 17 + 24 by omega, show 24 * q + 6 + 41 - 5 = 24 * q + 18 + 24 by omega, show 24 * q + 6 + 41 - 4 = 24 * q + 19 + 24 by omega, show 24 * q + 6 + 41 - 3 = 24 * q + 20 + 24 by omega, show 24 * q + 6 + 41 - 2 = 24 * q + 21 + 24 by omega, show 24 * q + 6 + 41 - 1 = 24 * q + 22 + 24 by omega, show 24 * q + 6 + 41 = 24 * q + 23 + 24 by omega]
      linear_combination OMA.P160455.rec6 q
    · rw [show 24 * q + 7 + 41 - 17 = 24 * q + 7 + 24 by omega, show 24 * q + 7 + 41 - 16 = 24 * q + 8 + 24 by omega, show 24 * q + 7 + 41 - 15 = 24 * q + 9 + 24 by omega, show 24 * q + 7 + 41 - 14 = 24 * q + 10 + 24 by omega, show 24 * q + 7 + 41 - 13 = 24 * q + 11 + 24 by omega, show 24 * q + 7 + 41 - 12 = 24 * q + 12 + 24 by omega, show 24 * q + 7 + 41 - 11 = 24 * q + 13 + 24 by omega, show 24 * q + 7 + 41 - 10 = 24 * q + 14 + 24 by omega, show 24 * q + 7 + 41 - 9 = 24 * q + 15 + 24 by omega, show 24 * q + 7 + 41 - 8 = 24 * q + 16 + 24 by omega, show 24 * q + 7 + 41 - 7 = 24 * q + 17 + 24 by omega, show 24 * q + 7 + 41 - 6 = 24 * q + 18 + 24 by omega, show 24 * q + 7 + 41 - 5 = 24 * q + 19 + 24 by omega, show 24 * q + 7 + 41 - 4 = 24 * q + 20 + 24 by omega, show 24 * q + 7 + 41 - 3 = 24 * q + 21 + 24 by omega, show 24 * q + 7 + 41 - 2 = 24 * q + 22 + 24 by omega, show 24 * q + 7 + 41 - 1 = 24 * q + 23 + 24 by omega, show 24 * q + 7 + 41 = 24 * (q + 1) + 0 + 24 by omega]
      linear_combination OMA.P160455.rec7 q
    · rw [show 24 * q + 8 + 41 - 17 = 24 * q + 8 + 24 by omega, show 24 * q + 8 + 41 - 16 = 24 * q + 9 + 24 by omega, show 24 * q + 8 + 41 - 15 = 24 * q + 10 + 24 by omega, show 24 * q + 8 + 41 - 14 = 24 * q + 11 + 24 by omega, show 24 * q + 8 + 41 - 13 = 24 * q + 12 + 24 by omega, show 24 * q + 8 + 41 - 12 = 24 * q + 13 + 24 by omega, show 24 * q + 8 + 41 - 11 = 24 * q + 14 + 24 by omega, show 24 * q + 8 + 41 - 10 = 24 * q + 15 + 24 by omega, show 24 * q + 8 + 41 - 9 = 24 * q + 16 + 24 by omega, show 24 * q + 8 + 41 - 8 = 24 * q + 17 + 24 by omega, show 24 * q + 8 + 41 - 7 = 24 * q + 18 + 24 by omega, show 24 * q + 8 + 41 - 6 = 24 * q + 19 + 24 by omega, show 24 * q + 8 + 41 - 5 = 24 * q + 20 + 24 by omega, show 24 * q + 8 + 41 - 4 = 24 * q + 21 + 24 by omega, show 24 * q + 8 + 41 - 3 = 24 * q + 22 + 24 by omega, show 24 * q + 8 + 41 - 2 = 24 * q + 23 + 24 by omega, show 24 * q + 8 + 41 - 1 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 8 + 41 = 24 * (q + 1) + 1 + 24 by omega]
      linear_combination OMA.P160455.rec8 q
    · rw [show 24 * q + 9 + 41 - 17 = 24 * q + 9 + 24 by omega, show 24 * q + 9 + 41 - 16 = 24 * q + 10 + 24 by omega, show 24 * q + 9 + 41 - 15 = 24 * q + 11 + 24 by omega, show 24 * q + 9 + 41 - 14 = 24 * q + 12 + 24 by omega, show 24 * q + 9 + 41 - 13 = 24 * q + 13 + 24 by omega, show 24 * q + 9 + 41 - 12 = 24 * q + 14 + 24 by omega, show 24 * q + 9 + 41 - 11 = 24 * q + 15 + 24 by omega, show 24 * q + 9 + 41 - 10 = 24 * q + 16 + 24 by omega, show 24 * q + 9 + 41 - 9 = 24 * q + 17 + 24 by omega, show 24 * q + 9 + 41 - 8 = 24 * q + 18 + 24 by omega, show 24 * q + 9 + 41 - 7 = 24 * q + 19 + 24 by omega, show 24 * q + 9 + 41 - 6 = 24 * q + 20 + 24 by omega, show 24 * q + 9 + 41 - 5 = 24 * q + 21 + 24 by omega, show 24 * q + 9 + 41 - 4 = 24 * q + 22 + 24 by omega, show 24 * q + 9 + 41 - 3 = 24 * q + 23 + 24 by omega, show 24 * q + 9 + 41 - 2 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 9 + 41 - 1 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 9 + 41 = 24 * (q + 1) + 2 + 24 by omega]
      linear_combination OMA.P160455.rec9 q
    · rw [show 24 * q + 10 + 41 - 17 = 24 * q + 10 + 24 by omega, show 24 * q + 10 + 41 - 16 = 24 * q + 11 + 24 by omega, show 24 * q + 10 + 41 - 15 = 24 * q + 12 + 24 by omega, show 24 * q + 10 + 41 - 14 = 24 * q + 13 + 24 by omega, show 24 * q + 10 + 41 - 13 = 24 * q + 14 + 24 by omega, show 24 * q + 10 + 41 - 12 = 24 * q + 15 + 24 by omega, show 24 * q + 10 + 41 - 11 = 24 * q + 16 + 24 by omega, show 24 * q + 10 + 41 - 10 = 24 * q + 17 + 24 by omega, show 24 * q + 10 + 41 - 9 = 24 * q + 18 + 24 by omega, show 24 * q + 10 + 41 - 8 = 24 * q + 19 + 24 by omega, show 24 * q + 10 + 41 - 7 = 24 * q + 20 + 24 by omega, show 24 * q + 10 + 41 - 6 = 24 * q + 21 + 24 by omega, show 24 * q + 10 + 41 - 5 = 24 * q + 22 + 24 by omega, show 24 * q + 10 + 41 - 4 = 24 * q + 23 + 24 by omega, show 24 * q + 10 + 41 - 3 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 10 + 41 - 2 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 10 + 41 - 1 = 24 * (q + 1) + 2 + 24 by omega, show 24 * q + 10 + 41 = 24 * (q + 1) + 3 + 24 by omega]
      linear_combination OMA.P160455.rec10 q
    · rw [show 24 * q + 11 + 41 - 17 = 24 * q + 11 + 24 by omega, show 24 * q + 11 + 41 - 16 = 24 * q + 12 + 24 by omega, show 24 * q + 11 + 41 - 15 = 24 * q + 13 + 24 by omega, show 24 * q + 11 + 41 - 14 = 24 * q + 14 + 24 by omega, show 24 * q + 11 + 41 - 13 = 24 * q + 15 + 24 by omega, show 24 * q + 11 + 41 - 12 = 24 * q + 16 + 24 by omega, show 24 * q + 11 + 41 - 11 = 24 * q + 17 + 24 by omega, show 24 * q + 11 + 41 - 10 = 24 * q + 18 + 24 by omega, show 24 * q + 11 + 41 - 9 = 24 * q + 19 + 24 by omega, show 24 * q + 11 + 41 - 8 = 24 * q + 20 + 24 by omega, show 24 * q + 11 + 41 - 7 = 24 * q + 21 + 24 by omega, show 24 * q + 11 + 41 - 6 = 24 * q + 22 + 24 by omega, show 24 * q + 11 + 41 - 5 = 24 * q + 23 + 24 by omega, show 24 * q + 11 + 41 - 4 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 11 + 41 - 3 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 11 + 41 - 2 = 24 * (q + 1) + 2 + 24 by omega, show 24 * q + 11 + 41 - 1 = 24 * (q + 1) + 3 + 24 by omega, show 24 * q + 11 + 41 = 24 * (q + 1) + 4 + 24 by omega]
      linear_combination OMA.P160455.rec11 q
    · rw [show 24 * q + 12 + 41 - 17 = 24 * q + 12 + 24 by omega, show 24 * q + 12 + 41 - 16 = 24 * q + 13 + 24 by omega, show 24 * q + 12 + 41 - 15 = 24 * q + 14 + 24 by omega, show 24 * q + 12 + 41 - 14 = 24 * q + 15 + 24 by omega, show 24 * q + 12 + 41 - 13 = 24 * q + 16 + 24 by omega, show 24 * q + 12 + 41 - 12 = 24 * q + 17 + 24 by omega, show 24 * q + 12 + 41 - 11 = 24 * q + 18 + 24 by omega, show 24 * q + 12 + 41 - 10 = 24 * q + 19 + 24 by omega, show 24 * q + 12 + 41 - 9 = 24 * q + 20 + 24 by omega, show 24 * q + 12 + 41 - 8 = 24 * q + 21 + 24 by omega, show 24 * q + 12 + 41 - 7 = 24 * q + 22 + 24 by omega, show 24 * q + 12 + 41 - 6 = 24 * q + 23 + 24 by omega, show 24 * q + 12 + 41 - 5 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 12 + 41 - 4 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 12 + 41 - 3 = 24 * (q + 1) + 2 + 24 by omega, show 24 * q + 12 + 41 - 2 = 24 * (q + 1) + 3 + 24 by omega, show 24 * q + 12 + 41 - 1 = 24 * (q + 1) + 4 + 24 by omega, show 24 * q + 12 + 41 = 24 * (q + 1) + 5 + 24 by omega]
      linear_combination OMA.P160455.rec12 q
    · rw [show 24 * q + 13 + 41 - 17 = 24 * q + 13 + 24 by omega, show 24 * q + 13 + 41 - 16 = 24 * q + 14 + 24 by omega, show 24 * q + 13 + 41 - 15 = 24 * q + 15 + 24 by omega, show 24 * q + 13 + 41 - 14 = 24 * q + 16 + 24 by omega, show 24 * q + 13 + 41 - 13 = 24 * q + 17 + 24 by omega, show 24 * q + 13 + 41 - 12 = 24 * q + 18 + 24 by omega, show 24 * q + 13 + 41 - 11 = 24 * q + 19 + 24 by omega, show 24 * q + 13 + 41 - 10 = 24 * q + 20 + 24 by omega, show 24 * q + 13 + 41 - 9 = 24 * q + 21 + 24 by omega, show 24 * q + 13 + 41 - 8 = 24 * q + 22 + 24 by omega, show 24 * q + 13 + 41 - 7 = 24 * q + 23 + 24 by omega, show 24 * q + 13 + 41 - 6 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 13 + 41 - 5 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 13 + 41 - 4 = 24 * (q + 1) + 2 + 24 by omega, show 24 * q + 13 + 41 - 3 = 24 * (q + 1) + 3 + 24 by omega, show 24 * q + 13 + 41 - 2 = 24 * (q + 1) + 4 + 24 by omega, show 24 * q + 13 + 41 - 1 = 24 * (q + 1) + 5 + 24 by omega, show 24 * q + 13 + 41 = 24 * (q + 1) + 6 + 24 by omega]
      linear_combination OMA.P160455.rec13 q
    · rw [show 24 * q + 14 + 41 - 17 = 24 * q + 14 + 24 by omega, show 24 * q + 14 + 41 - 16 = 24 * q + 15 + 24 by omega, show 24 * q + 14 + 41 - 15 = 24 * q + 16 + 24 by omega, show 24 * q + 14 + 41 - 14 = 24 * q + 17 + 24 by omega, show 24 * q + 14 + 41 - 13 = 24 * q + 18 + 24 by omega, show 24 * q + 14 + 41 - 12 = 24 * q + 19 + 24 by omega, show 24 * q + 14 + 41 - 11 = 24 * q + 20 + 24 by omega, show 24 * q + 14 + 41 - 10 = 24 * q + 21 + 24 by omega, show 24 * q + 14 + 41 - 9 = 24 * q + 22 + 24 by omega, show 24 * q + 14 + 41 - 8 = 24 * q + 23 + 24 by omega, show 24 * q + 14 + 41 - 7 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 14 + 41 - 6 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 14 + 41 - 5 = 24 * (q + 1) + 2 + 24 by omega, show 24 * q + 14 + 41 - 4 = 24 * (q + 1) + 3 + 24 by omega, show 24 * q + 14 + 41 - 3 = 24 * (q + 1) + 4 + 24 by omega, show 24 * q + 14 + 41 - 2 = 24 * (q + 1) + 5 + 24 by omega, show 24 * q + 14 + 41 - 1 = 24 * (q + 1) + 6 + 24 by omega, show 24 * q + 14 + 41 = 24 * (q + 1) + 7 + 24 by omega]
      linear_combination OMA.P160455.rec14 q
    · rw [show 24 * q + 15 + 41 - 17 = 24 * q + 15 + 24 by omega, show 24 * q + 15 + 41 - 16 = 24 * q + 16 + 24 by omega, show 24 * q + 15 + 41 - 15 = 24 * q + 17 + 24 by omega, show 24 * q + 15 + 41 - 14 = 24 * q + 18 + 24 by omega, show 24 * q + 15 + 41 - 13 = 24 * q + 19 + 24 by omega, show 24 * q + 15 + 41 - 12 = 24 * q + 20 + 24 by omega, show 24 * q + 15 + 41 - 11 = 24 * q + 21 + 24 by omega, show 24 * q + 15 + 41 - 10 = 24 * q + 22 + 24 by omega, show 24 * q + 15 + 41 - 9 = 24 * q + 23 + 24 by omega, show 24 * q + 15 + 41 - 8 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 15 + 41 - 7 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 15 + 41 - 6 = 24 * (q + 1) + 2 + 24 by omega, show 24 * q + 15 + 41 - 5 = 24 * (q + 1) + 3 + 24 by omega, show 24 * q + 15 + 41 - 4 = 24 * (q + 1) + 4 + 24 by omega, show 24 * q + 15 + 41 - 3 = 24 * (q + 1) + 5 + 24 by omega, show 24 * q + 15 + 41 - 2 = 24 * (q + 1) + 6 + 24 by omega, show 24 * q + 15 + 41 - 1 = 24 * (q + 1) + 7 + 24 by omega, show 24 * q + 15 + 41 = 24 * (q + 1) + 8 + 24 by omega]
      linear_combination OMA.P160455.rec15 q
    · rw [show 24 * q + 16 + 41 - 17 = 24 * q + 16 + 24 by omega, show 24 * q + 16 + 41 - 16 = 24 * q + 17 + 24 by omega, show 24 * q + 16 + 41 - 15 = 24 * q + 18 + 24 by omega, show 24 * q + 16 + 41 - 14 = 24 * q + 19 + 24 by omega, show 24 * q + 16 + 41 - 13 = 24 * q + 20 + 24 by omega, show 24 * q + 16 + 41 - 12 = 24 * q + 21 + 24 by omega, show 24 * q + 16 + 41 - 11 = 24 * q + 22 + 24 by omega, show 24 * q + 16 + 41 - 10 = 24 * q + 23 + 24 by omega, show 24 * q + 16 + 41 - 9 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 16 + 41 - 8 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 16 + 41 - 7 = 24 * (q + 1) + 2 + 24 by omega, show 24 * q + 16 + 41 - 6 = 24 * (q + 1) + 3 + 24 by omega, show 24 * q + 16 + 41 - 5 = 24 * (q + 1) + 4 + 24 by omega, show 24 * q + 16 + 41 - 4 = 24 * (q + 1) + 5 + 24 by omega, show 24 * q + 16 + 41 - 3 = 24 * (q + 1) + 6 + 24 by omega, show 24 * q + 16 + 41 - 2 = 24 * (q + 1) + 7 + 24 by omega, show 24 * q + 16 + 41 - 1 = 24 * (q + 1) + 8 + 24 by omega, show 24 * q + 16 + 41 = 24 * (q + 1) + 9 + 24 by omega]
      linear_combination OMA.P160455.rec16 q
    · rw [show 24 * q + 17 + 41 - 17 = 24 * q + 17 + 24 by omega, show 24 * q + 17 + 41 - 16 = 24 * q + 18 + 24 by omega, show 24 * q + 17 + 41 - 15 = 24 * q + 19 + 24 by omega, show 24 * q + 17 + 41 - 14 = 24 * q + 20 + 24 by omega, show 24 * q + 17 + 41 - 13 = 24 * q + 21 + 24 by omega, show 24 * q + 17 + 41 - 12 = 24 * q + 22 + 24 by omega, show 24 * q + 17 + 41 - 11 = 24 * q + 23 + 24 by omega, show 24 * q + 17 + 41 - 10 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 17 + 41 - 9 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 17 + 41 - 8 = 24 * (q + 1) + 2 + 24 by omega, show 24 * q + 17 + 41 - 7 = 24 * (q + 1) + 3 + 24 by omega, show 24 * q + 17 + 41 - 6 = 24 * (q + 1) + 4 + 24 by omega, show 24 * q + 17 + 41 - 5 = 24 * (q + 1) + 5 + 24 by omega, show 24 * q + 17 + 41 - 4 = 24 * (q + 1) + 6 + 24 by omega, show 24 * q + 17 + 41 - 3 = 24 * (q + 1) + 7 + 24 by omega, show 24 * q + 17 + 41 - 2 = 24 * (q + 1) + 8 + 24 by omega, show 24 * q + 17 + 41 - 1 = 24 * (q + 1) + 9 + 24 by omega, show 24 * q + 17 + 41 = 24 * (q + 1) + 10 + 24 by omega]
      linear_combination OMA.P160455.rec17 q
    · rw [show 24 * q + 18 + 41 - 17 = 24 * q + 18 + 24 by omega, show 24 * q + 18 + 41 - 16 = 24 * q + 19 + 24 by omega, show 24 * q + 18 + 41 - 15 = 24 * q + 20 + 24 by omega, show 24 * q + 18 + 41 - 14 = 24 * q + 21 + 24 by omega, show 24 * q + 18 + 41 - 13 = 24 * q + 22 + 24 by omega, show 24 * q + 18 + 41 - 12 = 24 * q + 23 + 24 by omega, show 24 * q + 18 + 41 - 11 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 18 + 41 - 10 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 18 + 41 - 9 = 24 * (q + 1) + 2 + 24 by omega, show 24 * q + 18 + 41 - 8 = 24 * (q + 1) + 3 + 24 by omega, show 24 * q + 18 + 41 - 7 = 24 * (q + 1) + 4 + 24 by omega, show 24 * q + 18 + 41 - 6 = 24 * (q + 1) + 5 + 24 by omega, show 24 * q + 18 + 41 - 5 = 24 * (q + 1) + 6 + 24 by omega, show 24 * q + 18 + 41 - 4 = 24 * (q + 1) + 7 + 24 by omega, show 24 * q + 18 + 41 - 3 = 24 * (q + 1) + 8 + 24 by omega, show 24 * q + 18 + 41 - 2 = 24 * (q + 1) + 9 + 24 by omega, show 24 * q + 18 + 41 - 1 = 24 * (q + 1) + 10 + 24 by omega, show 24 * q + 18 + 41 = 24 * (q + 1) + 11 + 24 by omega]
      linear_combination OMA.P160455.rec18 q
    · rw [show 24 * q + 19 + 41 - 17 = 24 * q + 19 + 24 by omega, show 24 * q + 19 + 41 - 16 = 24 * q + 20 + 24 by omega, show 24 * q + 19 + 41 - 15 = 24 * q + 21 + 24 by omega, show 24 * q + 19 + 41 - 14 = 24 * q + 22 + 24 by omega, show 24 * q + 19 + 41 - 13 = 24 * q + 23 + 24 by omega, show 24 * q + 19 + 41 - 12 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 19 + 41 - 11 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 19 + 41 - 10 = 24 * (q + 1) + 2 + 24 by omega, show 24 * q + 19 + 41 - 9 = 24 * (q + 1) + 3 + 24 by omega, show 24 * q + 19 + 41 - 8 = 24 * (q + 1) + 4 + 24 by omega, show 24 * q + 19 + 41 - 7 = 24 * (q + 1) + 5 + 24 by omega, show 24 * q + 19 + 41 - 6 = 24 * (q + 1) + 6 + 24 by omega, show 24 * q + 19 + 41 - 5 = 24 * (q + 1) + 7 + 24 by omega, show 24 * q + 19 + 41 - 4 = 24 * (q + 1) + 8 + 24 by omega, show 24 * q + 19 + 41 - 3 = 24 * (q + 1) + 9 + 24 by omega, show 24 * q + 19 + 41 - 2 = 24 * (q + 1) + 10 + 24 by omega, show 24 * q + 19 + 41 - 1 = 24 * (q + 1) + 11 + 24 by omega, show 24 * q + 19 + 41 = 24 * (q + 1) + 12 + 24 by omega]
      linear_combination OMA.P160455.rec19 q
    · rw [show 24 * q + 20 + 41 - 17 = 24 * q + 20 + 24 by omega, show 24 * q + 20 + 41 - 16 = 24 * q + 21 + 24 by omega, show 24 * q + 20 + 41 - 15 = 24 * q + 22 + 24 by omega, show 24 * q + 20 + 41 - 14 = 24 * q + 23 + 24 by omega, show 24 * q + 20 + 41 - 13 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 20 + 41 - 12 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 20 + 41 - 11 = 24 * (q + 1) + 2 + 24 by omega, show 24 * q + 20 + 41 - 10 = 24 * (q + 1) + 3 + 24 by omega, show 24 * q + 20 + 41 - 9 = 24 * (q + 1) + 4 + 24 by omega, show 24 * q + 20 + 41 - 8 = 24 * (q + 1) + 5 + 24 by omega, show 24 * q + 20 + 41 - 7 = 24 * (q + 1) + 6 + 24 by omega, show 24 * q + 20 + 41 - 6 = 24 * (q + 1) + 7 + 24 by omega, show 24 * q + 20 + 41 - 5 = 24 * (q + 1) + 8 + 24 by omega, show 24 * q + 20 + 41 - 4 = 24 * (q + 1) + 9 + 24 by omega, show 24 * q + 20 + 41 - 3 = 24 * (q + 1) + 10 + 24 by omega, show 24 * q + 20 + 41 - 2 = 24 * (q + 1) + 11 + 24 by omega, show 24 * q + 20 + 41 - 1 = 24 * (q + 1) + 12 + 24 by omega, show 24 * q + 20 + 41 = 24 * (q + 1) + 13 + 24 by omega]
      linear_combination OMA.P160455.rec20 q
    · rw [show 24 * q + 21 + 41 - 17 = 24 * q + 21 + 24 by omega, show 24 * q + 21 + 41 - 16 = 24 * q + 22 + 24 by omega, show 24 * q + 21 + 41 - 15 = 24 * q + 23 + 24 by omega, show 24 * q + 21 + 41 - 14 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 21 + 41 - 13 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 21 + 41 - 12 = 24 * (q + 1) + 2 + 24 by omega, show 24 * q + 21 + 41 - 11 = 24 * (q + 1) + 3 + 24 by omega, show 24 * q + 21 + 41 - 10 = 24 * (q + 1) + 4 + 24 by omega, show 24 * q + 21 + 41 - 9 = 24 * (q + 1) + 5 + 24 by omega, show 24 * q + 21 + 41 - 8 = 24 * (q + 1) + 6 + 24 by omega, show 24 * q + 21 + 41 - 7 = 24 * (q + 1) + 7 + 24 by omega, show 24 * q + 21 + 41 - 6 = 24 * (q + 1) + 8 + 24 by omega, show 24 * q + 21 + 41 - 5 = 24 * (q + 1) + 9 + 24 by omega, show 24 * q + 21 + 41 - 4 = 24 * (q + 1) + 10 + 24 by omega, show 24 * q + 21 + 41 - 3 = 24 * (q + 1) + 11 + 24 by omega, show 24 * q + 21 + 41 - 2 = 24 * (q + 1) + 12 + 24 by omega, show 24 * q + 21 + 41 - 1 = 24 * (q + 1) + 13 + 24 by omega, show 24 * q + 21 + 41 = 24 * (q + 1) + 14 + 24 by omega]
      linear_combination OMA.P160455.rec21 q
    · rw [show 24 * q + 22 + 41 - 17 = 24 * q + 22 + 24 by omega, show 24 * q + 22 + 41 - 16 = 24 * q + 23 + 24 by omega, show 24 * q + 22 + 41 - 15 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 22 + 41 - 14 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 22 + 41 - 13 = 24 * (q + 1) + 2 + 24 by omega, show 24 * q + 22 + 41 - 12 = 24 * (q + 1) + 3 + 24 by omega, show 24 * q + 22 + 41 - 11 = 24 * (q + 1) + 4 + 24 by omega, show 24 * q + 22 + 41 - 10 = 24 * (q + 1) + 5 + 24 by omega, show 24 * q + 22 + 41 - 9 = 24 * (q + 1) + 6 + 24 by omega, show 24 * q + 22 + 41 - 8 = 24 * (q + 1) + 7 + 24 by omega, show 24 * q + 22 + 41 - 7 = 24 * (q + 1) + 8 + 24 by omega, show 24 * q + 22 + 41 - 6 = 24 * (q + 1) + 9 + 24 by omega, show 24 * q + 22 + 41 - 5 = 24 * (q + 1) + 10 + 24 by omega, show 24 * q + 22 + 41 - 4 = 24 * (q + 1) + 11 + 24 by omega, show 24 * q + 22 + 41 - 3 = 24 * (q + 1) + 12 + 24 by omega, show 24 * q + 22 + 41 - 2 = 24 * (q + 1) + 13 + 24 by omega, show 24 * q + 22 + 41 - 1 = 24 * (q + 1) + 14 + 24 by omega, show 24 * q + 22 + 41 = 24 * (q + 1) + 15 + 24 by omega]
      linear_combination OMA.P160455.rec22 q
    · rw [show 24 * q + 23 + 41 - 17 = 24 * q + 23 + 24 by omega, show 24 * q + 23 + 41 - 16 = 24 * (q + 1) + 0 + 24 by omega, show 24 * q + 23 + 41 - 15 = 24 * (q + 1) + 1 + 24 by omega, show 24 * q + 23 + 41 - 14 = 24 * (q + 1) + 2 + 24 by omega, show 24 * q + 23 + 41 - 13 = 24 * (q + 1) + 3 + 24 by omega, show 24 * q + 23 + 41 - 12 = 24 * (q + 1) + 4 + 24 by omega, show 24 * q + 23 + 41 - 11 = 24 * (q + 1) + 5 + 24 by omega, show 24 * q + 23 + 41 - 10 = 24 * (q + 1) + 6 + 24 by omega, show 24 * q + 23 + 41 - 9 = 24 * (q + 1) + 7 + 24 by omega, show 24 * q + 23 + 41 - 8 = 24 * (q + 1) + 8 + 24 by omega, show 24 * q + 23 + 41 - 7 = 24 * (q + 1) + 9 + 24 by omega, show 24 * q + 23 + 41 - 6 = 24 * (q + 1) + 10 + 24 by omega, show 24 * q + 23 + 41 - 5 = 24 * (q + 1) + 11 + 24 by omega, show 24 * q + 23 + 41 - 4 = 24 * (q + 1) + 12 + 24 by omega, show 24 * q + 23 + 41 - 3 = 24 * (q + 1) + 13 + 24 by omega, show 24 * q + 23 + 41 - 2 = 24 * (q + 1) + 14 + 24 by omega, show 24 * q + 23 + 41 - 1 = 24 * (q + 1) + 15 + 24 by omega, show 24 * q + 23 + 41 = 24 * (q + 1) + 16 + 24 by omega]
      linear_combination OMA.P160455.rec23 q
