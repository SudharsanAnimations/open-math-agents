import OMAStatements.S_oeis_a352650
import Mathlib

/-! Proof for OEIS A352650: First, T n k = sum over j of (-1)^(n+k+j) times the
descending factorial n(n-1)...(n-j+1), for j up to n-k, by induction on n using the row
recurrence. Since the rising factorial evaluated at -n equals (-1)^j times the descending
factorial, and R (n-k) has degree at most n-k, the first identity is the evaluation of R (n-k)
at -n. For the second, fix k and induct on m = n-k: applying the row recurrence to T m i reduces
the step to an alternating sum S of the weights c i (c 0 = 1, c i = k T(i+k,k)/(i+k-1)); one shows
S (m+1) = k T(m+k,k) + (-1)^(m+1) by induction, using T(N+1,k) = N (T(N,k) + T(N-1,k)).
Credit: Sudharsan Rajendiran -/

namespace OMA.P352650
open OMA.S_oeis_a352650 Finset Polynomial

lemma T_zero_of_lt {n k : ℕ} (h : n < k) : T n k = 0 := by
  cases n with
  | zero => simp [T]; omega
  | succ n => simp [T]; omega

lemma T_succ {n k : ℕ} (h : k ≤ n + 1) :
    T (n+1) k = (n+1 : ℚ) * T n k + (-1)^(n+1-k) := by
  simp [T, h]

lemma T_self (n : ℕ) : T n n = 1 := by
  cases n with
  | zero => simp [T]
  | succ n => rw [T_succ le_rfl, T_zero_of_lt (by omega)]; simp

lemma T_closed (n : ℕ) : ∀ k, k ≤ n →
    T n k = ∑ j ∈ range (n-k+1), (-1 : ℚ)^(n+k+j) * (n.descFactorial j : ℚ) := by
  induction n with
  | zero => intro k hk; obtain rfl : k = 0 := by omega
            simp [T]
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge n k with h | h
    · obtain rfl : k = n + 1 := by omega
      rw [T_self]; simp
    · rw [T_succ hk, ih k h, show n + 1 - k + 1 = (n - k + 1) + 1 by omega, mul_sum]
      conv_rhs => rw [sum_range_succ']
      have hs : (-1 : ℚ)^(n+1+k) = (-1)^(n+1-k) := by
        rw [show n+1+k = (n+1-k) + 2*k by omega, pow_add, pow_mul]; simp
      simp only [Nat.descFactorial_zero, Nat.cast_one, mul_one, add_zero, hs]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [Nat.succ_descFactorial_succ]; push_cast; ring

lemma R_natDegree (m : ℕ) : (R m).natDegree < m + 1 := by
  unfold R
  have : (∑ j ∈ range (m+1), ascPochhammer ℚ j).natDegree ≤ m := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    rw [ascPochhammer_natDegree]; simp at hj; omega
  omega

lemma part1 (n k : ℕ) (hk : k ≤ n) :
    T n k = ∑ i ∈ range (n-k+1), (-1 : ℚ)^(n+k+i) * B (n-k) i * (n:ℚ)^i := by
  have he := Polynomial.eval_eq_sum_range' (R_natDegree (n-k)) (-(n:ℚ))
  have h2 : (R (n-k)).eval (-(n:ℚ)) =
      ∑ j ∈ range (n-k+1), (-1 : ℚ)^j * (n.descFactorial j : ℚ) := by
    unfold R; rw [Polynomial.eval_finsetSum]
    apply sum_congr rfl; intro j _
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  rw [T_closed n k hk]
  have : ∑ i ∈ range (n-k+1), (-1 : ℚ)^(n+k+i) * B (n-k) i * (n:ℚ)^i
      = (-1)^(n+k) * (R (n-k)).eval (-(n:ℚ)) := by
    rw [he, mul_sum]; apply sum_congr rfl; intro i _
    unfold B; rw [neg_pow, pow_add]; ring
  rw [this, h2, mul_sum]
  apply sum_congr rfl; intro j _; rw [pow_add]; ring

/-- weights -/
noncomputable def c (k i : ℕ) : ℚ := if i = 0 then 1 else T (i+k) k * k / (i+k-1 : ℚ)

lemma T_rec2 (N k : ℕ) (h : k + 1 ≤ N) :
    T (N+1) k = (N : ℚ) * (T N k + T (N-1) k) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N-1, by omega⟩
  rw [T_succ (by omega), T_succ (by omega), show M + 1 - 1 = M by omega,
    show M + 1 + 1 - k = (M + 1 - k) + 1 by omega, pow_succ]
  push_cast; ring

lemma S_eq (k : ℕ) (hk : 0 < k) : ∀ m : ℕ,
    ∑ i ∈ range (m+2), (-1 : ℚ)^(m+1-i) * c k i = k * T (m+k) k + (-1)^(m+1) := by
  intro m
  induction m with
  | zero =>
    simp [sum_range_succ, c, T_self]
    rw [show 1 + k = k + 1 by ring, T_succ (n := k) (k := k) (by omega), T_self]
    have : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp; simp; ring
  | succ m ih =>
    rw [sum_range_succ]
    have : ∑ i ∈ range (m+2), (-1 : ℚ)^(m+1+1-i) * c k i
        = -∑ i ∈ range (m+2), (-1 : ℚ)^(m+1-i) * c k i := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro i hi
      simp at hi
      rw [show m+1+1-i = (m+1-i)+1 by omega, pow_succ]; ring
    rw [this, ih]
    have hc : c k (m+1+1) = T (m+k+2) k * k / ((m+k+1 : ℕ) : ℚ) := by
      simp only [c]; rw [if_neg (by omega)]; congr 2 <;> [ring_nf; (push_cast; ring)]
    rw [hc, show m+k+2 = (m+k+1)+1 by ring, T_rec2 (m+k+1) k (by omega),
      show m+k+1-1 = m+k by omega, show m+1+1-(m+1+1) = 0 by omega,
      show m + 1 + k = m + k + 1 by ring]
    have : ((m+k+1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp; ring

lemma part2_aux (k : ℕ) (hk : 0 < k) : ∀ m : ℕ,
    T (m+k) k = ∑ i ∈ range (m+1), T m i * c k i := by
  intro m
  induction m with
  | zero => simp [T_self, c, T]
  | succ m ih =>
    have h1 : ∑ i ∈ range (m+2), T (m+1) i * c k i
        = (m+1 : ℚ) * ∑ i ∈ range (m+2), T m i * c k i
          + ∑ i ∈ range (m+2), (-1 : ℚ)^(m+1-i) * c k i := by
      rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro i hi
      simp at hi; rw [T_succ (by omega)]; ring
    rw [h1, S_eq k hk m, sum_range_succ, T_zero_of_lt (by omega : m < m+1), ← ih,
      show m + 1 + k = (m+k) + 1 by ring, T_succ (by omega),
      show m+k+1-k = m+1 by omega]
    push_cast; ring

lemma part2 (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    T n k = T (n-k) 0 + ∑ i ∈ Icc 1 (n-k),
        T (n-k) i * T (i+k) k * k / (i+k-1 : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  rw [show m + k - k = m by omega, part2_aux k hk m, sum_range_succ',
    ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega]
  simp only [c, if_pos, add_comm 1, add_eq_zero, one_ne_zero, and_false, if_false]
  simp only [mul_div_assoc]
  rw [add_comm]; congr 1
  · simp
  · apply sum_congr rfl; intro x _; ring

end OMA.P352650

theorem OMA.solution : type_of% @OMA.S_oeis_a352650.main :=
  ⟨OMA.P352650.part1, fun n k hk hkn => OMA.P352650.part2 n k hk hkn⟩
