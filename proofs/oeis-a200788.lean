import OMAStatements.S_oeis_a200788
import Mathlib

/-! Proof for OEIS A200788: build the array from the front. `E_m(s, t)` counts the ways to append `m` entries after a last entry `t` reached in step-state `s` (fresh, after an increase); summing over the next entry, split at `t`, gives a recursion in which every `E_m(s, t)` is an explicit polynomial in `n` and `t` (for `t ≤ n`), proved by induction using closed forms for the partial sums. Summing over the first entry gives an explicit polynomial of degree 6 for `a(n)`, and the g.f. follows coefficientwise.
Credit: Sudharsan Rajendiran -/

namespace OMA.P200788
open OMA.S_oeis_a200788 Finset

def nxt (t x : ℕ) : ℕ := if t < x then 1 else 0
def bad (s t x : ℕ) : Bool := decide (s = 1) && decide (t < x)

/-- `goodS s t l`: the list `t :: l`, entered into `t` with step-state `s`, has no bad triple. -/
def goodS : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | s, t, x :: l => !bad s t x && goodS (nxt t x) x l

lemma ok3 (a b : ℕ) (l : List ℕ) : ok (a :: b :: l) = goodS (nxt a b) b l := by
  induction l generalizing a b with
  | nil => simp [ok, goodS]
  | cons c l ih =>
    rw [ok, ih b c, goodS]
    congr 1
    simp only [nxt, bad]
    by_cases h1 : a < b <;> by_cases h2 : b < a <;> by_cases h3 : b < c <;> by_cases h4 : c < b <;>
      simp [h1, h2, h3, h4] <;> omega

lemma ok1 (t : ℕ) (l : List ℕ) : ok (t :: l) = goodS 0 t l := by
  cases l with
  | nil => simp [ok, goodS]
  | cons x l => rw [ok3, goodS]; simp [bad]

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

lemma card_cons' (n L : ℕ) (Q : ℕ → (Fin L → ℕ) → Bool) :
    ((arr n (L + 1)).filter (fun v => Q (v 0) (Fin.tail v))).card =
      ∑ x ∈ range (n + 1), ((arr n L).filter (fun w => Q x w)).card := by
  rw [card_cons]; simp only [card_filter]; exact sum_comm

lemma ofFn_eq {L : ℕ} (v : Fin (L + 1) → ℕ) : List.ofFn v = v 0 :: List.ofFn (Fin.tail v) := by
  rw [List.ofFn_succ]; rfl

/-- ways to continue `t`, entered with state `s`, by `m` more entries. -/
def E (n m s t : ℕ) : ℕ := ((arr n m).filter (fun w => goodS s t (List.ofFn w))).card

lemma E_zero (n s t : ℕ) : E n 0 s t = 1 := by
  unfold E
  rw [filter_true_of_mem (fun w _ => by simp [goodS])]
  simp

lemma E_succ (n m s t : ℕ) : E n (m + 1) s t =
    ∑ x ∈ range (n + 1), (if bad s t x then 0 else E n m (nxt t x) x) := by
  have e1 : E n (m + 1) s t = ((arr n (m + 1)).filter
      (fun v => (fun x w => goodS s t (x :: List.ofFn w)) (v 0) (Fin.tail v))).card := by
    unfold E; congr 1; apply filter_congr; intro v _; rw [ofFn_eq]
  rw [e1]; refine (card_cons' n m (fun x w => goodS s t (x :: List.ofFn w))).trans ?_
  apply sum_congr rfl; intro x _
  have e2 : (arr n m).filter (fun w => goodS s t (x :: List.ofFn w)) =
      (arr n m).filter (fun w => (!bad s t x && goodS (nxt t x) x (List.ofFn w)) = true) :=
    filter_congr (fun w _ => by rw [goodS])
  rw [e2]
  cases hb : bad s t x
  · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, if_false]; rfl
  · simp

/-- split a sum over `0..n` at `t`. -/
lemma split3 (n t : ℕ) (ht : t ≤ n) (g : ℕ → ℚ) :
    ∑ x ∈ range (n + 1), g x = ∑ x ∈ range t, g x + g t + ∑ x ∈ Ico (t + 1) (n + 1), g x := by
  rw [← sum_range_add_sum_Ico g (show t + 1 ≤ n + 1 by omega), sum_range_succ]

lemma Ico_sum (a b : ℕ) (hab : a ≤ b) (g : ℕ → ℚ) :
    ∑ x ∈ Ico a b, g x = ∑ x ∈ range b, g x - ∑ x ∈ range a, g x := by
  rw [← sum_range_add_sum_Ico g hab]; ring

def Q0_0 (n t : ℚ) : ℚ := (1 : ℚ)

lemma S0_0 (n : ℚ) (M : ℕ) : ∑ x ∈ range M, Q0_0 n (x : ℚ) = (1 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; simp only [Q0_0]; push_cast; ring

def Q0_1 (n t : ℚ) : ℚ := (1 : ℚ)

lemma S0_1 (n : ℚ) (M : ℕ) : ∑ x ∈ range M, Q0_1 n (x : ℚ) = (1 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; simp only [Q0_1]; push_cast; ring

def Q1_0 (n t : ℚ) : ℚ := (1 : ℚ) * n ^ 1 + (1 : ℚ)

lemma S1_0 (n : ℚ) (M : ℕ) : ∑ x ∈ range M, Q1_0 n (x : ℚ) = (1 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (1 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; simp only [Q1_0]; push_cast; ring

def Q1_1 (n t : ℚ) : ℚ := (1 : ℚ) * t ^ 1 + (1 : ℚ)

lemma S1_1 (n : ℚ) (M : ℕ) : ∑ x ∈ range M, Q1_1 n (x : ℚ) = (1 / 2 : ℚ) * (M : ℚ) ^ 2 + (1 / 2 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; simp only [Q1_1]; push_cast; ring

def Q2_0 (n t : ℚ) : ℚ := (1 / 2 : ℚ) * n ^ 2 + (1 : ℚ) * n ^ 1 * t ^ 1 + (5 / 2 : ℚ) * n ^ 1 + (-1 / 2 : ℚ) * t ^ 2 + (-1 / 2 : ℚ) * t ^ 1 + (1 : ℚ)

lemma S2_0 (n : ℚ) (M : ℕ) : ∑ x ∈ range M, Q2_0 n (x : ℚ) = (1 / 2 : ℚ) * n ^ 2 * (M : ℚ) ^ 1 + (1 / 2 : ℚ) * n ^ 1 * (M : ℚ) ^ 2 + (2 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (-1 / 6 : ℚ) * (M : ℚ) ^ 3 + (7 / 6 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; simp only [Q2_0]; push_cast; ring

def Q2_1 (n t : ℚ) : ℚ := (1 : ℚ) * n ^ 1 * t ^ 1 + (1 : ℚ) * n ^ 1 + (1 : ℚ) * t ^ 1 + (1 : ℚ)

lemma S2_1 (n : ℚ) (M : ℕ) : ∑ x ∈ range M, Q2_1 n (x : ℚ) = (1 / 2 : ℚ) * n ^ 1 * (M : ℚ) ^ 2 + (1 / 2 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (1 / 2 : ℚ) * (M : ℚ) ^ 2 + (1 / 2 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; simp only [Q2_1]; push_cast; ring

def Q3_0 (n t : ℚ) : ℚ := (1 / 2 : ℚ) * n ^ 3 + (1 / 2 : ℚ) * n ^ 2 * t ^ 1 + (5 / 2 : ℚ) * n ^ 2 + (3 / 2 : ℚ) * n ^ 1 * t ^ 1 + (4 : ℚ) * n ^ 1 + (-1 / 6 : ℚ) * t ^ 3 + (-1 : ℚ) * t ^ 2 + (-5 / 6 : ℚ) * t ^ 1 + (1 : ℚ)

lemma S3_0 (n : ℚ) (M : ℕ) : ∑ x ∈ range M, Q3_0 n (x : ℚ) = (1 / 2 : ℚ) * n ^ 3 * (M : ℚ) ^ 1 + (1 / 4 : ℚ) * n ^ 2 * (M : ℚ) ^ 2 + (9 / 4 : ℚ) * n ^ 2 * (M : ℚ) ^ 1 + (3 / 4 : ℚ) * n ^ 1 * (M : ℚ) ^ 2 + (13 / 4 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (-1 / 24 : ℚ) * (M : ℚ) ^ 4 + (-1 / 4 : ℚ) * (M : ℚ) ^ 3 + (1 / 24 : ℚ) * (M : ℚ) ^ 2 + (5 / 4 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; simp only [Q3_0]; push_cast; ring

def Q3_1 (n t : ℚ) : ℚ := (1 / 2 : ℚ) * n ^ 2 * t ^ 1 + (1 / 2 : ℚ) * n ^ 2 + (1 / 2 : ℚ) * n ^ 1 * t ^ 2 + (3 : ℚ) * n ^ 1 * t ^ 1 + (5 / 2 : ℚ) * n ^ 1 + (-1 / 6 : ℚ) * t ^ 3 + (-1 / 2 : ℚ) * t ^ 2 + (2 / 3 : ℚ) * t ^ 1 + (1 : ℚ)

lemma S3_1 (n : ℚ) (M : ℕ) : ∑ x ∈ range M, Q3_1 n (x : ℚ) = (1 / 4 : ℚ) * n ^ 2 * (M : ℚ) ^ 2 + (1 / 4 : ℚ) * n ^ 2 * (M : ℚ) ^ 1 + (1 / 6 : ℚ) * n ^ 1 * (M : ℚ) ^ 3 + (5 / 4 : ℚ) * n ^ 1 * (M : ℚ) ^ 2 + (13 / 12 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (-1 / 24 : ℚ) * (M : ℚ) ^ 4 + (-1 / 12 : ℚ) * (M : ℚ) ^ 3 + (13 / 24 : ℚ) * (M : ℚ) ^ 2 + (7 / 12 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; simp only [Q3_1]; push_cast; ring

def Q4_0 (n t : ℚ) : ℚ := (3 / 8 : ℚ) * n ^ 4 + (1 / 2 : ℚ) * n ^ 3 * t ^ 1 + (11 / 4 : ℚ) * n ^ 3 + (2 : ℚ) * n ^ 2 * t ^ 1 + (53 / 8 : ℚ) * n ^ 2 + (-1 / 6 : ℚ) * n ^ 1 * t ^ 3 + (-1 : ℚ) * n ^ 1 * t ^ 2 + (2 / 3 : ℚ) * n ^ 1 * t ^ 1 + (21 / 4 : ℚ) * n ^ 1 + (-1 / 6 : ℚ) * t ^ 3 + (-1 : ℚ) * t ^ 2 + (-5 / 6 : ℚ) * t ^ 1 + (1 : ℚ)

lemma S4_0 (n : ℚ) (M : ℕ) : ∑ x ∈ range M, Q4_0 n (x : ℚ) = (3 / 8 : ℚ) * n ^ 4 * (M : ℚ) ^ 1 + (1 / 4 : ℚ) * n ^ 3 * (M : ℚ) ^ 2 + (5 / 2 : ℚ) * n ^ 3 * (M : ℚ) ^ 1 + (1 : ℚ) * n ^ 2 * (M : ℚ) ^ 2 + (45 / 8 : ℚ) * n ^ 2 * (M : ℚ) ^ 1 + (-1 / 24 : ℚ) * n ^ 1 * (M : ℚ) ^ 4 + (-1 / 4 : ℚ) * n ^ 1 * (M : ℚ) ^ 3 + (19 / 24 : ℚ) * n ^ 1 * (M : ℚ) ^ 2 + (19 / 4 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (-1 / 24 : ℚ) * (M : ℚ) ^ 4 + (-1 / 4 : ℚ) * (M : ℚ) ^ 3 + (1 / 24 : ℚ) * (M : ℚ) ^ 2 + (5 / 4 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; simp only [Q4_0]; push_cast; ring

def Q4_1 (n t : ℚ) : ℚ := (1 / 2 : ℚ) * n ^ 3 * t ^ 1 + (1 / 2 : ℚ) * n ^ 3 + (1 / 4 : ℚ) * n ^ 2 * t ^ 2 + (11 / 4 : ℚ) * n ^ 2 * t ^ 1 + (5 / 2 : ℚ) * n ^ 2 + (3 / 4 : ℚ) * n ^ 1 * t ^ 2 + (19 / 4 : ℚ) * n ^ 1 * t ^ 1 + (4 : ℚ) * n ^ 1 + (-1 / 24 : ℚ) * t ^ 4 + (-5 / 12 : ℚ) * t ^ 3 + (-23 / 24 : ℚ) * t ^ 2 + (5 / 12 : ℚ) * t ^ 1 + (1 : ℚ)

lemma S4_1 (n : ℚ) (M : ℕ) : ∑ x ∈ range M, Q4_1 n (x : ℚ) = (1 / 4 : ℚ) * n ^ 3 * (M : ℚ) ^ 2 + (1 / 4 : ℚ) * n ^ 3 * (M : ℚ) ^ 1 + (1 / 12 : ℚ) * n ^ 2 * (M : ℚ) ^ 3 + (5 / 4 : ℚ) * n ^ 2 * (M : ℚ) ^ 2 + (7 / 6 : ℚ) * n ^ 2 * (M : ℚ) ^ 1 + (1 / 4 : ℚ) * n ^ 1 * (M : ℚ) ^ 3 + (2 : ℚ) * n ^ 1 * (M : ℚ) ^ 2 + (7 / 4 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (-1 / 120 : ℚ) * (M : ℚ) ^ 5 + (-1 / 12 : ℚ) * (M : ℚ) ^ 4 + (-1 / 8 : ℚ) * (M : ℚ) ^ 3 + (7 / 12 : ℚ) * (M : ℚ) ^ 2 + (19 / 30 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; simp only [Q4_1]; push_cast; ring

def Q5_0 (n t : ℚ) : ℚ := (13 / 40 : ℚ) * n ^ 5 + (3 / 8 : ℚ) * n ^ 4 * t ^ 1 + (11 / 4 : ℚ) * n ^ 4 + (9 / 4 : ℚ) * n ^ 3 * t ^ 1 + (71 / 8 : ℚ) * n ^ 3 + (-1 / 12 : ℚ) * n ^ 2 * t ^ 3 + (-1 / 2 : ℚ) * n ^ 2 * t ^ 2 + (89 / 24 : ℚ) * n ^ 2 * t ^ 1 + (51 / 4 : ℚ) * n ^ 2 + (-1 / 24 : ℚ) * n ^ 1 * t ^ 4 + (-2 / 3 : ℚ) * n ^ 1 * t ^ 3 + (-71 / 24 : ℚ) * n ^ 1 * t ^ 2 + (-13 / 12 : ℚ) * n ^ 1 * t ^ 1 + (63 / 10 : ℚ) * n ^ 1 + (1 / 120 : ℚ) * t ^ 5 + (1 / 12 : ℚ) * t ^ 4 + (1 / 8 : ℚ) * t ^ 3 + (-7 / 12 : ℚ) * t ^ 2 + (-19 / 30 : ℚ) * t ^ 1 + (1 : ℚ)

lemma S5_0 (n : ℚ) (M : ℕ) : ∑ x ∈ range M, Q5_0 n (x : ℚ) = (13 / 40 : ℚ) * n ^ 5 * (M : ℚ) ^ 1 + (3 / 16 : ℚ) * n ^ 4 * (M : ℚ) ^ 2 + (41 / 16 : ℚ) * n ^ 4 * (M : ℚ) ^ 1 + (9 / 8 : ℚ) * n ^ 3 * (M : ℚ) ^ 2 + (31 / 4 : ℚ) * n ^ 3 * (M : ℚ) ^ 1 + (-1 / 48 : ℚ) * n ^ 2 * (M : ℚ) ^ 4 + (-1 / 8 : ℚ) * n ^ 2 * (M : ℚ) ^ 3 + (25 / 12 : ℚ) * n ^ 2 * (M : ℚ) ^ 2 + (173 / 16 : ℚ) * n ^ 2 * (M : ℚ) ^ 1 + (-1 / 120 : ℚ) * n ^ 1 * (M : ℚ) ^ 5 + (-7 / 48 : ℚ) * n ^ 1 * (M : ℚ) ^ 4 + (-2 / 3 : ℚ) * n ^ 1 * (M : ℚ) ^ 3 + (37 / 48 : ℚ) * n ^ 1 * (M : ℚ) ^ 2 + (127 / 20 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (1 / 720 : ℚ) * (M : ℚ) ^ 6 + (1 / 80 : ℚ) * (M : ℚ) ^ 5 + (-1 / 144 : ℚ) * (M : ℚ) ^ 4 + (-11 / 48 : ℚ) * (M : ℚ) ^ 3 + (1 / 180 : ℚ) * (M : ℚ) ^ 2 + (73 / 60 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; simp only [Q5_0]; push_cast; ring

def Q5_1 (n t : ℚ) : ℚ := (3 / 8 : ℚ) * n ^ 4 * t ^ 1 + (3 / 8 : ℚ) * n ^ 4 + (1 / 4 : ℚ) * n ^ 3 * t ^ 2 + (3 : ℚ) * n ^ 3 * t ^ 1 + (11 / 4 : ℚ) * n ^ 3 + (1 : ℚ) * n ^ 2 * t ^ 2 + (61 / 8 : ℚ) * n ^ 2 * t ^ 1 + (53 / 8 : ℚ) * n ^ 2 + (-1 / 24 : ℚ) * n ^ 1 * t ^ 4 + (-5 / 12 : ℚ) * n ^ 1 * t ^ 3 + (-5 / 24 : ℚ) * n ^ 1 * t ^ 2 + (65 / 12 : ℚ) * n ^ 1 * t ^ 1 + (21 / 4 : ℚ) * n ^ 1 + (-1 / 24 : ℚ) * t ^ 4 + (-5 / 12 : ℚ) * t ^ 3 + (-23 / 24 : ℚ) * t ^ 2 + (5 / 12 : ℚ) * t ^ 1 + (1 : ℚ)

lemma S5_1 (n : ℚ) (M : ℕ) : ∑ x ∈ range M, Q5_1 n (x : ℚ) = (3 / 16 : ℚ) * n ^ 4 * (M : ℚ) ^ 2 + (3 / 16 : ℚ) * n ^ 4 * (M : ℚ) ^ 1 + (1 / 12 : ℚ) * n ^ 3 * (M : ℚ) ^ 3 + (11 / 8 : ℚ) * n ^ 3 * (M : ℚ) ^ 2 + (31 / 24 : ℚ) * n ^ 3 * (M : ℚ) ^ 1 + (1 / 3 : ℚ) * n ^ 2 * (M : ℚ) ^ 3 + (53 / 16 : ℚ) * n ^ 2 * (M : ℚ) ^ 2 + (143 / 48 : ℚ) * n ^ 2 * (M : ℚ) ^ 1 + (-1 / 120 : ℚ) * n ^ 1 * (M : ℚ) ^ 5 + (-1 / 12 : ℚ) * n ^ 1 * (M : ℚ) ^ 4 + (1 / 8 : ℚ) * n ^ 1 * (M : ℚ) ^ 3 + (65 / 24 : ℚ) * n ^ 1 * (M : ℚ) ^ 2 + (301 / 120 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (-1 / 120 : ℚ) * (M : ℚ) ^ 5 + (-1 / 12 : ℚ) * (M : ℚ) ^ 4 + (-1 / 8 : ℚ) * (M : ℚ) ^ 3 + (7 / 12 : ℚ) * (M : ℚ) ^ 2 + (19 / 30 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; simp only [Q5_1]; push_cast; ring

lemma EC0 (n s t : ℕ) : (E n 0 s t : ℚ) = Q0_0 n t := by
  rw [E_zero]; simp [Q0_0]

lemma EC1_0 (n t : ℕ) (ht : t ≤ n) : (E n 1 0 t : ℚ) = Q1_0 n t := by
  rw [show 1 = 0 + 1 from rfl, E_succ]; push_cast
  rw [split3 n t ht]
  rw [sum_congr rfl (fun x hx => (show (if bad 0 t x = true then (0 : ℚ) else (E n 0 (nxt t x) x : ℚ)) = Q0_1 n (x : ℚ) from by
    simp only [mem_Ico] at hx
    rw [show bad 0 t x = false by simp [bad] <;> omega, show nxt t x = 1 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC0]; try simp [Q0_1, Q0_0]) : ∀ x ∈ Ico (t + 1) (n + 1), _ = _)]
  rw [Ico_sum (t + 1) (n + 1) (by omega), S0_1, S0_1]
  rw [sum_congr rfl (fun x hx => (show (if bad 0 t x = true then (0 : ℚ) else (E n 0 (nxt t x) x : ℚ)) = Q0_0 n (x : ℚ) from by
    simp only [mem_range] at hx
    rw [show bad 0 t x = false by simp [bad] <;> omega, show nxt t x = 0 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC0]; try simp [Q0_0]) : ∀ x ∈ range t, _ = _), S0_0]
  rw [show bad 0 t t = false by simp [bad], show nxt t t = 0 by simp [nxt]]
  simp only [Bool.false_eq_true, if_false]
  rw [EC0]
  simp only [Q0_0, Q0_1, Q1_0, sum_const_zero]
  push_cast; ring

lemma EC1_1 (n t : ℕ) (ht : t ≤ n) : (E n 1 1 t : ℚ) = Q1_1 n t := by
  rw [show 1 = 0 + 1 from rfl, E_succ]; push_cast
  rw [split3 n t ht]
  rw [sum_congr rfl (fun x hx => (show (if bad 1 t x = true then (0 : ℚ) else (E n 0 (nxt t x) x : ℚ)) = 0 from by
    simp only [mem_Ico] at hx
    rw [show bad 1 t x = true by simp [bad] <;> omega]; simp) : ∀ x ∈ Ico (t + 1) (n + 1), _ = _)]
  rw [sum_congr rfl (fun x hx => (show (if bad 1 t x = true then (0 : ℚ) else (E n 0 (nxt t x) x : ℚ)) = Q0_0 n (x : ℚ) from by
    simp only [mem_range] at hx
    rw [show bad 1 t x = false by simp [bad] <;> omega, show nxt t x = 0 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC0]; try simp [Q0_0]) : ∀ x ∈ range t, _ = _), S0_0]
  rw [show bad 1 t t = false by simp [bad], show nxt t t = 0 by simp [nxt]]
  simp only [Bool.false_eq_true, if_false]
  rw [EC0]
  simp only [Q0_0, Q0_1, Q1_1, sum_const_zero]
  push_cast; ring

lemma EC2_0 (n t : ℕ) (ht : t ≤ n) : (E n 2 0 t : ℚ) = Q2_0 n t := by
  rw [show 2 = 1 + 1 from rfl, E_succ]; push_cast
  rw [split3 n t ht]
  rw [sum_congr rfl (fun x hx => (show (if bad 0 t x = true then (0 : ℚ) else (E n 1 (nxt t x) x : ℚ)) = Q1_1 n (x : ℚ) from by
    simp only [mem_Ico] at hx
    rw [show bad 0 t x = false by simp [bad] <;> omega, show nxt t x = 1 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC1_1 n x (by omega)]) : ∀ x ∈ Ico (t + 1) (n + 1), _ = _)]
  rw [Ico_sum (t + 1) (n + 1) (by omega), S1_1, S1_1]
  rw [sum_congr rfl (fun x hx => (show (if bad 0 t x = true then (0 : ℚ) else (E n 1 (nxt t x) x : ℚ)) = Q1_0 n (x : ℚ) from by
    simp only [mem_range] at hx
    rw [show bad 0 t x = false by simp [bad] <;> omega, show nxt t x = 0 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC1_0 n x (by omega)]) : ∀ x ∈ range t, _ = _), S1_0]
  rw [show bad 0 t t = false by simp [bad], show nxt t t = 0 by simp [nxt]]
  simp only [Bool.false_eq_true, if_false]
  rw [EC1_0 n t ht]
  simp only [Q1_0, Q1_1, Q2_0, sum_const_zero]
  push_cast; ring

lemma EC2_1 (n t : ℕ) (ht : t ≤ n) : (E n 2 1 t : ℚ) = Q2_1 n t := by
  rw [show 2 = 1 + 1 from rfl, E_succ]; push_cast
  rw [split3 n t ht]
  rw [sum_congr rfl (fun x hx => (show (if bad 1 t x = true then (0 : ℚ) else (E n 1 (nxt t x) x : ℚ)) = 0 from by
    simp only [mem_Ico] at hx
    rw [show bad 1 t x = true by simp [bad] <;> omega]; simp) : ∀ x ∈ Ico (t + 1) (n + 1), _ = _)]
  rw [sum_congr rfl (fun x hx => (show (if bad 1 t x = true then (0 : ℚ) else (E n 1 (nxt t x) x : ℚ)) = Q1_0 n (x : ℚ) from by
    simp only [mem_range] at hx
    rw [show bad 1 t x = false by simp [bad] <;> omega, show nxt t x = 0 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC1_0 n x (by omega)]) : ∀ x ∈ range t, _ = _), S1_0]
  rw [show bad 1 t t = false by simp [bad], show nxt t t = 0 by simp [nxt]]
  simp only [Bool.false_eq_true, if_false]
  rw [EC1_0 n t ht]
  simp only [Q1_0, Q1_1, Q2_1, sum_const_zero]
  push_cast; ring

lemma EC3_0 (n t : ℕ) (ht : t ≤ n) : (E n 3 0 t : ℚ) = Q3_0 n t := by
  rw [show 3 = 2 + 1 from rfl, E_succ]; push_cast
  rw [split3 n t ht]
  rw [sum_congr rfl (fun x hx => (show (if bad 0 t x = true then (0 : ℚ) else (E n 2 (nxt t x) x : ℚ)) = Q2_1 n (x : ℚ) from by
    simp only [mem_Ico] at hx
    rw [show bad 0 t x = false by simp [bad] <;> omega, show nxt t x = 1 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC2_1 n x (by omega)]) : ∀ x ∈ Ico (t + 1) (n + 1), _ = _)]
  rw [Ico_sum (t + 1) (n + 1) (by omega), S2_1, S2_1]
  rw [sum_congr rfl (fun x hx => (show (if bad 0 t x = true then (0 : ℚ) else (E n 2 (nxt t x) x : ℚ)) = Q2_0 n (x : ℚ) from by
    simp only [mem_range] at hx
    rw [show bad 0 t x = false by simp [bad] <;> omega, show nxt t x = 0 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC2_0 n x (by omega)]) : ∀ x ∈ range t, _ = _), S2_0]
  rw [show bad 0 t t = false by simp [bad], show nxt t t = 0 by simp [nxt]]
  simp only [Bool.false_eq_true, if_false]
  rw [EC2_0 n t ht]
  simp only [Q2_0, Q2_1, Q3_0, sum_const_zero]
  push_cast; ring

lemma EC3_1 (n t : ℕ) (ht : t ≤ n) : (E n 3 1 t : ℚ) = Q3_1 n t := by
  rw [show 3 = 2 + 1 from rfl, E_succ]; push_cast
  rw [split3 n t ht]
  rw [sum_congr rfl (fun x hx => (show (if bad 1 t x = true then (0 : ℚ) else (E n 2 (nxt t x) x : ℚ)) = 0 from by
    simp only [mem_Ico] at hx
    rw [show bad 1 t x = true by simp [bad] <;> omega]; simp) : ∀ x ∈ Ico (t + 1) (n + 1), _ = _)]
  rw [sum_congr rfl (fun x hx => (show (if bad 1 t x = true then (0 : ℚ) else (E n 2 (nxt t x) x : ℚ)) = Q2_0 n (x : ℚ) from by
    simp only [mem_range] at hx
    rw [show bad 1 t x = false by simp [bad] <;> omega, show nxt t x = 0 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC2_0 n x (by omega)]) : ∀ x ∈ range t, _ = _), S2_0]
  rw [show bad 1 t t = false by simp [bad], show nxt t t = 0 by simp [nxt]]
  simp only [Bool.false_eq_true, if_false]
  rw [EC2_0 n t ht]
  simp only [Q2_0, Q2_1, Q3_1, sum_const_zero]
  push_cast; ring

lemma EC4_0 (n t : ℕ) (ht : t ≤ n) : (E n 4 0 t : ℚ) = Q4_0 n t := by
  rw [show 4 = 3 + 1 from rfl, E_succ]; push_cast
  rw [split3 n t ht]
  rw [sum_congr rfl (fun x hx => (show (if bad 0 t x = true then (0 : ℚ) else (E n 3 (nxt t x) x : ℚ)) = Q3_1 n (x : ℚ) from by
    simp only [mem_Ico] at hx
    rw [show bad 0 t x = false by simp [bad] <;> omega, show nxt t x = 1 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC3_1 n x (by omega)]) : ∀ x ∈ Ico (t + 1) (n + 1), _ = _)]
  rw [Ico_sum (t + 1) (n + 1) (by omega), S3_1, S3_1]
  rw [sum_congr rfl (fun x hx => (show (if bad 0 t x = true then (0 : ℚ) else (E n 3 (nxt t x) x : ℚ)) = Q3_0 n (x : ℚ) from by
    simp only [mem_range] at hx
    rw [show bad 0 t x = false by simp [bad] <;> omega, show nxt t x = 0 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC3_0 n x (by omega)]) : ∀ x ∈ range t, _ = _), S3_0]
  rw [show bad 0 t t = false by simp [bad], show nxt t t = 0 by simp [nxt]]
  simp only [Bool.false_eq_true, if_false]
  rw [EC3_0 n t ht]
  simp only [Q3_0, Q3_1, Q4_0, sum_const_zero]
  push_cast; ring

lemma EC4_1 (n t : ℕ) (ht : t ≤ n) : (E n 4 1 t : ℚ) = Q4_1 n t := by
  rw [show 4 = 3 + 1 from rfl, E_succ]; push_cast
  rw [split3 n t ht]
  rw [sum_congr rfl (fun x hx => (show (if bad 1 t x = true then (0 : ℚ) else (E n 3 (nxt t x) x : ℚ)) = 0 from by
    simp only [mem_Ico] at hx
    rw [show bad 1 t x = true by simp [bad] <;> omega]; simp) : ∀ x ∈ Ico (t + 1) (n + 1), _ = _)]
  rw [sum_congr rfl (fun x hx => (show (if bad 1 t x = true then (0 : ℚ) else (E n 3 (nxt t x) x : ℚ)) = Q3_0 n (x : ℚ) from by
    simp only [mem_range] at hx
    rw [show bad 1 t x = false by simp [bad] <;> omega, show nxt t x = 0 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC3_0 n x (by omega)]) : ∀ x ∈ range t, _ = _), S3_0]
  rw [show bad 1 t t = false by simp [bad], show nxt t t = 0 by simp [nxt]]
  simp only [Bool.false_eq_true, if_false]
  rw [EC3_0 n t ht]
  simp only [Q3_0, Q3_1, Q4_1, sum_const_zero]
  push_cast; ring

lemma EC5_0 (n t : ℕ) (ht : t ≤ n) : (E n 5 0 t : ℚ) = Q5_0 n t := by
  rw [show 5 = 4 + 1 from rfl, E_succ]; push_cast
  rw [split3 n t ht]
  rw [sum_congr rfl (fun x hx => (show (if bad 0 t x = true then (0 : ℚ) else (E n 4 (nxt t x) x : ℚ)) = Q4_1 n (x : ℚ) from by
    simp only [mem_Ico] at hx
    rw [show bad 0 t x = false by simp [bad] <;> omega, show nxt t x = 1 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC4_1 n x (by omega)]) : ∀ x ∈ Ico (t + 1) (n + 1), _ = _)]
  rw [Ico_sum (t + 1) (n + 1) (by omega), S4_1, S4_1]
  rw [sum_congr rfl (fun x hx => (show (if bad 0 t x = true then (0 : ℚ) else (E n 4 (nxt t x) x : ℚ)) = Q4_0 n (x : ℚ) from by
    simp only [mem_range] at hx
    rw [show bad 0 t x = false by simp [bad] <;> omega, show nxt t x = 0 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC4_0 n x (by omega)]) : ∀ x ∈ range t, _ = _), S4_0]
  rw [show bad 0 t t = false by simp [bad], show nxt t t = 0 by simp [nxt]]
  simp only [Bool.false_eq_true, if_false]
  rw [EC4_0 n t ht]
  simp only [Q4_0, Q4_1, Q5_0, sum_const_zero]
  push_cast; ring

lemma EC5_1 (n t : ℕ) (ht : t ≤ n) : (E n 5 1 t : ℚ) = Q5_1 n t := by
  rw [show 5 = 4 + 1 from rfl, E_succ]; push_cast
  rw [split3 n t ht]
  rw [sum_congr rfl (fun x hx => (show (if bad 1 t x = true then (0 : ℚ) else (E n 4 (nxt t x) x : ℚ)) = 0 from by
    simp only [mem_Ico] at hx
    rw [show bad 1 t x = true by simp [bad] <;> omega]; simp) : ∀ x ∈ Ico (t + 1) (n + 1), _ = _)]
  rw [sum_congr rfl (fun x hx => (show (if bad 1 t x = true then (0 : ℚ) else (E n 4 (nxt t x) x : ℚ)) = Q4_0 n (x : ℚ) from by
    simp only [mem_range] at hx
    rw [show bad 1 t x = false by simp [bad] <;> omega, show nxt t x = 0 by simp [nxt] <;> omega]
    simp only [Bool.false_eq_true, if_false]
    rw [EC4_0 n x (by omega)]) : ∀ x ∈ range t, _ = _), S4_0]
  rw [show bad 1 t t = false by simp [bad], show nxt t t = 0 by simp [nxt]]
  simp only [Bool.false_eq_true, if_false]
  rw [EC4_0 n t ht]
  simp only [Q4_0, Q4_1, Q5_1, sum_const_zero]
  push_cast; ring

lemma a_eq (n : ℕ) : a n = ∑ t ∈ range (n + 1), E n 5 0 t := by
  have e1 : a n = ((arr n 6).filter
      (fun v => (fun x w => goodS 0 x (List.ofFn w)) (v 0) (Fin.tail v))).card := by
    unfold a; congr 1; apply filter_congr; intro v _; rw [ofFn_eq, ok1]
  rw [e1]; exact card_cons' n 5 (fun x w => goodS 0 x (List.ofFn w))

lemma closed (n : ℕ) : (a n : ℚ) = (349 / 720 : ℚ) * (n : ℚ) ^ 6 + (321 / 80 : ℚ) * (n : ℚ) ^ 5 + (1883 / 144 : ℚ) * (n : ℚ) ^ 4 + (1013 / 48 : ℚ) * (n : ℚ) ^ 3 + (3139 / 180 : ℚ) * (n : ℚ) ^ 2 + (413 / 60 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ) := by
  rw [a_eq]; push_cast
  rw [sum_congr rfl (fun t ht => (show (E n 5 0 t : ℚ) = Q5_0 n t from by
    simp only [mem_range] at ht
    exact EC5_0 n t (by omega)))]
  rw [S5_0]; push_cast; ring

end OMA.P200788

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a200788.main := by
  ext m
  have hX : ((1 - X) ^ 7 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (-7 : ℚ) * X ^ 1 + C (21 : ℚ) * X ^ 2 + C (-35 : ℚ) * X ^ 3 + C (35 : ℚ) * X ^ 4 + C (-21 : ℚ) * X ^ 5 + C (7 : ℚ) * X ^ 6 + C (-1 : ℚ) * X ^ 7 := by
    simp only [map_neg, map_one, map_ofNat, map_natCast]; ring
  rw [hX]
  have hN : (X * (64 + 174 * X + 126 * X ^ 2 - 30 * X ^ 3 + 21 * X ^ 4 - 7 * X ^ 5 + X ^ 6) : PowerSeries ℚ) = X ^ 1 * C (64 : ℚ) + X ^ 2 * C (174 : ℚ) + X ^ 3 * C (126 : ℚ) + X ^ 4 * C (-30 : ℚ) + X ^ 5 * C (21 : ℚ) + X ^ 6 * C (-7 : ℚ) + X ^ 7 * C (1 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hN]
  simp only [mul_add, map_add, coeff_mk, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mul_C, coeff_X,
    Nat.zero_le, if_true, Nat.sub_zero]
  have t1 : (OMA.S_oeis_a200788.a 1 : ℚ) = 64 := by rw [OMA.P200788.closed]; norm_num
  have t2 : (OMA.S_oeis_a200788.a 2 : ℚ) = 622 := by rw [OMA.P200788.closed]; norm_num
  have t3 : (OMA.S_oeis_a200788.a 3 : ℚ) = 3136 := by rw [OMA.P200788.closed]; norm_num
  have t4 : (OMA.S_oeis_a200788.a 4 : ℚ) = 11100 := by rw [OMA.P200788.closed]; norm_num
  have t5 : (OMA.S_oeis_a200788.a 5 : ℚ) = 31395 := by rw [OMA.P200788.closed]; norm_num
  have t6 : (OMA.S_oeis_a200788.a 6 : ℚ) = 75992 := by rw [OMA.P200788.closed]; norm_num
  have t7 : (OMA.S_oeis_a200788.a 7 : ℚ) = 164004 := by rw [OMA.P200788.closed]; norm_num
  have t8 : (OMA.S_oeis_a200788.a 8 : ℚ) = 324087 := by rw [OMA.P200788.closed]; norm_num
  rcases Nat.lt_or_ge m 8 with hm | hm
  · interval_cases m <;> norm_num [t1, t2, t3, t4, t5, t6, t7, t8, ]
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 8 := ⟨m - 8, by omega⟩
    simp only [if_pos (show 1 ≤ p + 8 by omega), if_pos (show 2 ≤ p + 8 by omega), if_pos (show 3 ≤ p + 8 by omega), if_pos (show 4 ≤ p + 8 by omega), if_pos (show 5 ≤ p + 8 by omega), if_pos (show 6 ≤ p + 8 by omega), if_pos (show 7 ≤ p + 8 by omega)]
    try simp only [if_neg (show ¬ (p + 8 = 0) by omega), if_neg (show ¬ (p + 8 = 1) by omega), if_neg (show ¬ (p + 8 = 2) by omega), if_neg (show ¬ (p + 8 = 3) by omega), if_neg (show ¬ (p + 8 = 4) by omega), if_neg (show ¬ (p + 8 = 5) by omega), if_neg (show ¬ (p + 8 = 6) by omega), if_neg (show ¬ (p + 8 = 7) by omega)]
    try simp only [if_neg (show ¬ (p + 8 - 0 = 0) by omega), if_neg (show ¬ (p + 8 - 1 = 0) by omega), if_neg (show ¬ (p + 8 - 2 = 0) by omega), if_neg (show ¬ (p + 8 - 3 = 0) by omega), if_neg (show ¬ (p + 8 - 4 = 0) by omega), if_neg (show ¬ (p + 8 - 5 = 0) by omega), if_neg (show ¬ (p + 8 - 6 = 0) by omega), if_neg (show ¬ (p + 8 - 7 = 0) by omega)]
    rw [show p + 8 - 1 = p + 7 by omega, show p + 8 - 2 = p + 6 by omega, show p + 8 - 3 = p + 5 by omega, show p + 8 - 4 = p + 4 by omega, show p + 8 - 5 = p + 3 by omega, show p + 8 - 6 = p + 2 by omega, show p + 8 - 7 = p + 1 by omega]
    try simp only [if_neg (show ¬ (p + 8 = 0) by omega), if_neg (show ¬ (p + 7 = 0) by omega), if_neg (show ¬ (p + 6 = 0) by omega), if_neg (show ¬ (p + 5 = 0) by omega), if_neg (show ¬ (p + 4 = 0) by omega), if_neg (show ¬ (p + 3 = 0) by omega), if_neg (show ¬ (p + 2 = 0) by omega), if_neg (show ¬ (p + 1 = 0) by omega)]
    rw [OMA.P200788.closed (p + 8), OMA.P200788.closed (p + 7), OMA.P200788.closed (p + 6), OMA.P200788.closed (p + 5), OMA.P200788.closed (p + 4), OMA.P200788.closed (p + 3), OMA.P200788.closed (p + 2), OMA.P200788.closed (p + 1)]
    push_cast
    ring
