import OMAStatements.S_oeis_a269439
import Mathlib

/-! Proof for OEIS A269439: let `E_m(t, b)` count the ways to append `m` entries to a list
with last entry `t` so that all new repeated values are `≤ b` and non-increasing. Then
`E_(m+1)(t, b) = Σ_(x ≠ t) E_m(x, b) + [t ≤ b] E_m(t, t)` with `E_0 = 1`, and `E_m(t, b)` is an
explicit polynomial `P_m(n, t, b)` for `t ≤ b` and `Q_m(n, b)` for `t > b` (by induction, splitting
the sum at `b`). Summing `P_(L-1)(n, t, n)` over the first entry gives a polynomial for `a(n)`; the
g.f. follows coefficientwise.
Credit: Sudharsan Rajendiran -/

namespace OMA.P269439
open OMA.S_oeis_a269439 Finset

lemma repVals_cons (x h : ℕ) (t : List ℕ) :
    repVals (x :: h :: t) = (if h = x then [h] else []) ++ repVals (h :: t) := rfl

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

/-- `good b l`: the repeated values of `l`, preceded by the bound `b`, are non-increasing. -/
def good (b : ℕ) (l : List ℕ) : Bool := decide ((b :: repVals l).IsChain (· ≥ ·))

lemma good_cons (b t x : ℕ) (l : List ℕ) :
    good b (t :: x :: l) = if x = t then (decide (t ≤ b) && good t (x :: l)) else good b (x :: l) := by
  by_cases h : x = t
  · subst h; simp [good, repVals_cons, List.isChain_cons_cons]
  · simp [good, repVals_cons, h]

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

/-- swap the two sums of `card_cons`. -/
lemma card_cons' (n L : ℕ) (Q : ℕ → (Fin L → ℕ) → Bool) :
    ((arr n (L + 1)).filter (fun v => Q (v 0) (Fin.tail v))).card =
      ∑ x ∈ range (n + 1), ((arr n L).filter (fun w => Q x w)).card := by
  rw [card_cons]; simp only [card_filter]; exact sum_comm

lemma ofFn_eq {L : ℕ} (v : Fin (L + 1) → ℕ) : List.ofFn v = v 0 :: List.ofFn (Fin.tail v) := by
  rw [List.ofFn_succ]; rfl

/-- ways to continue a list with head `t` by `m` more entries, all repeats `≤ b` and non-increasing. -/
def E (n m t b : ℕ) : ℕ := ((arr n m).filter (fun w => good b (t :: List.ofFn w))).card

lemma E_zero (n t b : ℕ) : E n 0 t b = 1 := by
  unfold E
  rw [filter_true_of_mem (fun w _ => by simp [good, repVals])]
  simp

lemma E_succ (n m t b : ℕ) : E n (m + 1) t b =
    ∑ x ∈ range (n + 1), (if x = t then (if t ≤ b then E n m t t else 0) else E n m x b) := by
  have e1 : E n (m + 1) t b = ((arr n (m + 1)).filter
      (fun v => (fun x w => good b (t :: x :: List.ofFn w)) (v 0) (Fin.tail v))).card := by
    unfold E; congr 1; apply filter_congr; intro v _; rw [ofFn_eq]
  rw [e1]; refine (card_cons' n m (fun x w => good b (t :: x :: List.ofFn w))).trans ?_
  apply sum_congr rfl; intro x _
  have e2 : (arr n m).filter (fun w => good b (t :: x :: List.ofFn w)) =
      (arr n m).filter (fun w => (if x = t then (decide (t ≤ b) && good t (x :: List.ofFn w))
        else good b (x :: List.ofFn w)) = true) := filter_congr (fun w _ => by rw [good_cons])
  rw [e2]
  by_cases hx : x = t
  · subst hx
    by_cases hb : x ≤ b
    · simp only [if_true, hb, decide_true, Bool.true_and]; rfl
    · simp only [if_true, hb, decide_false, Bool.false_and]; simp
  · simp only [hx, if_false]; rfl

lemma ite_sum (s : Finset ℕ) (t : ℕ) (ht : t ∈ s) (A : ℚ) (B : ℕ → ℚ) :
    ∑ x ∈ s, (if x = t then A else B x) = ∑ x ∈ s, B x - B t + A := by
  rw [← add_sum_erase s _ ht, ← add_sum_erase s B ht, if_pos rfl,
    sum_congr rfl (fun x hx => if_neg (ne_of_mem_erase hx))]
  ring

lemma split_sum (n b : ℕ) (hb : b ≤ n) (g : ℕ → ℚ) (c : ℚ) (hg : ∀ x, b < x → x ≤ n → g x = c) :
    ∑ x ∈ range (n + 1), g x = ∑ x ∈ range (b + 1), g x + ((n : ℚ) - b) * c := by
  rw [← sum_range_add_sum_Ico g (show b + 1 ≤ n + 1 by omega)]
  congr 1
  rw [sum_congr rfl (fun x hx => by simp only [mem_Ico] at hx; exact hg x (by omega) (by omega)),
    sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [show n + 1 - (b + 1) = n - b by omega, Nat.cast_sub hb]

def P0 (n t b : ℚ) : ℚ := (1 : ℚ)
def Q0 (n b : ℚ) : ℚ := (1 : ℚ)

def P1 (n t b : ℚ) : ℚ := (1 : ℚ) * n ^ 1 + (1 : ℚ)
def Q1 (n b : ℚ) : ℚ := (1 : ℚ) * n ^ 1

def P2 (n t b : ℚ) : ℚ := (1 : ℚ) * n ^ 2 + (1 : ℚ) * n ^ 1 + (1 : ℚ) * b ^ 1 + (1 : ℚ)
def Q2 (n b : ℚ) : ℚ := (1 : ℚ) * n ^ 2 + (1 : ℚ) * b ^ 1 + (1 : ℚ)

def P3 (n t b : ℚ) : ℚ := (1 : ℚ) * n ^ 3 + (1 : ℚ) * n ^ 2 + (2 : ℚ) * n ^ 1 * b ^ 1 + (2 : ℚ) * n ^ 1 + (1 : ℚ) * t ^ 1 + (1 : ℚ)
def Q3 (n b : ℚ) : ℚ := (1 : ℚ) * n ^ 3 + (2 : ℚ) * n ^ 1 * b ^ 1 + (2 : ℚ) * n ^ 1

def P4 (n t b : ℚ) : ℚ := (1 : ℚ) * n ^ 4 + (1 : ℚ) * n ^ 3 + (3 : ℚ) * n ^ 2 * b ^ 1 + (3 : ℚ) * n ^ 2 + (2 : ℚ) * n ^ 1 * t ^ 1 + (2 : ℚ) * n ^ 1 + (1 / 2 : ℚ) * b ^ 2 + (3 / 2 : ℚ) * b ^ 1 + (1 : ℚ)
def Q4 (n b : ℚ) : ℚ := (1 : ℚ) * n ^ 4 + (3 : ℚ) * n ^ 2 * b ^ 1 + (3 : ℚ) * n ^ 2 + (1 / 2 : ℚ) * b ^ 2 + (3 / 2 : ℚ) * b ^ 1 + (1 : ℚ)

def P5 (n t b : ℚ) : ℚ := (1 : ℚ) * n ^ 5 + (1 : ℚ) * n ^ 4 + (4 : ℚ) * n ^ 3 * b ^ 1 + (4 : ℚ) * n ^ 3 + (3 : ℚ) * n ^ 2 * t ^ 1 + (3 : ℚ) * n ^ 2 + (3 / 2 : ℚ) * n ^ 1 * b ^ 2 + (9 / 2 : ℚ) * n ^ 1 * b ^ 1 + (3 : ℚ) * n ^ 1 + (1 / 2 : ℚ) * t ^ 2 + (3 / 2 : ℚ) * t ^ 1 + (1 : ℚ)
def Q5 (n b : ℚ) : ℚ := (1 : ℚ) * n ^ 5 + (4 : ℚ) * n ^ 3 * b ^ 1 + (4 : ℚ) * n ^ 3 + (3 / 2 : ℚ) * n ^ 1 * b ^ 2 + (9 / 2 : ℚ) * n ^ 1 * b ^ 1 + (3 : ℚ) * n ^ 1

def P6 (n t b : ℚ) : ℚ := (1 : ℚ) * n ^ 6 + (1 : ℚ) * n ^ 5 + (5 : ℚ) * n ^ 4 * b ^ 1 + (5 : ℚ) * n ^ 4 + (4 : ℚ) * n ^ 3 * t ^ 1 + (4 : ℚ) * n ^ 3 + (3 : ℚ) * n ^ 2 * b ^ 2 + (9 : ℚ) * n ^ 2 * b ^ 1 + (6 : ℚ) * n ^ 2 + (3 / 2 : ℚ) * n ^ 1 * t ^ 2 + (9 / 2 : ℚ) * n ^ 1 * t ^ 1 + (3 : ℚ) * n ^ 1 + (1 / 6 : ℚ) * b ^ 3 + (1 : ℚ) * b ^ 2 + (11 / 6 : ℚ) * b ^ 1 + (1 : ℚ)
def Q6 (n b : ℚ) : ℚ := (1 : ℚ) * n ^ 6 + (5 : ℚ) * n ^ 4 * b ^ 1 + (5 : ℚ) * n ^ 4 + (3 : ℚ) * n ^ 2 * b ^ 2 + (9 : ℚ) * n ^ 2 * b ^ 1 + (6 : ℚ) * n ^ 2 + (1 / 6 : ℚ) * b ^ 3 + (1 : ℚ) * b ^ 2 + (11 / 6 : ℚ) * b ^ 1 + (1 : ℚ)

def P7 (n t b : ℚ) : ℚ := (1 : ℚ) * n ^ 7 + (1 : ℚ) * n ^ 6 + (6 : ℚ) * n ^ 5 * b ^ 1 + (6 : ℚ) * n ^ 5 + (5 : ℚ) * n ^ 4 * t ^ 1 + (5 : ℚ) * n ^ 4 + (5 : ℚ) * n ^ 3 * b ^ 2 + (15 : ℚ) * n ^ 3 * b ^ 1 + (10 : ℚ) * n ^ 3 + (3 : ℚ) * n ^ 2 * t ^ 2 + (9 : ℚ) * n ^ 2 * t ^ 1 + (6 : ℚ) * n ^ 2 + (2 / 3 : ℚ) * n ^ 1 * b ^ 3 + (4 : ℚ) * n ^ 1 * b ^ 2 + (22 / 3 : ℚ) * n ^ 1 * b ^ 1 + (4 : ℚ) * n ^ 1 + (1 / 6 : ℚ) * t ^ 3 + (1 : ℚ) * t ^ 2 + (11 / 6 : ℚ) * t ^ 1 + (1 : ℚ)
def Q7 (n b : ℚ) : ℚ := (1 : ℚ) * n ^ 7 + (6 : ℚ) * n ^ 5 * b ^ 1 + (6 : ℚ) * n ^ 5 + (5 : ℚ) * n ^ 3 * b ^ 2 + (15 : ℚ) * n ^ 3 * b ^ 1 + (10 : ℚ) * n ^ 3 + (2 / 3 : ℚ) * n ^ 1 * b ^ 3 + (4 : ℚ) * n ^ 1 * b ^ 2 + (22 / 3 : ℚ) * n ^ 1 * b ^ 1 + (4 : ℚ) * n ^ 1

lemma SP0 (n b : ℚ) (M : ℕ) : ∑ x ∈ range M, P0 n (x : ℚ) b = (1 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp [P0]
  | succ M ih => rw [sum_range_succ, ih]; simp only [P0]; push_cast; ring

lemma SP1 (n b : ℚ) (M : ℕ) : ∑ x ∈ range M, P1 n (x : ℚ) b = (1 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (1 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp [P1]
  | succ M ih => rw [sum_range_succ, ih]; simp only [P1]; push_cast; ring

lemma SP2 (n b : ℚ) (M : ℕ) : ∑ x ∈ range M, P2 n (x : ℚ) b = (1 : ℚ) * n ^ 2 * (M : ℚ) ^ 1 + (1 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (1 : ℚ) * b ^ 1 * (M : ℚ) ^ 1 + (1 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp [P2]
  | succ M ih => rw [sum_range_succ, ih]; simp only [P2]; push_cast; ring

lemma SP3 (n b : ℚ) (M : ℕ) : ∑ x ∈ range M, P3 n (x : ℚ) b = (1 : ℚ) * n ^ 3 * (M : ℚ) ^ 1 + (1 : ℚ) * n ^ 2 * (M : ℚ) ^ 1 + (2 : ℚ) * n ^ 1 * b ^ 1 * (M : ℚ) ^ 1 + (2 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (1 / 2 : ℚ) * (M : ℚ) ^ 2 + (1 / 2 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp [P3]
  | succ M ih => rw [sum_range_succ, ih]; simp only [P3]; push_cast; ring

lemma SP4 (n b : ℚ) (M : ℕ) : ∑ x ∈ range M, P4 n (x : ℚ) b = (1 : ℚ) * n ^ 4 * (M : ℚ) ^ 1 + (1 : ℚ) * n ^ 3 * (M : ℚ) ^ 1 + (3 : ℚ) * n ^ 2 * b ^ 1 * (M : ℚ) ^ 1 + (3 : ℚ) * n ^ 2 * (M : ℚ) ^ 1 + (1 : ℚ) * n ^ 1 * (M : ℚ) ^ 2 + (1 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (1 / 2 : ℚ) * b ^ 2 * (M : ℚ) ^ 1 + (3 / 2 : ℚ) * b ^ 1 * (M : ℚ) ^ 1 + (1 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp [P4]
  | succ M ih => rw [sum_range_succ, ih]; simp only [P4]; push_cast; ring

lemma SP5 (n b : ℚ) (M : ℕ) : ∑ x ∈ range M, P5 n (x : ℚ) b = (1 : ℚ) * n ^ 5 * (M : ℚ) ^ 1 + (1 : ℚ) * n ^ 4 * (M : ℚ) ^ 1 + (4 : ℚ) * n ^ 3 * b ^ 1 * (M : ℚ) ^ 1 + (4 : ℚ) * n ^ 3 * (M : ℚ) ^ 1 + (3 / 2 : ℚ) * n ^ 2 * (M : ℚ) ^ 2 + (3 / 2 : ℚ) * n ^ 2 * (M : ℚ) ^ 1 + (3 / 2 : ℚ) * n ^ 1 * b ^ 2 * (M : ℚ) ^ 1 + (9 / 2 : ℚ) * n ^ 1 * b ^ 1 * (M : ℚ) ^ 1 + (3 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (1 / 6 : ℚ) * (M : ℚ) ^ 3 + (1 / 2 : ℚ) * (M : ℚ) ^ 2 + (1 / 3 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp [P5]
  | succ M ih => rw [sum_range_succ, ih]; simp only [P5]; push_cast; ring

lemma SP6 (n b : ℚ) (M : ℕ) : ∑ x ∈ range M, P6 n (x : ℚ) b = (1 : ℚ) * n ^ 6 * (M : ℚ) ^ 1 + (1 : ℚ) * n ^ 5 * (M : ℚ) ^ 1 + (5 : ℚ) * n ^ 4 * b ^ 1 * (M : ℚ) ^ 1 + (5 : ℚ) * n ^ 4 * (M : ℚ) ^ 1 + (2 : ℚ) * n ^ 3 * (M : ℚ) ^ 2 + (2 : ℚ) * n ^ 3 * (M : ℚ) ^ 1 + (3 : ℚ) * n ^ 2 * b ^ 2 * (M : ℚ) ^ 1 + (9 : ℚ) * n ^ 2 * b ^ 1 * (M : ℚ) ^ 1 + (6 : ℚ) * n ^ 2 * (M : ℚ) ^ 1 + (1 / 2 : ℚ) * n ^ 1 * (M : ℚ) ^ 3 + (3 / 2 : ℚ) * n ^ 1 * (M : ℚ) ^ 2 + (1 : ℚ) * n ^ 1 * (M : ℚ) ^ 1 + (1 / 6 : ℚ) * b ^ 3 * (M : ℚ) ^ 1 + (1 : ℚ) * b ^ 2 * (M : ℚ) ^ 1 + (11 / 6 : ℚ) * b ^ 1 * (M : ℚ) ^ 1 + (1 : ℚ) * (M : ℚ) ^ 1 := by
  induction M with
  | zero => simp [P6]
  | succ M ih => rw [sum_range_succ, ih]; simp only [P6]; push_cast; ring

lemma EC0 (n t b : ℕ) : (E n 0 t b : ℚ) = if t ≤ b then P0 n t b else Q0 n b := by
  rw [E_zero]; simp [P0, Q0]

lemma EC1 (n t b : ℕ) (ht : t ≤ n) (hb : b ≤ n) :
    (E n 1 t b : ℚ) = if t ≤ b then P1 n t b else Q1 n b := by
  rw [E_succ]; push_cast
  rw [ite_sum _ t (by simp; omega)]
  rw [split_sum n b hb (fun x => (E n 0 x b : ℚ)) (Q0 n b)
    (fun x hx hxn => by rw [EC0]; rw [if_neg (by omega)])]
  rw [sum_congr rfl (fun x hx => (show (E n 0 x b : ℚ) = P0 n x b from by
    simp only [mem_range] at hx
    rw [EC0]; exact if_pos (by omega)))]
  rw [SP0]
  rw [EC0, EC0]
  rw [if_pos (le_refl t)]
  split_ifs with h
  · simp only [P0, Q0, P1]; push_cast; ring
  · simp only [P0, Q0, Q1]; push_cast; ring

lemma EC2 (n t b : ℕ) (ht : t ≤ n) (hb : b ≤ n) :
    (E n 2 t b : ℚ) = if t ≤ b then P2 n t b else Q2 n b := by
  rw [E_succ]; push_cast
  rw [ite_sum _ t (by simp; omega)]
  rw [split_sum n b hb (fun x => (E n 1 x b : ℚ)) (Q1 n b)
    (fun x hx hxn => by rw [EC1 n x b hxn hb]; rw [if_neg (by omega)])]
  rw [sum_congr rfl (fun x hx => (show (E n 1 x b : ℚ) = P1 n x b from by
    simp only [mem_range] at hx
    rw [EC1 n x b (by omega) hb]; exact if_pos (by omega)))]
  rw [SP1]
  rw [EC1 n t b ht hb, EC1 n t t ht ht]
  rw [if_pos (le_refl t)]
  split_ifs with h
  · simp only [P1, Q1, P2]; push_cast; ring
  · simp only [P1, Q1, Q2]; push_cast; ring

lemma EC3 (n t b : ℕ) (ht : t ≤ n) (hb : b ≤ n) :
    (E n 3 t b : ℚ) = if t ≤ b then P3 n t b else Q3 n b := by
  rw [E_succ]; push_cast
  rw [ite_sum _ t (by simp; omega)]
  rw [split_sum n b hb (fun x => (E n 2 x b : ℚ)) (Q2 n b)
    (fun x hx hxn => by rw [EC2 n x b hxn hb]; rw [if_neg (by omega)])]
  rw [sum_congr rfl (fun x hx => (show (E n 2 x b : ℚ) = P2 n x b from by
    simp only [mem_range] at hx
    rw [EC2 n x b (by omega) hb]; exact if_pos (by omega)))]
  rw [SP2]
  rw [EC2 n t b ht hb, EC2 n t t ht ht]
  rw [if_pos (le_refl t)]
  split_ifs with h
  · simp only [P2, Q2, P3]; push_cast; ring
  · simp only [P2, Q2, Q3]; push_cast; ring

lemma EC4 (n t b : ℕ) (ht : t ≤ n) (hb : b ≤ n) :
    (E n 4 t b : ℚ) = if t ≤ b then P4 n t b else Q4 n b := by
  rw [E_succ]; push_cast
  rw [ite_sum _ t (by simp; omega)]
  rw [split_sum n b hb (fun x => (E n 3 x b : ℚ)) (Q3 n b)
    (fun x hx hxn => by rw [EC3 n x b hxn hb]; rw [if_neg (by omega)])]
  rw [sum_congr rfl (fun x hx => (show (E n 3 x b : ℚ) = P3 n x b from by
    simp only [mem_range] at hx
    rw [EC3 n x b (by omega) hb]; exact if_pos (by omega)))]
  rw [SP3]
  rw [EC3 n t b ht hb, EC3 n t t ht ht]
  rw [if_pos (le_refl t)]
  split_ifs with h
  · simp only [P3, Q3, P4]; push_cast; ring
  · simp only [P3, Q3, Q4]; push_cast; ring

lemma EC5 (n t b : ℕ) (ht : t ≤ n) (hb : b ≤ n) :
    (E n 5 t b : ℚ) = if t ≤ b then P5 n t b else Q5 n b := by
  rw [E_succ]; push_cast
  rw [ite_sum _ t (by simp; omega)]
  rw [split_sum n b hb (fun x => (E n 4 x b : ℚ)) (Q4 n b)
    (fun x hx hxn => by rw [EC4 n x b hxn hb]; rw [if_neg (by omega)])]
  rw [sum_congr rfl (fun x hx => (show (E n 4 x b : ℚ) = P4 n x b from by
    simp only [mem_range] at hx
    rw [EC4 n x b (by omega) hb]; exact if_pos (by omega)))]
  rw [SP4]
  rw [EC4 n t b ht hb, EC4 n t t ht ht]
  rw [if_pos (le_refl t)]
  split_ifs with h
  · simp only [P4, Q4, P5]; push_cast; ring
  · simp only [P4, Q4, Q5]; push_cast; ring

lemma EC6 (n t b : ℕ) (ht : t ≤ n) (hb : b ≤ n) :
    (E n 6 t b : ℚ) = if t ≤ b then P6 n t b else Q6 n b := by
  rw [E_succ]; push_cast
  rw [ite_sum _ t (by simp; omega)]
  rw [split_sum n b hb (fun x => (E n 5 x b : ℚ)) (Q5 n b)
    (fun x hx hxn => by rw [EC5 n x b hxn hb]; rw [if_neg (by omega)])]
  rw [sum_congr rfl (fun x hx => (show (E n 5 x b : ℚ) = P5 n x b from by
    simp only [mem_range] at hx
    rw [EC5 n x b (by omega) hb]; exact if_pos (by omega)))]
  rw [SP5]
  rw [EC5 n t b ht hb, EC5 n t t ht ht]
  rw [if_pos (le_refl t)]
  split_ifs with h
  · simp only [P5, Q5, P6]; push_cast; ring
  · simp only [P5, Q5, Q6]; push_cast; ring

lemma chain_iff (n : ℕ) (l : List ℕ) (hl : ∀ y ∈ l, y ≤ n) :
    (repVals l).IsChain (· ≥ ·) ↔ good n l = true := by
  simp only [good, decide_eq_true_eq, List.isChain_cons]
  constructor
  · intro h; refine ⟨fun y hy => ?_, h⟩
    exact hl y (mem_rep (List.mem_of_mem_head? hy))
  · exact fun h => h.2

lemma a_eq (n : ℕ) : a n = ∑ t ∈ range (n + 1), E n 6 t n := by
  have e1 : a n = ((arr n 7).filter
      (fun v => (fun x w => good n (x :: List.ofFn w)) (v 0) (Fin.tail v))).card := by
    unfold a; congr 1; apply filter_congr; intro v hv
    rw [chain_iff n _ (by
      intro y hy; rw [List.mem_ofFn] at hy; obtain ⟨i, rfl⟩ := hy
      simp only [Fintype.mem_piFinset, mem_range] at hv; have := hv i; omega), ofFn_eq]
  rw [e1]; exact card_cons' n 6 (fun x w => good n (x :: List.ofFn w))

lemma closed (n : ℕ) : (a n : ℚ) = (1 : ℚ) * (n : ℚ) ^ 7 + (7 : ℚ) * (n : ℚ) ^ 6 + (16 : ℚ) * (n : ℚ) ^ 5 + (71 / 3 : ℚ) * (n : ℚ) ^ 4 + (139 / 6 : ℚ) * (n : ℚ) ^ 3 + (43 / 3 : ℚ) * (n : ℚ) ^ 2 + (35 / 6 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ) := by
  rw [a_eq]; push_cast
  rw [sum_congr rfl (fun t ht => (show (E n 6 t n : ℚ) = P6 n t n from by
    simp only [mem_range] at ht
    rw [EC6 n t n (by omega) le_rfl]; exact if_pos (by omega)))]
  rw [SP6]; push_cast; ring

end OMA.P269439

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a269439.main := by
  ext m
  have hX : ((1 - X) ^ 8 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (-8 : ℚ) * X ^ 1 + C (28 : ℚ) * X ^ 2 + C (-56 : ℚ) * X ^ 3 + C (70 : ℚ) * X ^ 4 + C (-56 : ℚ) * X ^ 5 + C (28 : ℚ) * X ^ 6 + C (-8 : ℚ) * X ^ 7 + C (1 : ℚ) * X ^ 8 := by
    simp only [map_neg, map_one, map_ofNat, map_natCast]; ring
  rw [hX]
  have hN : (92 + 986 * X + 2668 * X ^ 2 + 1355 * X ^ 3 + 8 * X ^ 4 - 76 * X ^ 5 + 8 * X ^ 6 - X ^ 7 : PowerSeries ℚ) = X ^ 0 * C (92 : ℚ) + X ^ 1 * C (986 : ℚ) + X ^ 2 * C (2668 : ℚ) + X ^ 3 * C (1355 : ℚ) + X ^ 4 * C (8 : ℚ) + X ^ 5 * C (-76 : ℚ) + X ^ 6 * C (8 : ℚ) + X ^ 7 * C (-1 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hN]
  simp only [mul_add, map_add, coeff_mk, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mul_C, coeff_X,
    Nat.zero_le, if_true, Nat.sub_zero]
  have t1 : (OMA.S_oeis_a269439.a 1 : ℚ) = 92 := by rw [OMA.P269439.closed]; norm_num
  have t2 : (OMA.S_oeis_a269439.a 2 : ℚ) = 1722 := by rw [OMA.P269439.closed]; norm_num
  have t3 : (OMA.S_oeis_a269439.a 3 : ℚ) = 13868 := by rw [OMA.P269439.closed]; norm_num
  have t4 : (OMA.S_oeis_a269439.a 4 : ℚ) = 69235 := by rw [OMA.P269439.closed]; norm_num
  have t5 : (OMA.S_oeis_a269439.a 5 : ℚ) = 255576 := by rw [OMA.P269439.closed]; norm_num
  have t6 : (OMA.S_oeis_a269439.a 6 : ℚ) = 767172 := by rw [OMA.P269439.closed]; norm_num
  have t7 : (OMA.S_oeis_a269439.a 7 : ℚ) = 1981512 := by rw [OMA.P269439.closed]; norm_num
  have t8 : (OMA.S_oeis_a269439.a 8 : ℚ) = 4566213 := by rw [OMA.P269439.closed]; norm_num
  have t9 : (OMA.S_oeis_a269439.a 9 : ℚ) = 9621220 := by rw [OMA.P269439.closed]; norm_num
  rcases Nat.lt_or_ge m 9 with hm | hm
  · interval_cases m <;> norm_num [t1, t2, t3, t4, t5, t6, t7, t8, t9, ]
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 9 := ⟨m - 9, by omega⟩
    simp only [if_pos (show 1 ≤ p + 9 by omega), if_pos (show 2 ≤ p + 9 by omega), if_pos (show 3 ≤ p + 9 by omega), if_pos (show 4 ≤ p + 9 by omega), if_pos (show 5 ≤ p + 9 by omega), if_pos (show 6 ≤ p + 9 by omega), if_pos (show 7 ≤ p + 9 by omega), if_pos (show 8 ≤ p + 9 by omega)]
    try simp only [if_neg (show ¬ (p + 9 = 0) by omega), if_neg (show ¬ (p + 9 = 1) by omega), if_neg (show ¬ (p + 9 = 2) by omega), if_neg (show ¬ (p + 9 = 3) by omega), if_neg (show ¬ (p + 9 = 4) by omega), if_neg (show ¬ (p + 9 = 5) by omega), if_neg (show ¬ (p + 9 = 6) by omega), if_neg (show ¬ (p + 9 = 7) by omega)]
    try simp only [if_neg (show ¬ (p + 9 - 1 = 0) by omega), if_neg (show ¬ (p + 9 - 2 = 0) by omega), if_neg (show ¬ (p + 9 - 3 = 0) by omega), if_neg (show ¬ (p + 9 - 4 = 0) by omega), if_neg (show ¬ (p + 9 - 5 = 0) by omega), if_neg (show ¬ (p + 9 - 6 = 0) by omega), if_neg (show ¬ (p + 9 - 7 = 0) by omega)]
    rw [show p + 9 - 1 = p + 8 by omega, show p + 9 - 2 = p + 7 by omega, show p + 9 - 3 = p + 6 by omega, show p + 9 - 4 = p + 5 by omega, show p + 9 - 5 = p + 4 by omega, show p + 9 - 6 = p + 3 by omega, show p + 9 - 7 = p + 2 by omega, show p + 9 - 8 = p + 1 by omega]
    rw [OMA.P269439.closed (p + 9 + 1), OMA.P269439.closed (p + 8 + 1), OMA.P269439.closed (p + 7 + 1), OMA.P269439.closed (p + 6 + 1), OMA.P269439.closed (p + 5 + 1), OMA.P269439.closed (p + 4 + 1), OMA.P269439.closed (p + 3 + 1), OMA.P269439.closed (p + 2 + 1), OMA.P269439.closed (p + 1 + 1)]
    push_cast
    ring
