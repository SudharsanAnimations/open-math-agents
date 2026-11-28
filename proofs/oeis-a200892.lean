import OMAStatements.S_oeis_a200892
import Mathlib

/-! Proof for OEIS A200892: arrays are built from the front. Let `A_m(t)` count valid arrays of length `m + 1` starting with `t`, and `B_m(t)` those whose second entry is `≥ t`. Prepending `t` to an array starting with `y` is valid iff `y ≤ t`, or the array's second entry is `≥ y`; this gives `A_(m+1)(t) = Σ_(y ≤ t) A_m(y) + Σ_(t < y ≤ n) B_m(y)` and `B_(m+1)(t) = A_m(t) + Σ_(t < y ≤ n) B_m(y)`, `A_0 = B_0 = 1`. Both are explicit polynomials in `(t, n)` (Faulhaber sums), so `a(n) = Σ_(t ≤ n) A_8(t)` is an explicit polynomial and the g.f. follows coefficientwise.
Credit: Sudharsan Rajendiran -/

namespace OMA.P200892
open OMA.S_oeis_a200892 Finset

/-- the second entry, if any, is at least the first. -/
def geS : List ℕ → Bool
  | a :: b :: _ => decide (a ≤ b)
  | _ => true

def okg (l : List ℕ) : Bool := ok l && geS l

lemma ok_cons (x y : ℕ) (t : List ℕ) :
    ok (x :: y :: t) = (ok (y :: t) && (decide (y ≤ x) || geS (y :: t))) := by
  cases t with
  | nil => simp [ok, geS]
  | cons c t =>
    simp only [ok, geS]
    by_cases h1 : x < y <;> by_cases h2 : c < y <;>
      simp [h1, h2, Nat.not_lt.mp, Bool.and_comm] <;> omega

abbrev arr (n L : ℕ) : Finset (Fin L → ℕ) := Fintype.piFinset fun _ : Fin L => range (n + 1)

lemma ofFn_eq {L : ℕ} (v : Fin (L + 1) → ℕ) : List.ofFn v = v 0 :: List.ofFn (Fin.tail v) := by
  rw [List.ofFn_succ]; rfl

/-- arrays of length `m + 1` starting with `t` satisfying `P`. -/
def S (n m t : ℕ) (P : List ℕ → Bool) : ℕ :=
  ((arr n (m + 1)).filter (fun w => w 0 = t ∧ P (List.ofFn w) = true)).card

lemma S_succ (n m t : ℕ) (P : List ℕ → Bool) (ht : t ≤ n) :
    S n (m + 1) t P = ((arr n (m + 1)).filter (fun w => P (t :: List.ofFn w) = true)).card := by
  unfold S
  apply card_nbij' (fun v => Fin.tail v) (fun w => Fin.cons t w)
  · intro v hv
    simp only [coe_filter, Fintype.mem_piFinset, mem_range, Set.mem_ofPred_eq] at hv ⊢
    refine ⟨fun i => hv.1 _, ?_⟩
    have := hv.2.2; rw [ofFn_eq, hv.2.1] at this; exact this
  · intro w hw
    simp only [coe_filter, Fintype.mem_piFinset, mem_range, Set.mem_ofPred_eq] at hw ⊢
    refine ⟨fun i => ?_, by simp, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp; omega
      · simpa using hw.1 j
    · rw [ofFn_eq]; simpa using hw.2
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq] at hv
    rw [← hv.2.1]; exact Fin.cons_self_tail v
  · intro w _; exact Fin.tail_cons _ _

lemma fiber (n m : ℕ) (R : List ℕ → Bool) :
    ((arr n (m + 1)).filter (fun w => R (List.ofFn w) = true)).card = ∑ y ∈ range (n + 1), S n m y R := by
  rw [card_eq_sum_card_fiberwise (f := fun w => w 0) (t := range (n + 1))]
  · apply sum_congr rfl; intro y _
    unfold S; rw [filter_filter]; congr 1; apply filter_congr; intro w _; exact and_comm
  · intro w hw
    simp only [coe_filter, mem_filter, Fintype.mem_piFinset, mem_range] at hw
    simpa using hw.1 0

lemma S_congr (n m y : ℕ) (P Q : List ℕ → Bool) (h : ∀ l, P (y :: l) = Q (y :: l)) :
    S n m y P = S n m y Q := by
  unfold S; congr 1; apply filter_congr; intro w _
  rw [ofFn_eq]
  constructor
  · rintro ⟨h0, hp⟩; exact ⟨h0, by rw [h0] at hp ⊢; rw [← h]; exact hp⟩
  · rintro ⟨h0, hp⟩; exact ⟨h0, by rw [h0] at hp ⊢; rw [h]; exact hp⟩

lemma S_false (n m y : ℕ) (P : List ℕ → Bool) (h : ∀ l, P (y :: l) = false) : S n m y P = 0 := by
  unfold S; rw [card_eq_zero, filter_eq_empty_iff]
  rintro w - ⟨h0, hp⟩
  rw [ofFn_eq, h0, h] at hp; exact absurd hp (by simp)

lemma S_zero (n t : ℕ) (P : List ℕ → Bool) (ht : t ≤ n) (hP : P [t] = true) : S n 0 t P = 1 := by
  unfold S; rw [card_eq_one]
  refine ⟨fun _ => t, ?_⟩
  ext w; simp only [mem_filter, Fintype.mem_piFinset, mem_range, mem_singleton]
  constructor
  · rintro ⟨-, h0, -⟩; funext i; fin_cases i; exact h0
  · rintro rfl; exact ⟨fun _ => Nat.lt_succ_of_le ht, rfl, by simpa [List.ofFn_succ] using hP⟩

lemma recA (n m t : ℕ) (ht : t ≤ n) :
    S n (m + 1) t ok = ∑ y ∈ range (n + 1), (if y ≤ t then S n m y ok else S n m y okg) := by
  rw [S_succ n m t ok ht, fiber n m (fun l => ok (t :: l))]
  apply sum_congr rfl; intro y _
  split_ifs with h
  · apply S_congr; intro l; rw [ok_cons]; simp [h]
  · apply S_congr; intro l; rw [ok_cons]; simp [h, okg]

lemma recB (n m t : ℕ) (ht : t ≤ n) :
    S n (m + 1) t okg = ∑ y ∈ range (n + 1), (if y = t then S n m y ok else if t < y then S n m y okg else 0) := by
  rw [S_succ n m t okg ht, fiber n m (fun l => okg (t :: l))]
  apply sum_congr rfl; intro y _
  split_ifs with h1 h2
  · subst h1; apply S_congr; intro l; simp [okg, ok_cons, geS]
  · apply S_congr; intro l; simp [okg, ok_cons, geS, Nat.not_le.mpr h2, h2.le]
  · apply S_false; intro l
    have : ¬ t ≤ y := by omega
    simp [okg, ok_cons, geS, this]

lemma a_eq (n : ℕ) : a n = ∑ y ∈ range (n + 1), S n 8 y ok := by
  rw [← fiber]; rfl

lemma split_range (t n : ℕ) (ht : t ≤ n) (g : ℕ → ℚ) :
    ∑ y ∈ range (n + 1), g y = ∑ y ∈ range (t + 1), g y + ∑ y ∈ Ico (t + 1) (n + 1), g y := by
  rw [range_eq_Ico, range_eq_Ico, sum_Ico_consecutive _ (by omega) (by omega)]

lemma split1 (t n : ℕ) (ht : t ≤ n) (f g : ℕ → ℚ) :
    ∑ y ∈ range (n + 1), (if y ≤ t then f y else g y) =
      ∑ y ∈ range (t + 1), f y + (∑ y ∈ range (n + 1), g y - ∑ y ∈ range (t + 1), g y) := by
  rw [split_range t n ht, split_range t n ht g]
  rw [sum_congr rfl (fun y hy => if_pos (by simp at hy; omega) : ∀ y ∈ range (t + 1), (if y ≤ t then f y else g y) = f y),
    sum_congr rfl (fun y hy => if_neg (by simp at hy; omega) : ∀ y ∈ Ico (t + 1) (n + 1), (if y ≤ t then f y else g y) = g y)]
  ring

lemma split2 (t n : ℕ) (ht : t ≤ n) (f g : ℕ → ℚ) :
    ∑ y ∈ range (n + 1), (if y = t then f y else if t < y then g y else 0) =
      f t + (∑ y ∈ range (n + 1), g y - ∑ y ∈ range (t + 1), g y) := by
  rw [split_range t n ht, split_range t n ht g, sum_range_succ]
  rw [sum_congr rfl (fun y hy => by rw [if_neg (by simp at hy; omega), if_neg (by simp at hy; omega)] :
      ∀ y ∈ range t, (if y = t then f y else if t < y then g y else 0) = 0),
    if_pos rfl,
    sum_congr rfl (fun y hy => by rw [if_neg (by simp at hy; omega), if_pos (by simp at hy; omega)] :
      ∀ y ∈ Ico (t + 1) (n + 1), (if y = t then f y else if t < y then g y else 0) = g y)]
  simp

def pa0 (n t : ℕ) : ℚ := (1 : ℚ)
def pb0 (n t : ℕ) : ℚ := (1 : ℚ)

def pa1 (n t : ℕ) : ℚ := (1 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)
def pb1 (n t : ℕ) : ℚ := (-1 : ℚ) * (t : ℚ) ^ 1 + (1 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)

def pa2 (n t : ℕ) : ℚ := (1/2 : ℚ) * (t : ℚ) ^ 2 + (1/2 : ℚ) * (t : ℚ) ^ 1 + (1/2 : ℚ) * (n : ℚ) ^ 2 + (3/2 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)
def pb2 (n t : ℕ) : ℚ := (1/2 : ℚ) * (t : ℚ) ^ 2 + (-1 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 1 + (-1/2 : ℚ) * (t : ℚ) ^ 1 + (1/2 : ℚ) * (n : ℚ) ^ 2 + (3/2 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)

def pa3 (n t : ℕ) : ℚ := (1/2 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 1 + (1/2 : ℚ) * (t : ℚ) ^ 2 + (1/2 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 1 + (1/2 : ℚ) * (t : ℚ) ^ 1 + (1/6 : ℚ) * (n : ℚ) ^ 3 + (3/2 : ℚ) * (n : ℚ) ^ 2 + (7/3 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)
def pb3 (n t : ℕ) : ℚ := (-1/6 : ℚ) * (t : ℚ) ^ 3 + (1/2 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 1 + (1/2 : ℚ) * (t : ℚ) ^ 2 + (-1/2 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 2 + (-1 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 1 + (-1/3 : ℚ) * (t : ℚ) ^ 1 + (1/6 : ℚ) * (n : ℚ) ^ 3 + (3/2 : ℚ) * (n : ℚ) ^ 2 + (7/3 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)

def pa4 (n t : ℕ) : ℚ := (1/24 : ℚ) * (t : ℚ) ^ 4 + (1/12 : ℚ) * (t : ℚ) ^ 3 + (1/4 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 2 + (3/4 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 1 + (11/24 : ℚ) * (t : ℚ) ^ 2 + (1/4 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 2 + (3/4 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 1 + (5/12 : ℚ) * (t : ℚ) ^ 1 + (1/24 : ℚ) * (n : ℚ) ^ 4 + (5/4 : ℚ) * (n : ℚ) ^ 3 + (83/24 : ℚ) * (n : ℚ) ^ 2 + (13/4 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)
def pb4 (n t : ℕ) : ℚ := (1/24 : ℚ) * (t : ℚ) ^ 4 + (-1/6 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 1 + (-1/12 : ℚ) * (t : ℚ) ^ 3 + (1/4 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 2 + (3/4 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 1 + (11/24 : ℚ) * (t : ℚ) ^ 2 + (-1/6 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 3 + (-5/4 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 2 + (-17/12 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 1 + (-5/12 : ℚ) * (t : ℚ) ^ 1 + (1/24 : ℚ) * (n : ℚ) ^ 4 + (5/4 : ℚ) * (n : ℚ) ^ 3 + (83/24 : ℚ) * (n : ℚ) ^ 2 + (13/4 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)

def pa5 (n t : ℕ) : ℚ := (1/24 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 1 + (1/24 : ℚ) * (t : ℚ) ^ 4 + (1/12 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 1 + (1/12 : ℚ) * (t : ℚ) ^ 3 + (1/12 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 3 + (3/4 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 2 + (9/8 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 1 + (11/24 : ℚ) * (t : ℚ) ^ 2 + (1/12 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 3 + (3/4 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 2 + (13/12 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 1 + (5/12 : ℚ) * (t : ℚ) ^ 1 + (1/120 : ℚ) * (n : ℚ) ^ 5 + (7/8 : ℚ) * (n : ℚ) ^ 4 + (31/8 : ℚ) * (n : ℚ) ^ 3 + (49/8 : ℚ) * (n : ℚ) ^ 2 + (247/60 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)
def pb5 (n t : ℕ) : ℚ := (-1/120 : ℚ) * (t : ℚ) ^ 5 + (1/24 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 1 + (1/24 : ℚ) * (t : ℚ) ^ 4 + (-1/12 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 2 + (-1/6 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 1 + (-1/24 : ℚ) * (t : ℚ) ^ 3 + (1/12 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 3 + (3/4 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 2 + (9/8 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 1 + (11/24 : ℚ) * (t : ℚ) ^ 2 + (-1/24 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 4 + (-7/6 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 3 + (-21/8 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 2 + (-23/12 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 1 + (-9/20 : ℚ) * (t : ℚ) ^ 1 + (1/120 : ℚ) * (n : ℚ) ^ 5 + (7/8 : ℚ) * (n : ℚ) ^ 4 + (31/8 : ℚ) * (n : ℚ) ^ 3 + (49/8 : ℚ) * (n : ℚ) ^ 2 + (247/60 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)

def pa6 (n t : ℕ) : ℚ := (1/720 : ℚ) * (t : ℚ) ^ 6 + (1/240 : ℚ) * (t : ℚ) ^ 5 + (1/48 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 2 + (1/16 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 1 + (5/144 : ℚ) * (t : ℚ) ^ 4 + (1/24 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 2 + (1/8 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 1 + (1/16 : ℚ) * (t : ℚ) ^ 3 + (1/48 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 4 + (5/8 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 3 + (41/24 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 2 + (25/16 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 1 + (167/360 : ℚ) * (t : ℚ) ^ 2 + (1/48 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 4 + (5/8 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 3 + (27/16 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 2 + (3/2 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 1 + (13/30 : ℚ) * (t : ℚ) ^ 1 + (1/720 : ℚ) * (n : ℚ) ^ 6 + (41/80 : ℚ) * (n : ℚ) ^ 5 + (509/144 : ℚ) * (n : ℚ) ^ 4 + (409/48 : ℚ) * (n : ℚ) ^ 3 + (3407/360 : ℚ) * (n : ℚ) ^ 2 + (149/30 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)
def pb6 (n t : ℕ) : ℚ := (1/720 : ℚ) * (t : ℚ) ^ 6 + (-1/120 : ℚ) * (t : ℚ) ^ 5 * (n : ℚ) ^ 1 + (-1/240 : ℚ) * (t : ℚ) ^ 5 + (1/48 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 2 + (1/16 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 1 + (5/144 : ℚ) * (t : ℚ) ^ 4 + (-1/36 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 3 + (-5/24 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 2 + (-2/9 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 1 + (-1/16 : ℚ) * (t : ℚ) ^ 3 + (1/48 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 4 + (5/8 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 3 + (41/24 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 2 + (25/16 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 1 + (167/360 : ℚ) * (t : ℚ) ^ 2 + (-1/120 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 5 + (-41/48 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 4 + (-29/9 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 3 + (-67/16 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 2 + (-407/180 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 1 + (-13/30 : ℚ) * (t : ℚ) ^ 1 + (1/720 : ℚ) * (n : ℚ) ^ 6 + (41/80 : ℚ) * (n : ℚ) ^ 5 + (509/144 : ℚ) * (n : ℚ) ^ 4 + (409/48 : ℚ) * (n : ℚ) ^ 3 + (3407/360 : ℚ) * (n : ℚ) ^ 2 + (149/30 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)

def pa7 (n t : ℕ) : ℚ := (1/720 : ℚ) * (t : ℚ) ^ 6 * (n : ℚ) ^ 1 + (1/720 : ℚ) * (t : ℚ) ^ 6 + (1/240 : ℚ) * (t : ℚ) ^ 5 * (n : ℚ) ^ 1 + (1/240 : ℚ) * (t : ℚ) ^ 5 + (1/144 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 3 + (1/16 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 2 + (13/144 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 1 + (5/144 : ℚ) * (t : ℚ) ^ 4 + (1/72 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 3 + (1/8 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 2 + (25/144 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 1 + (1/16 : ℚ) * (t : ℚ) ^ 3 + (1/240 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 5 + (7/16 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 4 + (139/72 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 3 + (3 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 2 + (59/30 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 1 + (167/360 : ℚ) * (t : ℚ) ^ 2 + (1/240 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 5 + (7/16 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 4 + (277/144 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 3 + (47/16 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 2 + (677/360 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 1 + (13/30 : ℚ) * (t : ℚ) ^ 1 + (1/5040 : ℚ) * (n : ℚ) ^ 7 + (61/240 : ℚ) * (n : ℚ) ^ 6 + (1993/720 : ℚ) * (n : ℚ) ^ 5 + (155/16 : ℚ) * (n : ℚ) ^ 4 + (2863/180 : ℚ) * (n : ℚ) ^ 3 + (1627/120 : ℚ) * (n : ℚ) ^ 2 + (2447/420 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)
def pb7 (n t : ℕ) : ℚ := (-1/5040 : ℚ) * (t : ℚ) ^ 7 + (1/720 : ℚ) * (t : ℚ) ^ 6 * (n : ℚ) ^ 1 + (1/720 : ℚ) * (t : ℚ) ^ 6 + (-1/240 : ℚ) * (t : ℚ) ^ 5 * (n : ℚ) ^ 2 + (-1/120 : ℚ) * (t : ℚ) ^ 5 * (n : ℚ) ^ 1 + (-1/720 : ℚ) * (t : ℚ) ^ 5 + (1/144 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 3 + (1/16 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 2 + (13/144 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 1 + (5/144 : ℚ) * (t : ℚ) ^ 4 + (-1/144 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 4 + (-7/36 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 3 + (-31/72 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 2 + (-11/36 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 1 + (-13/180 : ℚ) * (t : ℚ) ^ 3 + (1/240 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 5 + (7/16 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 4 + (139/72 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 3 + (3 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 2 + (59/30 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 1 + (167/360 : ℚ) * (t : ℚ) ^ 2 + (-1/720 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 6 + (-61/120 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 5 + (-445/144 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 4 + (-115/18 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 3 + (-179/30 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 2 + (-467/180 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 1 + (-179/420 : ℚ) * (t : ℚ) ^ 1 + (1/5040 : ℚ) * (n : ℚ) ^ 7 + (61/240 : ℚ) * (n : ℚ) ^ 6 + (1993/720 : ℚ) * (n : ℚ) ^ 5 + (155/16 : ℚ) * (n : ℚ) ^ 4 + (2863/180 : ℚ) * (n : ℚ) ^ 3 + (1627/120 : ℚ) * (n : ℚ) ^ 2 + (2447/420 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)

def pa8 (n t : ℕ) : ℚ := (1/40320 : ℚ) * (t : ℚ) ^ 8 + (1/10080 : ℚ) * (t : ℚ) ^ 7 + (1/1440 : ℚ) * (t : ℚ) ^ 6 * (n : ℚ) ^ 2 + (1/480 : ℚ) * (t : ℚ) ^ 6 * (n : ℚ) ^ 1 + (1/960 : ℚ) * (t : ℚ) ^ 6 + (1/480 : ℚ) * (t : ℚ) ^ 5 * (n : ℚ) ^ 2 + (1/160 : ℚ) * (t : ℚ) ^ 5 * (n : ℚ) ^ 1 + (1/360 : ℚ) * (t : ℚ) ^ 5 + (1/576 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 4 + (5/96 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 3 + (9/64 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 2 + (1/8 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 1 + (23/640 : ℚ) * (t : ℚ) ^ 4 + (1/288 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 4 + (5/48 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 3 + (5/18 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 2 + (23/96 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 1 + (97/1440 : ℚ) * (t : ℚ) ^ 3 + (1/1440 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 6 + (41/160 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 5 + (113/64 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 4 + (101/24 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 3 + (1469/320 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 2 + (377/160 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 1 + (4667/10080 : ℚ) * (t : ℚ) ^ 2 + (1/1440 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 6 + (41/160 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 5 + (127/72 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 4 + (133/32 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 3 + (2137/480 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 2 + (179/80 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 1 + (361/840 : ℚ) * (t : ℚ) ^ 1 + (1/40320 : ℚ) * (n : ℚ) ^ 8 + (73/672 : ℚ) * (n : ℚ) ^ 7 + (1849/960 : ℚ) * (n : ℚ) ^ 6 + (569/60 : ℚ) * (n : ℚ) ^ 5 + (13863/640 : ℚ) * (n : ℚ) ^ 4 + (855/32 : ℚ) * (n : ℚ) ^ 3 + (185603/10080 : ℚ) * (n : ℚ) ^ 2 + (1873/280 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)
def pb8 (n t : ℕ) : ℚ := (1/40320 : ℚ) * (t : ℚ) ^ 8 + (-1/5040 : ℚ) * (t : ℚ) ^ 7 * (n : ℚ) ^ 1 + (-1/10080 : ℚ) * (t : ℚ) ^ 7 + (1/1440 : ℚ) * (t : ℚ) ^ 6 * (n : ℚ) ^ 2 + (1/480 : ℚ) * (t : ℚ) ^ 6 * (n : ℚ) ^ 1 + (1/960 : ℚ) * (t : ℚ) ^ 6 + (-1/720 : ℚ) * (t : ℚ) ^ 5 * (n : ℚ) ^ 3 + (-1/96 : ℚ) * (t : ℚ) ^ 5 * (n : ℚ) ^ 2 + (-1/96 : ℚ) * (t : ℚ) ^ 5 * (n : ℚ) ^ 1 + (-1/360 : ℚ) * (t : ℚ) ^ 5 + (1/576 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 4 + (5/96 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 3 + (9/64 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 2 + (1/8 : ℚ) * (t : ℚ) ^ 4 * (n : ℚ) ^ 1 + (23/640 : ℚ) * (t : ℚ) ^ 4 + (-1/720 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 5 + (-41/288 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 4 + (-77/144 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 3 + (-49/72 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 2 + (-517/1440 : ℚ) * (t : ℚ) ^ 3 * (n : ℚ) ^ 1 + (-97/1440 : ℚ) * (t : ℚ) ^ 3 + (1/1440 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 6 + (41/160 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 5 + (113/64 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 4 + (101/24 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 3 + (1469/320 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 2 + (377/160 : ℚ) * (t : ℚ) ^ 2 * (n : ℚ) ^ 1 + (4667/10080 : ℚ) * (t : ℚ) ^ 2 + (-1/5040 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 7 + (-73/288 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 6 + (-241/96 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 5 + (-70/9 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 4 + (-15997/1440 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 3 + (-781/96 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 2 + (-333/112 : ℚ) * (t : ℚ) ^ 1 * (n : ℚ) ^ 1 + (-361/840 : ℚ) * (t : ℚ) ^ 1 + (1/40320 : ℚ) * (n : ℚ) ^ 8 + (73/672 : ℚ) * (n : ℚ) ^ 7 + (1849/960 : ℚ) * (n : ℚ) ^ 6 + (569/60 : ℚ) * (n : ℚ) ^ 5 + (13863/640 : ℚ) * (n : ℚ) ^ 4 + (855/32 : ℚ) * (n : ℚ) ^ 3 + (185603/10080 : ℚ) * (n : ℚ) ^ 2 + (1873/280 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ)

lemma sum_pa0 (n s : ℕ) : ∑ y ∈ range (s + 1), pa0 n y = (1 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pa0]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pa0]; push_cast; ring

lemma sum_pb0 (n s : ℕ) : ∑ y ∈ range (s + 1), pb0 n y = (1 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pb0]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pb0]; push_cast; ring

lemma sum_pa1 (n s : ℕ) : ∑ y ∈ range (s + 1), pa1 n y = (1 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (1 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pa1]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pa1]; push_cast; ring

lemma sum_pb1 (n s : ℕ) : ∑ y ∈ range (s + 1), pb1 n y = (1 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (1 : ℚ) * (n : ℚ) ^ 1 + (-1/2 : ℚ) * (s : ℚ) ^ 2 + (1/2 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pb1]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pb1]; push_cast; ring

lemma sum_pa2 (n s : ℕ) : ∑ y ∈ range (s + 1), pa2 n y = (1/2 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 1 + (1/2 : ℚ) * (n : ℚ) ^ 2 + (3/2 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (3/2 : ℚ) * (n : ℚ) ^ 1 + (1/6 : ℚ) * (s : ℚ) ^ 3 + (1/2 : ℚ) * (s : ℚ) ^ 2 + (4/3 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pa2]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pa2]; push_cast; ring

lemma sum_pb2 (n s : ℕ) : ∑ y ∈ range (s + 1), pb2 n y = (1/2 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 1 + (1/2 : ℚ) * (n : ℚ) ^ 2 + (-1/2 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 2 + (1 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (3/2 : ℚ) * (n : ℚ) ^ 1 + (1/6 : ℚ) * (s : ℚ) ^ 3 + (5/6 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pb2]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pb2]; push_cast; ring

lemma sum_pa3 (n s : ℕ) : ∑ y ∈ range (s + 1), pa3 n y = (1/6 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 1 + (1/6 : ℚ) * (n : ℚ) ^ 3 + (3/2 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 1 + (3/2 : ℚ) * (n : ℚ) ^ 2 + (1/6 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 3 + (1/2 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 2 + (8/3 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (7/3 : ℚ) * (n : ℚ) ^ 1 + (1/6 : ℚ) * (s : ℚ) ^ 3 + (1/2 : ℚ) * (s : ℚ) ^ 2 + (4/3 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pa3]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pa3]; push_cast; ring

lemma sum_pb3 (n s : ℕ) : ∑ y ∈ range (s + 1), pb3 n y = (1/6 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 1 + (1/6 : ℚ) * (n : ℚ) ^ 3 + (-1/4 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 2 + (5/4 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 1 + (3/2 : ℚ) * (n : ℚ) ^ 2 + (1/6 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 3 + (-1/4 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 2 + (23/12 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (7/3 : ℚ) * (n : ℚ) ^ 1 + (-1/24 : ℚ) * (s : ℚ) ^ 4 + (1/12 : ℚ) * (s : ℚ) ^ 3 + (1/24 : ℚ) * (s : ℚ) ^ 2 + (11/12 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pb3]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pb3]; push_cast; ring

lemma sum_pa4 (n s : ℕ) : ∑ y ∈ range (s + 1), pa4 n y = (1/24 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 1 + (1/24 : ℚ) * (n : ℚ) ^ 4 + (5/4 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 1 + (5/4 : ℚ) * (n : ℚ) ^ 3 + (1/12 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 3 + (1/4 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 2 + (29/8 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 1 + (83/24 : ℚ) * (n : ℚ) ^ 2 + (1/4 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 3 + (3/4 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 2 + (15/4 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (13/4 : ℚ) * (n : ℚ) ^ 1 + (1/120 : ℚ) * (s : ℚ) ^ 5 + (1/24 : ℚ) * (s : ℚ) ^ 4 + (5/24 : ℚ) * (s : ℚ) ^ 3 + (11/24 : ℚ) * (s : ℚ) ^ 2 + (77/60 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pa4]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pa4]; push_cast; ring

lemma sum_pb4 (n s : ℕ) : ∑ y ∈ range (s + 1), pb4 n y = (1/24 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 1 + (1/24 : ℚ) * (n : ℚ) ^ 4 + (-1/12 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 2 + (7/6 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 1 + (5/4 : ℚ) * (n : ℚ) ^ 3 + (1/12 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 3 + (-1/2 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 2 + (23/8 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 1 + (83/24 : ℚ) * (n : ℚ) ^ 2 + (-1/24 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 4 + (1/6 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 3 + (-3/8 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 2 + (8/3 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (13/4 : ℚ) * (n : ℚ) ^ 1 + (1/120 : ℚ) * (s : ℚ) ^ 5 + (1/8 : ℚ) * (s : ℚ) ^ 3 + (13/15 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pb4]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pb4]; push_cast; ring

lemma sum_pa5 (n s : ℕ) : ∑ y ∈ range (s + 1), pa5 n y = (1/120 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 1 + (1/120 : ℚ) * (n : ℚ) ^ 5 + (7/8 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 1 + (7/8 : ℚ) * (n : ℚ) ^ 4 + (1/36 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 3 + (1/12 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 2 + (283/72 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 1 + (31/8 : ℚ) * (n : ℚ) ^ 3 + (1/4 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 3 + (3/4 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 2 + (53/8 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 1 + (49/8 : ℚ) * (n : ℚ) ^ 2 + (1/120 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 5 + (1/24 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 4 + (31/72 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 3 + (9/8 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 2 + (218/45 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (247/60 : ℚ) * (n : ℚ) ^ 1 + (1/120 : ℚ) * (s : ℚ) ^ 5 + (1/24 : ℚ) * (s : ℚ) ^ 4 + (5/24 : ℚ) * (s : ℚ) ^ 3 + (11/24 : ℚ) * (s : ℚ) ^ 2 + (77/60 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pa5]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pa5]; push_cast; ring

lemma sum_pb5 (n s : ℕ) : ∑ y ∈ range (s + 1), pb5 n y = (1/120 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 1 + (1/120 : ℚ) * (n : ℚ) ^ 5 + (-1/48 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 2 + (41/48 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 1 + (7/8 : ℚ) * (n : ℚ) ^ 4 + (1/36 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 3 + (-13/24 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 2 + (119/36 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 1 + (31/8 : ℚ) * (n : ℚ) ^ 3 + (-1/48 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 4 + (5/24 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 3 + (-23/24 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 2 + (79/16 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 1 + (49/8 : ℚ) * (n : ℚ) ^ 2 + (1/120 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 5 + (-1/48 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 4 + (11/36 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 3 + (-7/16 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 2 + (301/90 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (247/60 : ℚ) * (n : ℚ) ^ 1 + (-1/720 : ℚ) * (s : ℚ) ^ 6 + (1/240 : ℚ) * (s : ℚ) ^ 5 + (1/144 : ℚ) * (s : ℚ) ^ 4 + (7/48 : ℚ) * (s : ℚ) ^ 3 + (-1/180 : ℚ) * (s : ℚ) ^ 2 + (17/20 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pb5]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pb5]; push_cast; ring

lemma sum_pa6 (n s : ℕ) : ∑ y ∈ range (s + 1), pa6 n y = (1/720 : ℚ) * (n : ℚ) ^ 6 * (s : ℚ) ^ 1 + (1/720 : ℚ) * (n : ℚ) ^ 6 + (41/80 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 1 + (41/80 : ℚ) * (n : ℚ) ^ 5 + (1/144 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 3 + (1/48 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 2 + (511/144 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 1 + (509/144 : ℚ) * (n : ℚ) ^ 4 + (5/24 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 3 + (5/8 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 2 + (143/16 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 1 + (409/48 : ℚ) * (n : ℚ) ^ 3 + (1/240 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 5 + (1/48 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 4 + (43/72 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 3 + (41/24 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 2 + (1271/120 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 1 + (3407/360 : ℚ) * (n : ℚ) ^ 2 + (1/80 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 5 + (1/16 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 4 + (29/48 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 3 + (25/16 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 2 + (239/40 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (149/30 : ℚ) * (n : ℚ) ^ 1 + (1/5040 : ℚ) * (s : ℚ) ^ 7 + (1/720 : ℚ) * (s : ℚ) ^ 6 + (7/720 : ℚ) * (s : ℚ) ^ 5 + (5/144 : ℚ) * (s : ℚ) ^ 4 + (71/360 : ℚ) * (s : ℚ) ^ 3 + (167/360 : ℚ) * (s : ℚ) ^ 2 + (181/140 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pa6]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pa6]; push_cast; ring

lemma sum_pb6 (n s : ℕ) : ∑ y ∈ range (s + 1), pb6 n y = (1/720 : ℚ) * (n : ℚ) ^ 6 * (s : ℚ) ^ 1 + (1/720 : ℚ) * (n : ℚ) ^ 6 + (-1/240 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 2 + (61/120 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 1 + (41/80 : ℚ) * (n : ℚ) ^ 5 + (1/144 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 3 + (-5/12 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 2 + (28/9 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 1 + (509/144 : ℚ) * (n : ℚ) ^ 4 + (-1/144 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 4 + (7/36 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 3 + (-47/36 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 2 + (505/72 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 1 + (409/48 : ℚ) * (n : ℚ) ^ 3 + (1/240 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 5 + (-1/24 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 4 + (17/36 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 3 + (-31/24 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 2 + (1837/240 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 1 + (3407/360 : ℚ) * (n : ℚ) ^ 2 + (-1/720 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 6 + (1/120 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 5 + (-1/36 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 4 + (31/72 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 3 + (-97/240 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 2 + (737/180 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (149/30 : ℚ) * (n : ℚ) ^ 1 + (1/5040 : ℚ) * (s : ℚ) ^ 7 + (1/180 : ℚ) * (s : ℚ) ^ 5 + (97/720 : ℚ) * (s : ℚ) ^ 3 + (361/420 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pb6]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pb6]; push_cast; ring

lemma sum_pa7 (n s : ℕ) : ∑ y ∈ range (s + 1), pa7 n y = (1/5040 : ℚ) * (n : ℚ) ^ 7 * (s : ℚ) ^ 1 + (1/5040 : ℚ) * (n : ℚ) ^ 7 + (61/240 : ℚ) * (n : ℚ) ^ 6 * (s : ℚ) ^ 1 + (61/240 : ℚ) * (n : ℚ) ^ 6 + (1/720 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 3 + (1/240 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 2 + (133/48 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 1 + (1993/720 : ℚ) * (n : ℚ) ^ 5 + (7/48 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 3 + (7/16 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 2 + (479/48 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 1 + (155/16 : ℚ) * (n : ℚ) ^ 4 + (1/720 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 5 + (1/144 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 4 + (47/72 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 3 + (139/72 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 2 + (1547/90 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 1 + (2863/180 : ℚ) * (n : ℚ) ^ 3 + (1/80 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 5 + (1/16 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 4 + (13/12 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 3 + (3 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 2 + (621/40 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 1 + (1627/120 : ℚ) * (n : ℚ) ^ 2 + (1/5040 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 7 + (1/720 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 6 + (1/48 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 5 + (13/144 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 4 + (139/180 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 3 + (59/30 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 2 + (1787/252 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (2447/420 : ℚ) * (n : ℚ) ^ 1 + (1/5040 : ℚ) * (s : ℚ) ^ 7 + (1/720 : ℚ) * (s : ℚ) ^ 6 + (7/720 : ℚ) * (s : ℚ) ^ 5 + (5/144 : ℚ) * (s : ℚ) ^ 4 + (71/360 : ℚ) * (s : ℚ) ^ 3 + (167/360 : ℚ) * (s : ℚ) ^ 2 + (181/140 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pa7]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pa7]; push_cast; ring

lemma sum_pb7 (n s : ℕ) : ∑ y ∈ range (s + 1), pb7 n y = (1/5040 : ℚ) * (n : ℚ) ^ 7 * (s : ℚ) ^ 1 + (1/5040 : ℚ) * (n : ℚ) ^ 7 + (-1/1440 : ℚ) * (n : ℚ) ^ 6 * (s : ℚ) ^ 2 + (73/288 : ℚ) * (n : ℚ) ^ 6 * (s : ℚ) ^ 1 + (61/240 : ℚ) * (n : ℚ) ^ 6 + (1/720 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 3 + (-121/480 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 2 + (1207/480 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 1 + (1993/720 : ℚ) * (n : ℚ) ^ 5 + (-1/576 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 4 + (41/288 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 3 + (-85/64 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 2 + (1183/144 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 1 + (155/16 : ℚ) * (n : ℚ) ^ 4 + (1/720 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 5 + (-13/288 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 4 + (79/144 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 3 + (-41/18 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 2 + (18767/1440 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 1 + (2863/180 : ℚ) * (n : ℚ) ^ 3 + (-1/1440 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 6 + (1/96 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 5 + (-5/64 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 4 + (29/36 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 3 + (-509/320 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 2 + (1063/96 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 1 + (1627/120 : ℚ) * (n : ℚ) ^ 2 + (1/5040 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 7 + (-1/1440 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 6 + (7/480 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 5 + (-5/144 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 4 + (767/1440 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 3 + (-187/480 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 2 + (24463/5040 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (2447/420 : ℚ) * (n : ℚ) ^ 1 + (-1/40320 : ℚ) * (s : ℚ) ^ 8 + (1/10080 : ℚ) * (s : ℚ) ^ 7 + (1/2880 : ℚ) * (s : ℚ) ^ 6 + (1/144 : ℚ) * (s : ℚ) ^ 5 + (-7/5760 : ℚ) * (s : ℚ) ^ 4 + (187/1440 : ℚ) * (s : ℚ) ^ 3 + (1/1120 : ℚ) * (s : ℚ) ^ 2 + (145/168 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pb7]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pb7]; push_cast; ring

lemma sum_pa8 (n s : ℕ) : ∑ y ∈ range (s + 1), pa8 n y = (1/40320 : ℚ) * (n : ℚ) ^ 8 * (s : ℚ) ^ 1 + (1/40320 : ℚ) * (n : ℚ) ^ 8 + (73/672 : ℚ) * (n : ℚ) ^ 7 * (s : ℚ) ^ 1 + (73/672 : ℚ) * (n : ℚ) ^ 7 + (1/4320 : ℚ) * (n : ℚ) ^ 6 * (s : ℚ) ^ 3 + (1/1440 : ℚ) * (n : ℚ) ^ 6 * (s : ℚ) ^ 2 + (3329/1728 : ℚ) * (n : ℚ) ^ 6 * (s : ℚ) ^ 1 + (1849/960 : ℚ) * (n : ℚ) ^ 6 + (41/480 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 3 + (41/160 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 2 + (2317/240 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 1 + (569/60 : ℚ) * (n : ℚ) ^ 5 + (1/2880 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 5 + (1/576 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 4 + (1021/1728 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 3 + (113/64 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 2 + (78925/3456 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 1 + (13863/640 : ℚ) * (n : ℚ) ^ 4 + (1/96 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 5 + (5/96 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 4 + (53/36 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 3 + (101/24 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 2 + (8495/288 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 1 + (855/32 : ℚ) * (n : ℚ) ^ 3 + (1/10080 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 7 + (1/1440 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 6 + (17/576 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 5 + (9/64 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 4 + (2965/1728 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 3 + (1469/320 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 2 + (8089/378 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 1 + (185603/10080 : ℚ) * (n : ℚ) ^ 2 + (1/3360 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 7 + (1/480 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 6 + (7/240 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 5 + (1/8 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 4 + (1363/1440 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 3 + (377/160 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 2 + (41311/5040 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (1873/280 : ℚ) * (n : ℚ) ^ 1 + (1/362880 : ℚ) * (s : ℚ) ^ 9 + (1/40320 : ℚ) * (s : ℚ) ^ 8 + (13/60480 : ℚ) * (s : ℚ) ^ 7 + (1/960 : ℚ) * (s : ℚ) ^ 6 + (157/17280 : ℚ) * (s : ℚ) ^ 5 + (23/640 : ℚ) * (s : ℚ) ^ 4 + (1133/5670 : ℚ) * (s : ℚ) ^ 3 + (4667/10080 : ℚ) * (s : ℚ) ^ 2 + (3253/2520 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pa8]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pa8]; push_cast; ring

lemma sum_pb8 (n s : ℕ) : ∑ y ∈ range (s + 1), pb8 n y = (1/40320 : ℚ) * (n : ℚ) ^ 8 * (s : ℚ) ^ 1 + (1/40320 : ℚ) * (n : ℚ) ^ 8 + (-1/10080 : ℚ) * (n : ℚ) ^ 7 * (s : ℚ) ^ 2 + (547/5040 : ℚ) * (n : ℚ) ^ 7 * (s : ℚ) ^ 1 + (73/672 : ℚ) * (n : ℚ) ^ 7 + (1/4320 : ℚ) * (n : ℚ) ^ 6 * (s : ℚ) ^ 3 + (-91/720 : ℚ) * (n : ℚ) ^ 6 * (s : ℚ) ^ 2 + (15547/8640 : ℚ) * (n : ℚ) ^ 6 * (s : ℚ) ^ 1 + (1849/960 : ℚ) * (n : ℚ) ^ 6 + (-1/2880 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 4 + (61/720 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 3 + (-3247/2880 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 2 + (397/48 : ℚ) * (n : ℚ) ^ 5 * (s : ℚ) ^ 1 + (569/60 : ℚ) * (n : ℚ) ^ 5 + (1/2880 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 5 + (-5/144 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 4 + (895/1728 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 3 + (-73/24 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 2 + (62437/3456 : ℚ) * (n : ℚ) ^ 4 * (s : ℚ) ^ 1 + (13863/640 : ℚ) * (n : ℚ) ^ 4 + (-1/4320 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 6 + (7/720 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 5 + (-187/1728 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 4 + (83/72 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 3 + (-6193/1728 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 2 + (7871/360 : ℚ) * (n : ℚ) ^ 3 * (s : ℚ) ^ 1 + (855/32 : ℚ) * (n : ℚ) ^ 3 + (1/10080 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 7 + (-1/720 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 6 + (67/2880 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 5 + (-5/48 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 4 + (2137/1728 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 3 + (-233/120 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 2 + (456797/30240 : ℚ) * (n : ℚ) ^ 2 * (s : ℚ) ^ 1 + (185603/10080 : ℚ) * (n : ℚ) ^ 2 + (-1/40320 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 8 + (1/5040 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 7 + (-7/8640 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 6 + (1/48 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 5 + (-109/3456 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 4 + (233/360 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 3 + (-12017/30240 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 2 + (1409/252 : ℚ) * (n : ℚ) ^ 1 * (s : ℚ) ^ 1 + (1873/280 : ℚ) * (n : ℚ) ^ 1 + (1/362880 : ℚ) * (s : ℚ) ^ 9 + (1/8640 : ℚ) * (s : ℚ) ^ 7 + (109/17280 : ℚ) * (s : ℚ) ^ 5 + (12017/90720 : ℚ) * (s : ℚ) ^ 3 + (31/36 : ℚ) * (s : ℚ) ^ 1 + (1 : ℚ) := by
  induction s with
  | zero => simp [pb8]
  | succ s ih => rw [sum_range_succ, ih]; simp only [pb8]; push_cast; ring

lemma cl0 (n t : ℕ) (ht : t ≤ n) : (S n 0 t ok : ℚ) = pa0 n t ∧ (S n 0 t okg : ℚ) = pb0 n t := by
  rw [S_zero n t ok ht (by simp [ok]), S_zero n t okg ht (by simp [okg, ok, geS])]; simp [pa0, pb0]

lemma cl1 (n t : ℕ) (ht : t ≤ n) : (S n 1 t ok : ℚ) = pa1 n t ∧ (S n 1 t okg : ℚ) = pb1 n t := by
  have IH : ∀ y ≤ n, (S n 0 y ok : ℚ) = pa0 n y ∧ (S n 0 y okg : ℚ) = pb0 n y := fun y hy => cl0 n y hy
  constructor
  · rw [recA n 0 t ht]; push_cast
    rw [split1 t n ht]
    rw [sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).1),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pa0, sum_pb0, sum_pb0]
    simp only [pa1]; ring
  · rw [recB n 0 t ht]; push_cast
    rw [split2 t n ht]
    rw [(IH t ht).1,
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pb0, sum_pb0]
    simp only [pb1, pa0]; ring

lemma cl2 (n t : ℕ) (ht : t ≤ n) : (S n 2 t ok : ℚ) = pa2 n t ∧ (S n 2 t okg : ℚ) = pb2 n t := by
  have IH : ∀ y ≤ n, (S n 1 y ok : ℚ) = pa1 n y ∧ (S n 1 y okg : ℚ) = pb1 n y := fun y hy => cl1 n y hy
  constructor
  · rw [recA n 1 t ht]; push_cast
    rw [split1 t n ht]
    rw [sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).1),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pa1, sum_pb1, sum_pb1]
    simp only [pa2]; ring
  · rw [recB n 1 t ht]; push_cast
    rw [split2 t n ht]
    rw [(IH t ht).1,
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pb1, sum_pb1]
    simp only [pb2, pa1]; ring

lemma cl3 (n t : ℕ) (ht : t ≤ n) : (S n 3 t ok : ℚ) = pa3 n t ∧ (S n 3 t okg : ℚ) = pb3 n t := by
  have IH : ∀ y ≤ n, (S n 2 y ok : ℚ) = pa2 n y ∧ (S n 2 y okg : ℚ) = pb2 n y := fun y hy => cl2 n y hy
  constructor
  · rw [recA n 2 t ht]; push_cast
    rw [split1 t n ht]
    rw [sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).1),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pa2, sum_pb2, sum_pb2]
    simp only [pa3]; ring
  · rw [recB n 2 t ht]; push_cast
    rw [split2 t n ht]
    rw [(IH t ht).1,
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pb2, sum_pb2]
    simp only [pb3, pa2]; ring

lemma cl4 (n t : ℕ) (ht : t ≤ n) : (S n 4 t ok : ℚ) = pa4 n t ∧ (S n 4 t okg : ℚ) = pb4 n t := by
  have IH : ∀ y ≤ n, (S n 3 y ok : ℚ) = pa3 n y ∧ (S n 3 y okg : ℚ) = pb3 n y := fun y hy => cl3 n y hy
  constructor
  · rw [recA n 3 t ht]; push_cast
    rw [split1 t n ht]
    rw [sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).1),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pa3, sum_pb3, sum_pb3]
    simp only [pa4]; ring
  · rw [recB n 3 t ht]; push_cast
    rw [split2 t n ht]
    rw [(IH t ht).1,
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pb3, sum_pb3]
    simp only [pb4, pa3]; ring

lemma cl5 (n t : ℕ) (ht : t ≤ n) : (S n 5 t ok : ℚ) = pa5 n t ∧ (S n 5 t okg : ℚ) = pb5 n t := by
  have IH : ∀ y ≤ n, (S n 4 y ok : ℚ) = pa4 n y ∧ (S n 4 y okg : ℚ) = pb4 n y := fun y hy => cl4 n y hy
  constructor
  · rw [recA n 4 t ht]; push_cast
    rw [split1 t n ht]
    rw [sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).1),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pa4, sum_pb4, sum_pb4]
    simp only [pa5]; ring
  · rw [recB n 4 t ht]; push_cast
    rw [split2 t n ht]
    rw [(IH t ht).1,
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pb4, sum_pb4]
    simp only [pb5, pa4]; ring

lemma cl6 (n t : ℕ) (ht : t ≤ n) : (S n 6 t ok : ℚ) = pa6 n t ∧ (S n 6 t okg : ℚ) = pb6 n t := by
  have IH : ∀ y ≤ n, (S n 5 y ok : ℚ) = pa5 n y ∧ (S n 5 y okg : ℚ) = pb5 n y := fun y hy => cl5 n y hy
  constructor
  · rw [recA n 5 t ht]; push_cast
    rw [split1 t n ht]
    rw [sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).1),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pa5, sum_pb5, sum_pb5]
    simp only [pa6]; ring
  · rw [recB n 5 t ht]; push_cast
    rw [split2 t n ht]
    rw [(IH t ht).1,
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pb5, sum_pb5]
    simp only [pb6, pa5]; ring

lemma cl7 (n t : ℕ) (ht : t ≤ n) : (S n 7 t ok : ℚ) = pa7 n t ∧ (S n 7 t okg : ℚ) = pb7 n t := by
  have IH : ∀ y ≤ n, (S n 6 y ok : ℚ) = pa6 n y ∧ (S n 6 y okg : ℚ) = pb6 n y := fun y hy => cl6 n y hy
  constructor
  · rw [recA n 6 t ht]; push_cast
    rw [split1 t n ht]
    rw [sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).1),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pa6, sum_pb6, sum_pb6]
    simp only [pa7]; ring
  · rw [recB n 6 t ht]; push_cast
    rw [split2 t n ht]
    rw [(IH t ht).1,
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pb6, sum_pb6]
    simp only [pb7, pa6]; ring

lemma cl8 (n t : ℕ) (ht : t ≤ n) : (S n 8 t ok : ℚ) = pa8 n t ∧ (S n 8 t okg : ℚ) = pb8 n t := by
  have IH : ∀ y ≤ n, (S n 7 y ok : ℚ) = pa7 n y ∧ (S n 7 y okg : ℚ) = pb7 n y := fun y hy => cl7 n y hy
  constructor
  · rw [recA n 7 t ht]; push_cast
    rw [split1 t n ht]
    rw [sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).1),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pa7, sum_pb7, sum_pb7]
    simp only [pa8]; ring
  · rw [recB n 7 t ht]; push_cast
    rw [split2 t n ht]
    rw [(IH t ht).1,
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2),
      sum_congr rfl (fun y hy => (IH y (by simp at hy; omega)).2)]
    rw [sum_pb7, sum_pb7]
    simp only [pb8, pa7]; ring

lemma closed (n : ℕ) : (a n : ℚ) = (2/2835 : ℚ) * (n : ℚ) ^ 9 + (131/630 : ℚ) * (n : ℚ) ^ 8 + (2803/945 : ℚ) * (n : ℚ) ^ 7 + (1349/90 : ℚ) * (n : ℚ) ^ 6 + (41449/1080 : ℚ) * (n : ℚ) ^ 5 + (20423/360 : ℚ) * (n : ℚ) ^ 4 + (1149293/22680 : ℚ) * (n : ℚ) ^ 3 + (22741/840 : ℚ) * (n : ℚ) ^ 2 + (2011/252 : ℚ) * (n : ℚ) ^ 1 + (1 : ℚ) := by
  rw [a_eq n]; push_cast
  rw [sum_congr rfl (fun y hy => (cl8 n y (by simp at hy; omega)).1), sum_pa8]
  ring

end OMA.P200892

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a200892.main := by
  ext m
  have hX : ((1 - X) ^ 10 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (-10 : ℚ) * X ^ 1 + C (45 : ℚ) * X ^ 2 + C (-120 : ℚ) * X ^ 3 + C (210 : ℚ) * X ^ 4 + C (-252 : ℚ) * X ^ 5 + C (210 : ℚ) * X ^ 6 + C (-120 : ℚ) * X ^ 7 + C (45 : ℚ) * X ^ 8 + C (-10 : ℚ) * X ^ 9 + C (1 : ℚ) * X ^ 10 := by
    simp only [map_neg, map_one, map_ofNat, map_natCast]; ring
  rw [hX]
  have hN : (X * (200 + 2059 * X + 2760 * X ^ 2 - 3509 * X ^ 3 - 1714 * X ^ 4 + 288 * X ^ 5 + 208 * X ^ 6 - 45 * X ^ 7 + 10 * X ^ 8 - X ^ 9) : PowerSeries ℚ) = X ^ 1 * C (200 : ℚ) + X ^ 2 * C (2059 : ℚ) + X ^ 3 * C (2760 : ℚ) + X ^ 4 * C (-3509 : ℚ) + X ^ 5 * C (-1714 : ℚ) + X ^ 6 * C (288 : ℚ) + X ^ 7 * C (208 : ℚ) + X ^ 8 * C (-45 : ℚ) + X ^ 9 * C (10 : ℚ) + X ^ 10 * C (-1 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hN]
  simp only [mul_add, map_add, coeff_mk, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mul_C, coeff_X,
    Nat.zero_le, if_true, Nat.sub_zero]
  have t1 : (OMA.S_oeis_a200892.a 1 : ℚ) = 200 := by rw [OMA.P200892.closed]; norm_num
  have t2 : (OMA.S_oeis_a200892.a 2 : ℚ) = 4059 := by rw [OMA.P200892.closed]; norm_num
  have t3 : (OMA.S_oeis_a200892.a 3 : ℚ) = 34350 := by rw [OMA.P200892.closed]; norm_num
  have t4 : (OMA.S_oeis_a200892.a 4 : ℚ) = 181336 := by rw [OMA.P200892.closed]; norm_num
  have t5 : (OMA.S_oeis_a200892.a 5 : ℚ) = 710976 := by rw [OMA.P200892.closed]; norm_num
  have t6 : (OMA.S_oeis_a200892.a 6 : ℚ) = 2269938 := by rw [OMA.P200892.closed]; norm_num
  have t7 : (OMA.S_oeis_a200892.a 7 : ℚ) = 6233356 := by rw [OMA.P200892.closed]; norm_num
  have t8 : (OMA.S_oeis_a200892.a 8 : ℚ) = 15250675 := by rw [OMA.P200892.closed]; norm_num
  have t9 : (OMA.S_oeis_a200892.a 9 : ℚ) = 34054592 := by rw [OMA.P200892.closed]; norm_num
  have t10 : (OMA.S_oeis_a200892.a 10 : ℚ) = 70608021 := by rw [OMA.P200892.closed]; norm_num
  rcases Nat.lt_or_ge m 11 with hm | hm
  · interval_cases m <;> norm_num [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, ]
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 11 := ⟨m - 11, by omega⟩
    simp only [if_pos (show 1 ≤ p + 11 by omega), if_pos (show 2 ≤ p + 11 by omega), if_pos (show 3 ≤ p + 11 by omega), if_pos (show 4 ≤ p + 11 by omega), if_pos (show 5 ≤ p + 11 by omega), if_pos (show 6 ≤ p + 11 by omega), if_pos (show 7 ≤ p + 11 by omega), if_pos (show 8 ≤ p + 11 by omega), if_pos (show 9 ≤ p + 11 by omega), if_pos (show 10 ≤ p + 11 by omega)]
    try simp only [if_neg (show ¬ (p + 11 = 0) by omega), if_neg (show ¬ (p + 11 = 1) by omega), if_neg (show ¬ (p + 11 = 2) by omega), if_neg (show ¬ (p + 11 = 3) by omega), if_neg (show ¬ (p + 11 = 4) by omega), if_neg (show ¬ (p + 11 = 5) by omega), if_neg (show ¬ (p + 11 = 6) by omega), if_neg (show ¬ (p + 11 = 7) by omega), if_neg (show ¬ (p + 11 = 8) by omega), if_neg (show ¬ (p + 11 = 9) by omega), if_neg (show ¬ (p + 11 = 10) by omega)]
    try simp only [if_neg (show ¬ (p + 11 - 0 = 0) by omega), if_neg (show ¬ (p + 11 - 1 = 0) by omega), if_neg (show ¬ (p + 11 - 2 = 0) by omega), if_neg (show ¬ (p + 11 - 3 = 0) by omega), if_neg (show ¬ (p + 11 - 4 = 0) by omega), if_neg (show ¬ (p + 11 - 5 = 0) by omega), if_neg (show ¬ (p + 11 - 6 = 0) by omega), if_neg (show ¬ (p + 11 - 7 = 0) by omega), if_neg (show ¬ (p + 11 - 8 = 0) by omega), if_neg (show ¬ (p + 11 - 9 = 0) by omega), if_neg (show ¬ (p + 11 - 10 = 0) by omega)]
    rw [show p + 11 - 1 = p + 10 by omega, show p + 11 - 2 = p + 9 by omega, show p + 11 - 3 = p + 8 by omega, show p + 11 - 4 = p + 7 by omega, show p + 11 - 5 = p + 6 by omega, show p + 11 - 6 = p + 5 by omega, show p + 11 - 7 = p + 4 by omega, show p + 11 - 8 = p + 3 by omega, show p + 11 - 9 = p + 2 by omega, show p + 11 - 10 = p + 1 by omega]
    rw [OMA.P200892.closed (p + 11), OMA.P200892.closed (p + 10), OMA.P200892.closed (p + 9), OMA.P200892.closed (p + 8), OMA.P200892.closed (p + 7), OMA.P200892.closed (p + 6), OMA.P200892.closed (p + 5), OMA.P200892.closed (p + 4), OMA.P200892.closed (p + 3), OMA.P200892.closed (p + 2), OMA.P200892.closed (p + 1)]
    push_cast
    ring
