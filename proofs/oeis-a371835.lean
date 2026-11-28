import OMAStatements.S_oeis_a371835
import Mathlib

/-! Proof for OEIS A371835: for `2k ≤ n ≤ 3k + 2` the box `[-k, k]³` minus the points with
`|x| + |y| + |z| > n` (all coordinates are then nonzero, giving 8 sign classes, each a simplex
`a + b + c ≤ 3k - n - 1` via `a = k - |x|`). For `n ≤ 2k + 1` the octahedron `|x| + |y| + |z| ≤ n`
(two half-octahedra) minus the points with some `|coordinate| > k` (at most one such coordinate; each
case is two shifted half-octahedra of size `n - k - 1`). Half-octahedra and simplices are counted by
slicing.
Credit: Sudharsan Rajendiran -/

namespace OMA.P371835
open OMA.S_oeis_a371835 Finset

noncomputable abbrev I (m : ℕ) : Finset ℤ := Icc (-(m : ℤ)) m
noncomputable abbrev B3 (m : ℕ) : Finset (ℤ × ℤ × ℤ) := I m ×ˢ I m ×ˢ I m
noncomputable abbrev J (s : ℕ) : Finset ℤ := Icc (0 : ℤ) s

/-! ## Generic counting tools -/

lemma card_filter_prod {α β : Type*} (A : Finset α) (B : Finset β) (P : α × β → Prop)
    [DecidablePred P] : ((A ×ˢ B).filter P).card = ∑ a ∈ A, (B.filter (fun b => P (a, b))).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

lemma reidx (m : ℕ) (f : ℤ → ℤ) : ∑ a ∈ J m, f ((m : ℤ) - a) = ∑ j ∈ range (m + 1), f (j : ℤ) := by
  apply sum_nbij' (fun a : ℤ => ((m : ℤ) - a).toNat) (fun j : ℕ => (m : ℤ) - j)
  · intro a ha; simp at ha ⊢; omega
  · intro j hj; simp at hj ⊢; omega
  · intro a ha; simp at ha; simp; omega
  · intro j _; simp
  · intro a ha; simp only [mem_Icc] at ha; congr 1; omega

lemma SA (c : ℤ) (Q : ℕ) :
    ∑ s ∈ Icc (-(Q : ℤ)) Q, (c - 2 * |s|) = (2 * Q + 1) * c - 2 * Q * (Q + 1) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have e : Icc (-((Q + 1 : ℕ) : ℤ)) ((Q + 1 : ℕ) : ℤ) =
        insert (-((Q : ℤ) + 1)) (insert ((Q : ℤ) + 1) (Icc (-(Q : ℤ)) Q)) := by
      ext s; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih]
    rw [abs_of_neg (by omega), abs_of_pos (by omega)]
    push_cast; ring

lemma SB (m : ℕ) : 3 * ∑ j ∈ range (m + 1), (2 * (j : ℤ) ^ 2 + 2 * j + 1) =
    ((m : ℤ) + 1) * (2 * m ^ 2 + 4 * m + 3) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

lemma SC (t : ℕ) : 2 * ∑ j ∈ range (t + 1), ((j : ℤ) + 1) = ((t : ℤ) + 1) * (t + 2) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

lemma SD (s : ℕ) : 3 * ∑ j ∈ range (s + 1), (((j : ℤ) + 1) * (j + 2)) = ((s : ℤ) + 1) * (s + 2) * (s + 3) := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

lemma colA (M : ℕ) (t : ℤ) (h0 : 0 ≤ t) (h1 : t ≤ M) :
    (((I M).filter (fun z => |z| ≤ t)).card : ℤ) = 2 * t + 1 := by
  have : (I M).filter (fun z => |z| ≤ t) = Icc (-t) t := by
    ext z; simp only [mem_filter, mem_Icc, abs_le]; omega
  rw [this, Int.card_Icc]; omega

lemma colA0 (M : ℕ) (t : ℤ) (h : t < 0) : ((I M).filter (fun z => |z| ≤ t)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro z _ hz; have := abs_nonneg z; omega

lemma colB (s : ℕ) (t : ℤ) (h0 : 0 ≤ t) (h1 : t ≤ s) :
    (((J s).filter (fun c => c ≤ t)).card : ℤ) = t + 1 := by
  have : (J s).filter (fun c => c ≤ t) = Icc 0 t := by
    ext z; simp only [mem_filter, mem_Icc]; omega
  rw [this, Int.card_Icc]; omega

lemma colB0 (s : ℕ) (t : ℤ) (h : t < 0) : ((J s).filter (fun c => c ≤ t)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro z hz h'; simp only [mem_Icc] at hz; omega

/-! ## Diamonds and simplices -/

lemma D2 (M : ℕ) (j : ℤ) (h0 : 0 ≤ j) (h1 : j ≤ M) :
    (((I M ×ˢ I M).filter (fun p : ℤ × ℤ => |p.1| + |p.2| ≤ j)).card : ℤ) = 2 * j ^ 2 + 2 * j + 1 := by
  rw [card_filter_prod]
  have hc : ∀ y ∈ I M, (I M).filter (fun z => |(y, z).1| + |(y, z).2| ≤ j) =
      (I M).filter (fun z => |z| ≤ j - |y|) := by
    intro y _; apply filter_congr; intro z _; simp only; constructor <;> intro h <;> linarith
  rw [sum_congr rfl (fun y hy => by rw [hc y hy])]
  obtain ⟨J', rfl⟩ : ∃ J' : ℕ, j = J' := ⟨j.toNat, by omega⟩
  rw [← sum_subset (s₁ := Icc (-(J' : ℤ)) J') (fun y hy => by
      simp only [mem_Icc] at hy ⊢; omega) (fun y _ hy => by
      simp only [mem_Icc, not_and_or, not_le] at hy
      apply colA0
      rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> omega)]
  push_cast
  rw [sum_congr rfl (fun y hy => by
    simp only [mem_Icc] at hy
    exact colA M (J' - |y|) (by rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
      (by have := abs_nonneg y; omega))]
  have := SA (2 * J' + 1) J'
  rw [show (∑ x ∈ Icc (-(J' : ℤ)) J', (2 * (J' - |x|) + 1)) =
      ∑ x ∈ Icc (-(J' : ℤ)) J', ((2 * J' + 1) - 2 * |x|) from sum_congr rfl (fun _ _ => by ring), this]
  ring

/-- the half octahedron `x ≥ 0`, `|x| + |y| + |z| ≤ m`. -/
noncomputable def HS (m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (B3 m).filter (fun v : ℤ × ℤ × ℤ => 0 ≤ v.1 ∧ |v.1| + |v.2.1| + |v.2.2| ≤ m)

lemma card_HS (m : ℕ) : 3 * ((HS m).card : ℤ) = (m + 1) * (2 * m ^ 2 + 4 * m + 3) := by
  unfold HS
  rw [card_filter_prod]
  have hc : ∀ a ∈ I m, (I m ×ˢ I m).filter (fun q : ℤ × ℤ => 0 ≤ (a, q).1 ∧
      |(a, q).1| + |(a, q).2.1| + |(a, q).2.2| ≤ m) =
      if 0 ≤ a then (I m ×ˢ I m).filter (fun q : ℤ × ℤ => |q.1| + |q.2| ≤ m - a) else ∅ := by
    intro a _
    split_ifs with ha
    · apply filter_congr; intro q _; simp only [abs_of_nonneg ha]; constructor
      · rintro ⟨-, h⟩; linarith
      · intro h; exact ⟨ha, by linarith⟩
    · rw [filter_eq_empty_iff]; rintro q - ⟨h, -⟩; exact ha h
  rw [sum_congr rfl (fun y hy => by rw [hc y hy])]
  rw [← sum_subset (s₁ := J m) (fun a ha => by simp only [mem_Icc] at ha ⊢; omega)
    (fun a h1 ha => by
      simp only [mem_Icc] at h1 ha
      rw [if_neg (by omega), card_empty])]
  push_cast
  rw [sum_congr rfl (fun a ha => by
    simp only [mem_Icc] at ha
    try simp only [if_pos ha.1]
    exact D2 m (m - a) (by omega) (by omega))]
  rw [reidx m (fun j => 2 * j ^ 2 + 2 * j + 1)]
  exact SB m

noncomputable def D3 (s : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (J s ×ˢ J s ×ˢ J s).filter (fun v : ℤ × ℤ × ℤ => v.1 + v.2.1 + v.2.2 ≤ s)

lemma D2' (s : ℕ) (t : ℤ) (h0 : 0 ≤ t) (h1 : t ≤ s) :
    2 * (((J s ×ˢ J s).filter (fun p : ℤ × ℤ => p.1 + p.2 ≤ t)).card : ℤ) = (t + 1) * (t + 2) := by
  rw [card_filter_prod]
  have hc : ∀ b ∈ J s, (J s).filter (fun c => (b, c).1 + (b, c).2 ≤ t) =
      (J s).filter (fun c => c ≤ t - b) := by
    intro b _; apply filter_congr; intro c _; simp only; constructor <;> intro h <;> linarith
  rw [sum_congr rfl (fun y hy => by rw [hc y hy])]
  obtain ⟨T', rfl⟩ : ∃ T' : ℕ, t = T' := ⟨t.toNat, by omega⟩
  rw [← sum_subset (s₁ := J T') (fun b hb => by simp only [mem_Icc] at hb ⊢; omega)
    (fun b hb hb' => by
      simp only [mem_Icc, not_and_or, not_le] at hb hb'
      apply colB0; omega)]
  push_cast
  rw [sum_congr rfl (fun b hb => by
    simp only [mem_Icc] at hb
    exact colB s (T' - b) (by omega) (by omega))]
  rw [reidx T' (fun j => j + 1)]
  exact SC T'

lemma card_D3 (s : ℕ) : 6 * ((D3 s).card : ℤ) = (s + 1) * (s + 2) * (s + 3) := by
  unfold D3
  rw [card_filter_prod]
  have hc : ∀ a ∈ J s, (J s ×ˢ J s).filter (fun q : ℤ × ℤ => (a, q).1 + (a, q).2.1 + (a, q).2.2 ≤ s) =
      (J s ×ˢ J s).filter (fun q : ℤ × ℤ => q.1 + q.2 ≤ s - a) := by
    intro a _; apply filter_congr; intro q _; simp only; constructor <;> intro h <;> linarith
  rw [sum_congr rfl (fun y hy => by rw [hc y hy])]
  push_cast
  rw [show (6 : ℤ) = 3 * 2 by norm_num, mul_assoc, mul_sum]
  rw [sum_congr rfl (fun a ha => by
    simp only [mem_Icc] at ha
    exact D2' s (s - a) (by omega) (by omega))]
  rw [reidx s (fun j => (j + 1) * (j + 2))]
  exact SD s

/-! ## Signs -/

def sg (e : Bool) (t : ℤ) : ℤ := if e then -t else t

lemma abs_sg (e : Bool) (t : ℤ) (ht : 0 ≤ t) : |sg e t| = t := by
  cases e <;> simp [sg, abs_of_nonneg ht]

lemma sg_neg (e : Bool) (t : ℤ) (ht : 0 < t) : decide (sg e t < 0) = e := by
  cases e <;> simp [sg] <;> omega

lemma sg_abs (x : ℤ) : sg (decide (x < 0)) |x| = x := by
  rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩
  · simp [sg, h, not_lt.2 h']
  · simp [sg, h, h']

/-! ## The regime `2k ≤ n ≤ 3k + 2` -/

lemma T_eq_box (n k : ℕ) (hk : k ≤ n) :
    T n k = ((B3 k).filter (fun v : ℤ × ℤ × ℤ => |v.1| + |v.2.1| + |v.2.2| ≤ n)).card := by
  unfold T; congr 1
  ext ⟨x, y, z⟩
  simp only [mem_filter, mem_product, mem_Icc, max_le_iff]
  rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases y with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases z with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h1, h2, h3] <;> omega

lemma card_B3 (k : ℕ) : ((B3 k).card : ℤ) = (2 * k + 1) ^ 3 := by
  simp only [card_product, Int.card_Icc]
  push_cast
  rw [show ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 by omega]
  push_cast; ring

lemma card_C (n k : ℕ) (h1 : 2 * k ≤ n) (s : ℕ) (hs : (s : ℤ) = 3 * k - n - 1) :
    ((B3 k).filter (fun v : ℤ × ℤ × ℤ => ¬ |v.1| + |v.2.1| + |v.2.2| ≤ n)).card = 8 * (D3 s).card := by
  have h8 : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
  rw [← h8, ← card_product]
  apply card_nbij'
    (fun v : ℤ × ℤ × ℤ => ((decide (v.1 < 0), decide (v.2.1 < 0), decide (v.2.2 < 0)),
      ((k : ℤ) - |v.1|, (k : ℤ) - |v.2.1|, (k : ℤ) - |v.2.2|)))
    (fun p : (Bool × Bool × Bool) × (ℤ × ℤ × ℤ) => (sg p.1.1 (k - p.2.1), sg p.1.2.1 (k - p.2.2.1), sg p.1.2.2 (k - p.2.2.2)))
  · rintro ⟨x, y, z⟩ hv
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_Icc] at hv
    simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, D3, coe_filter,
      Set.mem_ofPred_eq, mem_product, mem_Icc]
    rcases abs_cases x with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases abs_cases y with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
      rcases abs_cases z with ⟨a3, _⟩ | ⟨a3, _⟩ <;> omega
  · rintro ⟨⟨e1, e2, e3⟩, ⟨a, b, c⟩⟩ hp
    simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, D3, coe_filter,
      Set.mem_ofPred_eq, mem_product, mem_Icc] at hp
    have q1 := abs_sg e1 (k - a) (by omega)
    have q2 := abs_sg e2 (k - b) (by omega)
    have q3 := abs_sg e3 (k - c) (by omega)
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    all_goals first
      | (rw [q1, q2, q3]; omega)
      | (rcases abs_cases (sg e1 (k - a)) with ⟨r, _⟩ | ⟨r, _⟩ <;> omega)
      | (rcases abs_cases (sg e2 (k - b)) with ⟨r, _⟩ | ⟨r, _⟩ <;> omega)
      | (rcases abs_cases (sg e3 (k - c)) with ⟨r, _⟩ | ⟨r, _⟩ <;> omega)
  · rintro ⟨x, y, z⟩ _
    simp only [sub_sub_cancel, sg_abs]
  · rintro ⟨⟨e1, e2, e3⟩, ⟨a, b, c⟩⟩ hp
    simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, D3, coe_filter,
      Set.mem_ofPred_eq, mem_product, mem_Icc] at hp
    simp only [Prod.mk.injEq]
    refine ⟨⟨sg_neg e1 _ (by omega), sg_neg e2 _ (by omega), sg_neg e3 _ (by omega)⟩, ?_, ?_, ?_⟩
    · rw [abs_sg e1 _ (by omega)]; ring
    · rw [abs_sg e2 _ (by omega)]; ring
    · rw [abs_sg e3 _ (by omega)]; ring

lemma conj1 (n k : ℕ) (h1 : 2 * k ≤ n) (h2 : n ≤ 3 * k + 2) :
    3 * (T n k : ℤ) = 3 * (2 * k + 1) ^ 3 - 4 * ((3 * k - n : ℤ) * (3 * k - n + 1) * (3 * k - n + 2)) := by
  rw [T_eq_box n k (by omega)]
  have hsplit := card_filter_add_card_filter_not
    (s := B3 k) (fun v : ℤ × ℤ × ℤ => |v.1| + |v.2.1| + |v.2.2| ≤ n)
  have hB := card_B3 k
  rcases Nat.lt_or_ge n (3 * k) with h | h
  · obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = 3 * k - n - 1 := ⟨3 * k - n - 1, by omega⟩
    have hC := card_C n k h1 s hs
    have hD := card_D3 s
    have : ((B3 k).filter (fun v : ℤ × ℤ × ℤ => |v.1| + |v.2.1| + |v.2.2| ≤ n)).card +
        8 * (D3 s).card = (B3 k).card := by rw [← hC]; exact hsplit
    have hz : (((B3 k).filter (fun v : ℤ × ℤ × ℤ => |v.1| + |v.2.1| + |v.2.2| ≤ n)).card : ℤ) +
        8 * (D3 s).card = (B3 k).card := by exact_mod_cast this
    rw [hB] at hz
    have e : (3 * k - n : ℤ) = s + 1 := by omega
    rw [e]
    nlinarith
  · have hC : ((B3 k).filter (fun v : ℤ × ℤ × ℤ => ¬ |v.1| + |v.2.1| + |v.2.2| ≤ n)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro ⟨x, y, z⟩ hv
      simp only [mem_product, mem_Icc] at hv
      rcases abs_cases x with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases abs_cases y with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
        rcases abs_cases z with ⟨a3, _⟩ | ⟨a3, _⟩ <;> simp only [a1, a2, a3] <;> omega
    rw [hC, add_zero] at hsplit
    rw [hsplit, hB]
    have : (3 * k - n : ℤ) = 0 ∨ (3 * k - n : ℤ) = -1 ∨ (3 * k - n : ℤ) = -2 := by omega
    rcases this with h' | h' | h' <;> rw [h'] <;> ring

/-! ## The regime `n ≤ 2k + 1` -/

/-- the octahedron `|x| + |y| + |z| ≤ n`. -/
noncomputable def Oct (n : ℕ) : Finset (ℤ × ℤ × ℤ) := (B3 n).filter (fun v : ℤ × ℤ × ℤ => |v.1| + |v.2.1| + |v.2.2| ≤ n)

lemma card_Oct (n : ℕ) (hn : 1 ≤ n) : (Oct n).card = (HS n).card + (HS (n - 1)).card := by
  have e : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [← card_filter_add_card_filter_not (s := Oct n) (fun v : ℤ × ℤ × ℤ => 0 ≤ v.1)]
  congr 1
  · unfold Oct HS; rw [filter_filter]; apply congrArg; ext v; simp only [mem_filter]; tauto
  · apply card_nbij' (fun v : ℤ × ℤ × ℤ => (-v.1 - 1, v.2.1, v.2.2)) (fun v : ℤ × ℤ × ℤ => (-v.1 - 1, v.2.1, v.2.2))
    · rintro ⟨x, y, z⟩ hv
      simp only [Oct, HS, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Icc] at hv ⊢
      simp only [e] at hv ⊢
      rcases abs_cases x with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases abs_cases y with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
        rcases abs_cases z with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
        rcases abs_cases (-x - 1) with ⟨a4, _⟩ | ⟨a4, _⟩ <;> omega
    · rintro ⟨x, y, z⟩ hv
      simp only [Oct, HS, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Icc] at hv ⊢
      simp only [e] at hv ⊢
      rcases abs_cases x with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases abs_cases y with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
        rcases abs_cases z with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
        rcases abs_cases (-x - 1) with ⟨a4, _⟩ | ⟨a4, _⟩ <;> omega
    · rintro ⟨x, y, z⟩ _; simp
    · rintro ⟨x, y, z⟩ _; simp

/-- points of the octahedron with `|x| > k`. -/
noncomputable def Ex (n k : ℕ) : Finset (ℤ × ℤ × ℤ) := (Oct n).filter (fun v : ℤ × ℤ × ℤ => (k : ℤ) < |v.1|)

lemma card_Ex (n k : ℕ) (h : k + 1 ≤ n) : (Ex n k).card = 2 * (HS (n - k - 1)).card := by
  have e : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - k - 1 := by omega
  rw [← card_filter_add_card_filter_not (s := Ex n k) (fun v : ℤ × ℤ × ℤ => 0 ≤ v.1), two_mul]
  congr 1
  · apply card_nbij' (fun v : ℤ × ℤ × ℤ => (v.1 - k - 1, v.2.1, v.2.2)) (fun v : ℤ × ℤ × ℤ => (v.1 + k + 1, v.2.1, v.2.2))
    · rintro ⟨x, y, z⟩ hv
      simp only [Ex, Oct, HS, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Icc] at hv ⊢
      simp only [e] at hv ⊢
      rcases abs_cases x with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases abs_cases y with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
        rcases abs_cases z with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
        rcases abs_cases (x - k - 1) with ⟨a4, _⟩ | ⟨a4, _⟩ <;> omega
    · rintro ⟨x, y, z⟩ hv
      simp only [Ex, Oct, HS, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Icc] at hv ⊢
      simp only [e] at hv ⊢
      rcases abs_cases x with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases abs_cases y with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
        rcases abs_cases z with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
        rcases abs_cases (x + k + 1) with ⟨a4, _⟩ | ⟨a4, _⟩ <;> omega
    · rintro ⟨x, y, z⟩ _; simp only [Prod.mk.injEq, and_true]; ring
    · rintro ⟨x, y, z⟩ _; simp only [Prod.mk.injEq, and_true]; ring
  · apply card_nbij' (fun v : ℤ × ℤ × ℤ => (-v.1 - k - 1, v.2.1, v.2.2)) (fun v : ℤ × ℤ × ℤ => (-v.1 - k - 1, v.2.1, v.2.2))
    · rintro ⟨x, y, z⟩ hv
      simp only [Ex, Oct, HS, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Icc] at hv ⊢
      simp only [e] at hv ⊢
      rcases abs_cases x with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases abs_cases y with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
        rcases abs_cases z with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
        rcases abs_cases (-x - k - 1) with ⟨a4, _⟩ | ⟨a4, _⟩ <;> omega
    · rintro ⟨x, y, z⟩ hv
      simp only [Ex, Oct, HS, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Icc] at hv ⊢
      simp only [e] at hv ⊢
      rcases abs_cases x with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases abs_cases y with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
        rcases abs_cases z with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
        rcases abs_cases (-x - k - 1) with ⟨a4, _⟩ | ⟨a4, _⟩ <;> omega
    · rintro ⟨x, y, z⟩ _; simp only [Prod.mk.injEq, and_true]; ring
    · rintro ⟨x, y, z⟩ _; simp only [Prod.mk.injEq, and_true]; ring

lemma Ex_empty (n k : ℕ) (h : n ≤ k) : (Ex n k).card = 0 := by
  rw [card_eq_zero, Ex, filter_eq_empty_iff]
  rintro ⟨x, y, z⟩ hv hk
  simp only [Oct, mem_filter, mem_product, mem_Icc] at hv hk
  have := abs_nonneg y; have := abs_nonneg z; omega

lemma card_Ey (n k : ℕ) : ((Oct n).filter (fun v : ℤ × ℤ × ℤ => (k : ℤ) < |v.2.1|)).card = (Ex n k).card := by
  apply card_nbij' (fun v : ℤ × ℤ × ℤ => (v.2.1, v.1, v.2.2)) (fun v : ℤ × ℤ × ℤ => (v.2.1, v.1, v.2.2))
  · rintro ⟨x, y, z⟩ hv
    simp only [Ex, Oct, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Icc] at hv ⊢
    refine ⟨⟨⟨hv.1.1.2.1, hv.1.1.1, hv.1.1.2.2⟩, by linarith [hv.1.2]⟩, hv.2⟩
  · rintro ⟨x, y, z⟩ hv
    simp only [Ex, Oct, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Icc] at hv ⊢
    refine ⟨⟨⟨hv.1.1.2.1, hv.1.1.1, hv.1.1.2.2⟩, by linarith [hv.1.2]⟩, hv.2⟩
  · rintro ⟨x, y, z⟩ _; rfl
  · rintro ⟨x, y, z⟩ _; rfl

lemma card_Ez (n k : ℕ) : ((Oct n).filter (fun v : ℤ × ℤ × ℤ => (k : ℤ) < |v.2.2|)).card = (Ex n k).card := by
  apply card_nbij' (fun v : ℤ × ℤ × ℤ => (v.2.2, v.2.1, v.1)) (fun v : ℤ × ℤ × ℤ => (v.2.2, v.2.1, v.1))
  · rintro ⟨x, y, z⟩ hv
    simp only [Ex, Oct, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Icc] at hv ⊢
    refine ⟨⟨⟨hv.1.1.2.2, hv.1.1.2.1, hv.1.1.1⟩, by linarith [hv.1.2]⟩, hv.2⟩
  · rintro ⟨x, y, z⟩ hv
    simp only [Ex, Oct, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Icc] at hv ⊢
    refine ⟨⟨⟨hv.1.1.2.2, hv.1.1.2.1, hv.1.1.1⟩, by linarith [hv.1.2]⟩, hv.2⟩
  · rintro ⟨x, y, z⟩ _; rfl
  · rintro ⟨x, y, z⟩ _; rfl

lemma split2 (n k : ℕ) (h : n ≤ 2 * k + 1) : (Oct n).card = T n k + 3 * (Ex n k).card := by
  have s1 := card_filter_add_card_filter_not (s := Oct n) (fun v : ℤ × ℤ × ℤ => (k : ℤ) < |v.1|)
  set O1 := (Oct n).filter (fun v : ℤ × ℤ × ℤ => ¬ (k : ℤ) < |v.1|)
  have s2 := card_filter_add_card_filter_not (s := O1) (fun v : ℤ × ℤ × ℤ => (k : ℤ) < |v.2.1|)
  set O2 := O1.filter (fun v : ℤ × ℤ × ℤ => ¬ (k : ℤ) < |v.2.1|)
  have s3 := card_filter_add_card_filter_not (s := O2) (fun v : ℤ × ℤ × ℤ => (k : ℤ) < |v.2.2|)
  have e2 : O1.filter (fun v : ℤ × ℤ × ℤ => (k : ℤ) < |v.2.1|) = (Oct n).filter (fun v : ℤ × ℤ × ℤ => (k : ℤ) < |v.2.1|) := by
    ext ⟨x, y, z⟩
    simp only [O1, Oct, mem_filter, mem_product, mem_Icc]
    have := abs_nonneg x; have := abs_nonneg z
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  have e3 : O2.filter (fun v : ℤ × ℤ × ℤ => (k : ℤ) < |v.2.2|) = (Oct n).filter (fun v : ℤ × ℤ × ℤ => (k : ℤ) < |v.2.2|) := by
    ext ⟨x, y, z⟩
    simp only [O2, O1, Oct, mem_filter, mem_product, mem_Icc]
    have := abs_nonneg x; have := abs_nonneg y
    constructor
    · rintro ⟨⟨⟨h1, -⟩, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨⟨h1, by omega⟩, by omega⟩, h2⟩
  have e4 : (O2.filter (fun v : ℤ × ℤ × ℤ => ¬ (k : ℤ) < |v.2.2|)).card = T n k := by
    unfold T; congr 1
    ext ⟨x, y, z⟩
    simp only [O2, O1, Oct, mem_filter, mem_product, mem_Icc, max_le_iff, not_lt]
    tauto
  rw [e3, card_Ez, e4] at s3
  rw [e2, card_Ey] at s2
  change (Ex n k).card + O1.card = (Oct n).card at s1
  omega

lemma conj2 (n k : ℕ) (h1 : n ≤ 2 * k + 1) (h2 : k ≤ n) (hn : 1 ≤ n) :
    3 * (T n k : ℤ) = (n + 1) * (2 * n ^ 2 + 4 * n + 3) + n * (2 * (n - 1) ^ 2 + 4 * (n - 1) + 3)
      - 6 * ((n - k) * (2 * (n - k - 1) ^ 2 + 4 * (n - k - 1) + 3)) := by
  have hs := split2 n k h1
  rw [card_Oct n hn] at hs
  have hA := card_HS n
  have hB := card_HS (n - 1)
  rw [show ((n - 1 : ℕ) : ℤ) = n - 1 by omega] at hB
  rcases Nat.lt_or_ge k n with h | h
  · rw [card_Ex n k (by omega)] at hs
    have hC := card_HS (n - k - 1)
    rw [show ((n - k - 1 : ℕ) : ℤ) = n - k - 1 by omega] at hC
    have hz : ((HS n).card : ℤ) + (HS (n - 1)).card = T n k + 3 * (2 * (HS (n - k - 1)).card) := by
      exact_mod_cast hs
    have e : ((n : ℤ) - k - 1 + 1) = n - k := by ring
    rw [e] at hC
    linarith
  · have hk : n = k := by omega
    subst hk
    rw [Ex_empty n n le_rfl] at hs
    have hz : ((HS n).card : ℤ) + (HS (n - 1)).card = T n n := by exact_mod_cast hs
    simp only [sub_self, zero_mul, mul_zero, sub_zero]
    linarith

end OMA.P371835

theorem OMA.solution : type_of% @OMA.S_oeis_a371835.main := by
  constructor
  · intro n k h1 h2
    have a1 : n ≤ 3 * k + 2 := by
      have : (n : ℚ) ≤ 3 * k + 2 := by linarith
      exact_mod_cast this
    have a2 : 2 * k ≤ n := by
      have : (2 * k : ℚ) ≤ n := by linarith
      exact_mod_cast this
    rw [OMA.P371835.conj1 n k a2 a1]
    ring
  · intro n k h1 h2
    have a1 : n ≤ 2 * k + 1 := by
      have : (n : ℚ) ≤ 2 * k + 1 := by linarith
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : k = 0 := by omega
      decide
    · rw [OMA.P371835.conj2 n k a1 h2 hn]
      ring
