import OMAStatements.S_oeis_a199899
import Mathlib

/-! Proof for OEIS A199899: decomposition by sign pattern `σ : Fin 4 → SignType`. The arrays with a
given pattern with `p` positive and `q` negative entries are in bijection with pairs of a `p`-tuple and a
`q`-tuple in `[1, n]` with equal sums. The admitted patterns (no two adjacent equal nonzero signs) number
`1, 12, 6, 6, 2` for `(p, q) = (0,0), (1,1), (1,2), (2,1), (2,2)` (and the patterns with `p = 0 < q` or
`q = 0 < p` contribute nothing), counted by `decide`. The pair counts are `1`, `n`, `n(n-1)/2` and
`(2n^3 + n)/3`. Hence `a(n) = (4n^3 + 18n^2 + 20n + 3)/3`, and the g.f. follows coefficientwise.
Credit: Sudharsan Rajendiran -/

namespace OMA.P199899
open Finset OMA.S_oeis_a199899

/-- tuples in `[1, n]`. -/
noncomputable abbrev T1 (n a : ℕ) : Finset (Fin a → ℤ) := Fintype.piFinset fun _ : Fin a => Icc (1 : ℤ) n

/-- `M n a b`: pairs of tuples in `[1, n]` of lengths `a`, `b` with equal sums. -/
noncomputable def M (n a b : ℕ) : ℕ := ((T1 n a ×ˢ T1 n b).filter (fun pq => ∑ i, pq.1 i = ∑ i, pq.2 i)).card

variable {k : ℕ}

def Pp (σ : Fin k → SignType) : Finset (Fin k) := univ.filter (fun i => σ i = 1)
def Pn (σ : Fin k → SignType) : Finset (Fin k) := univ.filter (fun i => σ i = -1)

lemma sum_split (σ : Fin k → SignType) (v : Fin k → ℤ) (h0 : ∀ i, σ i = 0 → v i = 0) :
    ∑ i, v i = ∑ i ∈ Pp σ, v i + ∑ i ∈ Pn σ, v i := by
  rw [← sum_filter_add_sum_filter_not univ (fun i => σ i = 1)]
  congr 1
  rw [← sum_filter_add_sum_filter_not (univ.filter fun i => ¬ σ i = 1) (fun i => σ i = -1),
    filter_filter]
  rw [show (univ.filter fun i => ¬ σ i = 1 ∧ σ i = -1) = Pn σ by
    ext i; simp only [Pn, mem_filter, mem_univ, true_and]; constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; decide, h⟩]
  rw [sum_eq_zero (s := (univ.filter fun i => ¬ σ i = 1).filter fun i => ¬ σ i = -1), add_zero]
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi
  apply h0
  rcases h : σ i with _ | _ | _
  · rfl
  · exact absurd h hi.2
  · exact absurd h hi.1

/-- the fiber of a sign pattern, with zero sum. -/
noncomputable def fib (n : ℕ) (σ : Fin k → SignType) : ℕ :=
  ((Fintype.piFinset fun _ : Fin k => Icc (-(n : ℤ)) n).filter
    (fun v => (fun i => SignType.sign (v i)) = σ ∧ ∑ i, v i = 0)).card

lemma fib_eq (n : ℕ) (σ : Fin k → SignType) : fib n σ = M n (Pp σ).card (Pn σ).card := by
  set eP := (Pp σ).equivFin
  set eN := (Pn σ).equivFin
  have memP : ∀ i, σ i = 1 → i ∈ Pp σ := fun i h => by simp [Pp, h]
  have memN : ∀ i, σ i = -1 → i ∈ Pn σ := fun i h => by simp [Pn, h]
  have sP : ∀ j, σ (eP.symm j : Fin k) = 1 := fun j => by
    exact (mem_filter.1 (eP.symm j).2).2
  have sN : ∀ j, σ (eN.symm j : Fin k) = -1 := fun j => by
    exact (mem_filter.1 (eN.symm j).2).2
  let G : (Fin (Pp σ).card → ℤ) × (Fin (Pn σ).card → ℤ) → Fin k → ℤ := fun pq i =>
    if h : σ i = 1 then pq.1 (eP ⟨i, memP i h⟩) else if h' : σ i = -1 then -pq.2 (eN ⟨i, memN i h'⟩) else 0
  have sumP : ∀ w : Fin k → ℤ, ∑ i ∈ Pp σ, w i = ∑ j, w (eP.symm j) := fun w => by
    rw [← sum_coe_sort (Pp σ), ← Equiv.sum_comp eP.symm]
  have sumN : ∀ w : Fin k → ℤ, ∑ i ∈ Pn σ, w i = ∑ j, w (eN.symm j) := fun w => by
    rw [← sum_coe_sort (Pn σ), ← Equiv.sum_comp eN.symm]
  have GP : ∀ pq j, G pq (eP.symm j) = pq.1 j := fun pq j => by
    simp only [G, dif_pos (sP j)]; congr 1; simp
  have GN : ∀ pq j, G pq (eN.symm j) = -pq.2 j := fun pq j => by
    have h1 : σ (eN.symm j : Fin k) ≠ 1 := by rw [sN j]; decide
    simp only [G, dif_neg h1, dif_pos (sN j)]; congr 2; simp
  apply card_nbij' (fun v => (fun j => v (eP.symm j), fun j => -v (eN.symm j))) G
  · intro v hv
    simp only [coe_filter, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq, funext_iff] at hv
    obtain ⟨hb, hs, hz⟩ := hv
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq]
    have hpos : ∀ j, 0 < v (eP.symm j) := fun j => sign_eq_one_iff.1 ((hs _).trans (sP j))
    have hneg : ∀ j, v (eN.symm j) < 0 := fun j => sign_eq_neg_one_iff.1 ((hs _).trans (sN j))
    refine ⟨⟨fun j => ⟨by have := hpos j; omega, (hb _).2⟩, fun j => ⟨by have := hneg j; omega,
      by have := (hb (eN.symm j : Fin k)).1; omega⟩⟩, ?_⟩
    have := sum_split σ v (fun i h => sign_eq_zero_iff.1 ((hs i).trans h))
    rw [hz, sumP, sumN] at this
    simp only [sum_neg_distrib]; linarith
  · rintro ⟨p, q⟩ hpq
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq] at hpq
    obtain ⟨⟨hp, hq⟩, hs⟩ := hpq
    simp only [coe_filter, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq]
    have hval : ∀ i, (σ i = 1 ∧ 1 ≤ G (p, q) i ∧ G (p, q) i ≤ n) ∨
        (σ i = -1 ∧ -(n : ℤ) ≤ G (p, q) i ∧ G (p, q) i ≤ -1) ∨ (σ i = 0 ∧ G (p, q) i = 0) := by
      intro i
      by_cases h1 : σ i = 1
      · left; simp only [G, dif_pos h1]; exact ⟨h1, (hp _).1, (hp _).2⟩
      · by_cases h2 : σ i = -1
        · right; left; simp only [G, dif_neg h1, dif_pos h2]
          exact ⟨h2, by have := (hq (eN ⟨i, memN i h2⟩)).2; omega,
            by have := (hq (eN ⟨i, memN i h2⟩)).1; omega⟩
        · right; right; simp only [G, dif_neg h1, dif_neg h2]
          refine ⟨?_, by simp⟩
          rcases h : σ i with _ | _ | _
          · rfl
          · exact absurd h h2
          · exact absurd h h1
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rcases hval i with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1⟩ <;> constructor <;> omega
    · funext i
      rcases hval i with ⟨e, h1, -⟩ | ⟨e, -, h2⟩ | ⟨e, h1⟩
      · rw [e]; exact sign_eq_one_iff.2 (by omega)
      · rw [e]; exact sign_eq_neg_one_iff.2 (by omega)
      · rw [e, h1]; rfl
    · rw [sum_split σ _ (fun i h => by
        rcases hval i with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, h1⟩
        · rw [h] at e; exact absurd e (by decide)
        · rw [h] at e; exact absurd e (by decide)
        · exact h1), sumP, sumN]
      simp only [GP, GN, sum_neg_distrib]
      linarith
  · intro v hv
    simp only [coe_filter, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq, funext_iff] at hv
    obtain ⟨-, hs, -⟩ := hv
    funext i
    simp only [G]
    by_cases h1 : σ i = 1
    · rw [dif_pos h1]; simp
    · by_cases h2 : σ i = -1
      · rw [dif_neg h1, dif_pos h2]; simp
      · rw [dif_neg h1, dif_neg h2]
        symm; apply sign_eq_zero_iff.1; rw [hs i]
        rcases h : σ i with _ | _ | _
        · rfl
        · exact absurd h h2
        · exact absurd h h1
  · rintro ⟨p, q⟩ _
    simp only [Prod.mk.injEq]
    exact ⟨funext fun j => GP (p, q) j, funext fun j => by rw [GN]; simp⟩



lemma card_filter_prod {α β : Type*} (A : Finset α) (B : Finset β) (P : α × β → Prop)
    [DecidablePred P] : ((A ×ˢ B).filter P).card = ∑ a ∈ A, (B.filter (fun b => P (a, b))).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

lemma M00 (n : ℕ) : M n 0 0 = 1 := by
  unfold M; rw [filter_true_of_mem (fun pq _ => by simp)]; simp

/-- pairs `(b, d)` in `[1, n]` with `b - d = e`. -/
lemma W1 (n : ℕ) (e : ℤ) (he : |e| ≤ n) :
    (((Icc (1 : ℤ) n ×ˢ Icc (1 : ℤ) n).filter (fun bd : ℤ × ℤ => bd.1 - bd.2 = e)).card : ℤ) = n - |e| := by
  rw [card_nbij' (fun bd : ℤ × ℤ => bd.1) (fun b => (b, b - e)) (t := Icc (max 1 (1 + e)) (min (n : ℤ) (n + e)))]
  · rw [Int.card_Icc]
    rcases abs_cases e with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at he ⊢
    · rw [max_eq_right (by omega), min_eq_left (by omega)]; omega
    · rw [max_eq_left (by omega), min_eq_right (by omega)]; omega
  · rintro ⟨b, d⟩ h
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq, coe_Icc, Set.mem_Icc,
      max_le_iff, le_min_iff] at h ⊢
    omega
  · intro b h
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq, coe_Icc, Set.mem_Icc,
      max_le_iff, le_min_iff] at h ⊢
    omega
  · rintro ⟨b, d⟩ h
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at h
    simp only [Prod.mk.injEq, true_and]; omega
  · intro b _; rfl

lemma gauss (m : ℕ) : 2 * ∑ a ∈ Icc (1 : ℤ) m, ((m : ℤ) + 1 - a) = (m : ℤ) * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih2 =>
    rw [show Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ) = insert ((m : ℤ) + 1) (Icc (1 : ℤ) m) by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega, sum_insert (by simp), mul_add,
      sum_congr rfl (fun a _ => show (((m + 1 : ℕ) : ℤ) + 1 - a) = ((m : ℤ) + 1 - a) + 1 by push_cast; ring),
      sum_add_distrib, mul_add, ih2]
    simp; ring

lemma sum_abs_diff (n : ℕ) :
    3 * ∑ a ∈ Icc (1 : ℤ) n, ∑ c ∈ Icc (1 : ℤ) n, |c - a| = (n : ℤ) ^ 3 - n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have e : Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ) = insert ((m : ℤ) + 1) (Icc (1 : ℤ) m) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    have hn : ((m : ℤ) + 1) ∉ Icc (1 : ℤ) m := by simp
    have inner : ∀ a ∈ Icc (1 : ℤ) m, |(m : ℤ) + 1 - a| = (m : ℤ) + 1 - a := fun a ha => by
      simp only [mem_Icc] at ha; rw [abs_of_pos (by omega)]
    have inner' : ∀ c ∈ Icc (1 : ℤ) m, |c - ((m : ℤ) + 1)| = (m : ℤ) + 1 - c := fun c hc => by
      simp only [mem_Icc] at hc; rw [abs_of_neg (by omega)]; ring
    have g := gauss m
    rw [e]
    simp only [sum_insert hn, sub_self, abs_zero, zero_add, sum_add_distrib]
    rw [sum_congr rfl inner, sum_congr rfl inner']
    push_cast
    linarith

lemma M22 (n : ℕ) : 3 * (M n 2 2 : ℤ) = 2 * (n : ℤ) ^ 3 + n := by
  have e1 : M n 2 2 = ((((Icc (1 : ℤ) n ×ˢ Icc (1 : ℤ) n) ×ˢ (Icc (1 : ℤ) n ×ˢ Icc (1 : ℤ) n))).filter
      (fun x : (ℤ × ℤ) × (ℤ × ℤ) => x.2.1 - x.2.2 = x.1.2 - x.1.1)).card := by
    unfold M
    apply card_nbij' (fun pq => ((pq.1 0, pq.2 0), (pq.1 1, pq.2 1)))
      (fun x => (![x.1.1, x.2.1], ![x.1.2, x.2.2]))
    · intro pq h
      simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq,
        Fin.sum_univ_two] at h ⊢
      exact ⟨⟨⟨h.1.1 0, h.1.2 0⟩, h.1.1 1, h.1.2 1⟩, by linarith [h.2]⟩
    · intro x h
      simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq,
        Fin.sum_univ_two] at h ⊢
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · fin_cases i <;> simp [h.1.1.1, h.1.2.1]
      · fin_cases i <;> simp [h.1.1.2, h.1.2.2]
      · simp; linarith [h.2]
    · intro pq _; ext i <;> fin_cases i <;> rfl
    · intro x _; rfl
  rw [e1, card_filter_prod]
  push_cast
  rw [sum_product]
  rw [sum_congr rfl (fun a ha => sum_congr rfl (fun c hc => by
    simp only [mem_Icc] at ha hc
    exact W1 n (c - a) (by rw [abs_le]; constructor <;> omega)))]
  have h := sum_abs_diff n
  simp only [sum_sub_distrib, sum_const, Int.card_Icc, smul_eq_mul, nsmul_eq_mul] at h ⊢
  rw [show ((n : ℤ) + 1 - 1).toNat = n by omega] at *
  push_cast
  nlinarith [h]



lemma M11 (n : ℕ) : M n 1 1 = n := by
  unfold M
  rw [card_nbij' (fun pq => pq.1 0) (fun b => (![b], ![b])) (t := Icc (1 : ℤ) n)]
  · simp
  · intro pq h
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq, coe_Icc,
      Set.mem_Icc] at h ⊢
    exact h.1.1 0
  · intro b h
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq, coe_Icc,
      Set.mem_Icc] at h ⊢
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, by simp⟩ <;> fin_cases i <;> simpa using h
  · intro pq h
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq,
      Fin.sum_univ_one] at h
    ext i <;> fin_cases i
    · rfl
    · simpa using h.2
  · intro b _; rfl

lemma pos_eq {k : ℕ} (v : Fin k → ℤ) (σ : Fin k → SignType) (hf : (fun i => SignType.sign (v i)) = σ) :
    univ.filter (fun i => 0 < v i) = Pp σ ∧ univ.filter (fun i => v i < 0) = Pn σ := by
  constructor <;> ext i <;> simp only [Pp, Pn, mem_filter, mem_univ, true_and] <;> rw [← congrFun hf i]
  · exact sign_eq_one_iff.symm
  · exact sign_eq_neg_one_iff.symm


lemma M_a0 (n a : ℕ) (ha : 1 ≤ a) : M n a 0 = 0 := by
  unfold M; rw [card_eq_zero, filter_eq_empty_iff]
  rintro ⟨p, q⟩ h hs
  simp only [mem_product, Fintype.mem_piFinset, mem_Icc] at h
  have : 0 < ∑ i, p i := Finset.sum_pos (fun i _ => by have := (h.1 i).1; omega)
    ⟨⟨0, ha⟩, mem_univ _⟩
  simp at hs; omega

lemma M_0b (n b : ℕ) (hb : 1 ≤ b) : M n 0 b = 0 := by
  unfold M; rw [card_eq_zero, filter_eq_empty_iff]
  rintro ⟨p, q⟩ h hs
  simp only [mem_product, Fintype.mem_piFinset, mem_Icc] at h
  have : 0 < ∑ i, q i := Finset.sum_pos (fun i _ => by have := (h.2 i).1; omega)
    ⟨⟨0, hb⟩, mem_univ _⟩
  simp at hs; omega

lemma M12 (n : ℕ) : 2 * (M n 1 2 : ℤ) = (n : ℤ) * (n - 1) := by
  have e1 : M n 1 2 = ((Icc (1 : ℤ) n ×ˢ Icc (1 : ℤ) n).filter (fun x : ℤ × ℤ => x.1 + x.2 ≤ n)).card := by
    unfold M
    apply card_nbij' (fun pq : (Fin 1 → ℤ) × (Fin 2 → ℤ) => (pq.2 0, pq.2 1)) (fun x => (![x.1 + x.2], ![x.1, x.2]))
    · intro pq h
      simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq,
        Fin.sum_univ_two, Fin.sum_univ_one] at h ⊢
      have := h.1.1 0; have := h.1.2 0; have := h.1.2 1
      exact ⟨⟨h.1.2 0, h.1.2 1⟩, by linarith [h.2]⟩
    · intro x h
      simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq] at h ⊢
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · fin_cases i; simp; constructor <;> linarith [h.1.1.1, h.1.2.1, h.2]
      · fin_cases i <;> simp [h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2]
      · simp
    · intro pq h
      simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq,
        Fin.sum_univ_two, Fin.sum_univ_one] at h
      ext i <;> fin_cases i
      · simpa using h.2.symm
      · rfl
      · rfl
    · intro x _; rfl
  rw [e1, card_filter_prod]
  push_cast
  have inner : ∀ b ∈ Icc (1 : ℤ) n, (((Icc (1 : ℤ) n).filter (fun c => (b, c).1 + (b, c).2 ≤ n)).card : ℤ) =
      (n : ℤ) - b := by
    intro b hb
    simp only [mem_Icc] at hb
    rw [show (Icc (1 : ℤ) n).filter (fun c => (b, c).1 + (b, c).2 ≤ n) = Icc 1 ((n : ℤ) - b) by
      ext c; simp only [mem_filter, mem_Icc]; omega, Int.card_Icc]
    omega
  rw [sum_congr rfl inner]
  have g := gauss n
  rw [show (∑ b ∈ Icc (1 : ℤ) n, ((n : ℤ) - b)) = ∑ b ∈ Icc (1 : ℤ) n, ((n : ℤ) + 1 - b) - n by
    rw [sum_congr rfl (fun b _ => show (n : ℤ) - b = ((n : ℤ) + 1 - b) - 1 by ring), sum_sub_distrib]
    simp]
  linarith

lemma M21 (n : ℕ) : M n 2 1 = M n 1 2 := by
  unfold M
  apply card_nbij' (fun pq => (pq.2, pq.1)) (fun pq => (pq.2, pq.1))
  · intro pq h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩
  · intro pq h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩
  · intro pq _; rfl
  · intro pq _; rfl

/-- the sign condition on adjacent entries. -/
def good (σ : Fin 4 → SignType) : Prop :=
  ∀ i : Fin 3, ¬ (σ i.castSucc = 1 ∧ σ i.succ = 1) ∧ ¬ (σ i.castSucc = -1 ∧ σ i.succ = -1)

instance : DecidablePred good := fun σ => by unfold good; infer_instance

lemma a_eq (n : ℕ) : a n = ∑ σ ∈ univ.filter good, M n (Pp σ).card (Pn σ).card := by
  unfold a
  rw [card_eq_sum_card_fiberwise (f := fun v => fun i => SignType.sign (v i)) (t := univ)
    (fun _ _ => mem_univ _), sum_filter]
  apply sum_congr rfl; intro σ _
  have key : ∀ v : Fin 4 → ℤ, (fun i => SignType.sign (v i)) = σ →
      ((∀ i : Fin 3, ¬ (0 < v i.castSucc ∧ 0 < v i.succ) ∧ ¬ (v i.castSucc < 0 ∧ v i.succ < 0)) ↔ good σ) := by
    intro v hf
    simp only [good, ← congrFun hf, sign_eq_one_iff, sign_eq_neg_one_iff]
  split_ifs with hg
  · rw [← fib_eq]
    unfold fib; congr 1; ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hv, hs, -⟩, hf⟩; exact ⟨hv, hf, hs⟩
    · rintro ⟨hv, hf, hs⟩
      exact ⟨⟨hv, hs, (key v hf).2 hg⟩, hf⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro v hv hf
    simp only [mem_filter] at hv
    exact hg ((key v hf).1 hv.2.2)

lemma inner (n p q : ℕ) : ∑ σ ∈ (univ.filter good).filter (fun σ => ((Pp σ).card, (Pn σ).card) = (p, q)),
    M n (Pp σ).card (Pn σ).card =
      ((univ.filter good).filter (fun σ => ((Pp σ).card, (Pn σ).card) = (p, q))).card * M n p q := by
  rw [sum_congr rfl (fun σ hσ => by
    rw [(Prod.mk.inj (mem_filter.1 hσ).2).1, (Prod.mk.inj (mem_filter.1 hσ).2).2]), sum_const, smul_eq_mul]

lemma bound : ∀ σ ∈ univ.filter good, ((Pp σ).card, (Pn σ).card) ∈ range 3 ×ˢ range 3 := by
  simp only [mem_filter, mem_univ, true_and, mem_product, mem_range]; decide

/-- the number of good sign patterns with `p` positive and `q` negative entries. -/
def cnt (p q : ℕ) : ℕ := ((univ.filter good).filter (fun σ => ((Pp σ).card, (Pn σ).card) = (p, q))).card

lemma decomp (n : ℕ) : a n = 1 * M n 0 0 + 12 * M n 1 1 + 6 * M n 1 2 + 6 * M n 2 1 + 2 * M n 2 2 +
    4 * M n 1 0 + 4 * M n 0 1 + 3 * M n 2 0 + 3 * M n 0 2 := by
  rw [a_eq, ← sum_fiberwise_of_maps_to bound, sum_product]
  simp only [sum_range_succ, sum_range_zero, zero_add, inner]
  have e : ∀ p q, ((univ.filter good).filter (fun σ => ((Pp σ).card, (Pn σ).card) = (p, q))).card =
      cnt p q := fun _ _ => rfl
  simp only [e]
  rw [show cnt 0 0 = 1 by decide, show cnt 0 1 = 4 by decide, show cnt 0 2 = 3 by decide,
    show cnt 1 0 = 4 by decide, show cnt 1 1 = 12 by decide, show cnt 1 2 = 6 by decide,
    show cnt 2 0 = 3 by decide, show cnt 2 1 = 6 by decide, show cnt 2 2 = 2 by decide]
  ring

lemma closed (n : ℕ) : (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 18 * (n : ℚ) ^ 2 + 20 * n + 3) / 3 := by
  rw [decomp]
  have m2 : (M n 2 2 : ℚ) = (2 * (n : ℚ) ^ 3 + n) / 3 := by
    have := M22 n; rw [eq_div_iff (by norm_num)]
    exact_mod_cast (by linarith : (M n 2 2 : ℤ) * 3 = 2 * (n : ℤ) ^ 3 + n)
  have m12 : (M n 1 2 : ℚ) = (n : ℚ) * (n - 1) / 2 := by
    have := M12 n; rw [eq_div_iff (by norm_num)]
    exact_mod_cast (by linarith : (M n 1 2 : ℤ) * 2 = (n : ℤ) * (n - 1))
  push_cast
  rw [M00, M11, M21, m2, m12, M_a0 n 1 le_rfl, M_a0 n 2 (by norm_num), M_0b n 1 le_rfl, M_0b n 2 (by norm_num)]
  push_cast
  ring

end OMA.P199899

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a199899.main := by
  ext m
  have hX : ((1 - X) ^ 4 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (-4 : ℚ) * X ^ 1 + C (6 : ℚ) * X ^ 2 + C (-4 : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4 := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hX]
  have hN : (X * (3 - X) * (5 - 2 * X + X ^ 2) : PowerSeries ℚ) = X ^ 1 * C (15 : ℚ) + X ^ 2 * C (-11 : ℚ) + X ^ 3 * C (5 : ℚ) + X ^ 4 * C (-1 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hN]
  simp only [mul_add, map_add, coeff_mk, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow', coeff_X_pow,
    coeff_mul_C, coeff_X, Nat.zero_le, if_true, Nat.sub_zero]
  have t1 : (OMA.S_oeis_a199899.a 1 : ℚ) = 15 := by rw [OMA.P199899.closed]; norm_num
  have t2 : (OMA.S_oeis_a199899.a 2 : ℚ) = 49 := by rw [OMA.P199899.closed]; norm_num
  have t3 : (OMA.S_oeis_a199899.a 3 : ℚ) = 111 := by rw [OMA.P199899.closed]; norm_num
  have t4 : (OMA.S_oeis_a199899.a 4 : ℚ) = 209 := by rw [OMA.P199899.closed]; norm_num
  rcases Nat.lt_or_ge m 5 with hm | hm
  · interval_cases m <;> norm_num [t1, t2, t3, t4]
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 5 := ⟨m - 5, by omega⟩
    simp only [if_pos (show 1 ≤ p + 5 by omega), if_pos (show 2 ≤ p + 5 by omega), if_pos (show 3 ≤ p + 5 by omega), if_pos (show 4 ≤ p + 5 by omega)]
    rw [show p + 5 - 1 = p + 4 by omega, show p + 5 - 2 = p + 3 by omega, show p + 5 - 3 = p + 2 by omega, show p + 5 - 4 = p + 1 by omega]
    simp only [if_neg (show ¬ (p + 5 = 0) by omega), if_neg (show ¬ (p + 4 = 0) by omega), if_neg (show ¬ (p + 3 = 0) by omega), if_neg (show ¬ (p + 2 = 0) by omega), if_neg (show ¬ (p + 1 = 0) by omega),
      if_neg (show ¬ (p + 5 = 1) by omega), if_neg (show ¬ (p + 5 = 2) by omega), if_neg (show ¬ (p + 5 = 3) by omega), if_neg (show ¬ (p + 5 = 4) by omega)]
    rw [OMA.P199899.closed (p + 5), OMA.P199899.closed (p + 4), OMA.P199899.closed (p + 3), OMA.P199899.closed (p + 2), OMA.P199899.closed (p + 1)]
    push_cast
    ring
