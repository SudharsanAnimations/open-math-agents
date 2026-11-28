import OMAStatements.S_oeis_a201815
import Mathlib

/-! Proof for OEIS A201815: decomposition by sign pattern `σ : Fin 7 → SignType`. The arrays with a
given balanced pattern with `j` positive and `j` negative entries are in bijection with pairs of
`j`-tuples in `[1, n]` with equal sums; there are `1, 42, 210, 140` balanced patterns for `j = 0, 1, 2, 3`
(counted by the recursion `c(k+1,a,b) = c(k,a,b) + c(k,a-1,b) + c(k,a,b-1)`). The pair counts are
`1`, `n`, `(2n^3 + n)/3` (via `∑_(a,c) (n - |a - c|)`) and `(11n^5 + 5n^3 + 4n)/20`; the last is the
coefficient of `x^(3m)` in `(1 + x + ⋯ + x^m)^6`, `m = n - 1`, extracted using
`(1 - x)^6 ∑ C(j+5, 5) x^j = 1`. Hence `a(n) = 77n^5 + 175n^3 + 140n + 1`, and the g.f. follows coefficientwise.
Credit: Sudharsan Rajendiran -/

namespace OMA.P201815
open Finset OMA.S_oeis_a201815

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



/-! ## The pair count `M n 3 3` via generating functions -/

noncomputable abbrev arrN (m k : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k => range (m + 1)

/-- `1 + X + ⋯ + X^m`. -/
noncomputable def PP (m : ℕ) : PowerSeries ℚ := ∑ i ∈ range (m + 1), PowerSeries.X ^ i

lemma coeff_PP (m i : ℕ) : PowerSeries.coeff i (PP m) = if i ≤ m then 1 else 0 := by
  unfold PP
  simp [map_sum, PowerSeries.coeff_X_pow, Nat.lt_succ_iff]

lemma cnt_coeff (m : ℕ) : ∀ (k s : ℕ),
    (((arrN m k).filter (fun a => ∑ i, a i = s)).card : ℚ) = PowerSeries.coeff s (PP m ^ k) := by
  intro k
  induction k with
  | zero =>
    intro s
    simp only [pow_zero, PowerSeries.coeff_one]
    by_cases hs : s = 0
    · subst hs; rw [filter_true_of_mem (fun a _ => by simp)]; simp
    · rw [if_neg hs]
      rw [show (arrN m 0).filter (fun a => ∑ i, a i = s) = ∅ by
        rw [filter_eq_empty_iff]; intro a _; simp [Ne.symm hs]]
      simp
  | succ k ih =>
    intro s
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have e : ((arrN m (k + 1)).filter (fun a => ∑ i, a i = s)).card =
        ∑ x ∈ range (s + 1), ((range (m + 1)).filter (fun y => y = x)).card *
          ((arrN m k).filter (fun a => ∑ i, a i = s - x)).card := by
      rw [card_eq_sum_card_fiberwise (f := fun a => a 0) (t := range (s + 1))]
      · apply sum_congr rfl; intro x hx
        simp only [mem_range] at hx
        rw [show ((range (m + 1)).filter (fun y => y = x)).card = if x ≤ m then 1 else 0 by
          split_ifs with h
          · rw [card_eq_one]; exact ⟨x, by ext y; simp only [mem_filter, mem_range, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩⟩
          · rw [card_eq_zero, filter_eq_empty_iff]; intro y hy; simp at hy; omega]
        split_ifs with hxm
        · rw [one_mul]
          apply card_nbij' (fun a => Fin.tail a) (fun w => Fin.cons x w)
          · intro a ha
            simp only [coe_filter, Fintype.mem_piFinset, mem_range, Set.mem_ofPred_eq, mem_filter] at ha ⊢
            refine ⟨fun i => ha.1.1 _, ?_⟩
            have := ha.1.2; rw [Fin.sum_univ_succ] at this
            have h2 := ha.2
            show ∑ i : Fin k, a i.succ = s - x; omega
          · intro w hw
            simp only [coe_filter, Fintype.mem_piFinset, mem_range, Set.mem_ofPred_eq, mem_filter] at hw ⊢
            refine ⟨⟨fun i => ?_, ?_⟩, by simp⟩
            · refine Fin.cases ?_ (fun j => ?_) i
              · simp; omega
              · simpa using hw.1 j
            · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
          · intro a ha
            simp only [coe_filter, mem_filter] at ha
            rw [← ha.2]; exact Fin.cons_self_tail a
          · intro w _; simp
        · rw [zero_mul, card_eq_zero, filter_eq_empty_iff]
          intro a ha h0
          simp only [mem_filter, Fintype.mem_piFinset, mem_range] at ha
          have := ha.1 0; omega
      · intro a ha
        simp only [mem_coe, mem_filter, Fintype.mem_piFinset] at ha
        simp only [mem_coe, mem_range]
        have := ha.2; rw [Fin.sum_univ_succ] at this; omega
    rw [e]; push_cast
    apply sum_congr rfl; intro x hx
    simp only [mem_range] at hx
    rw [ih, coeff_PP]
    split_ifs with h
    · rw [show ((range (m + 1)).filter (fun y => y = x)).card = 1 by
        rw [card_eq_one]; exact ⟨x, by ext y; simp only [mem_filter, mem_range, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩⟩]; simp
    · rw [show ((range (m + 1)).filter (fun y => y = x)).card = 0 by
        rw [card_eq_zero, filter_eq_empty_iff]; intro y hy; simp at hy; omega]; simp

lemma pair_coeff (m s : ℕ) :
    ((((arrN m 3) ×ˢ (arrN m 3)).filter (fun ab => ∑ i, ab.1 i + ∑ i, ab.2 i = s)).card : ℚ) =
      PowerSeries.coeff s (PP m ^ 6) := by
  rw [show PP m ^ 6 = PP m ^ 3 * PP m ^ 3 by ring, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [card_eq_sum_card_fiberwise (f := fun ab => ∑ i, ab.1 i) (t := range (s + 1))]
  · push_cast
    apply sum_congr rfl; intro x hx
    simp only [mem_range] at hx
    rw [← cnt_coeff, ← cnt_coeff, ← Nat.cast_mul, ← card_product]
    congr 2; ext ⟨a, b⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, h⟩, rfl⟩; exact ⟨⟨ha, rfl⟩, hb, by omega⟩
    · rintro ⟨⟨ha, rfl⟩, hb, h⟩; exact ⟨⟨⟨ha, hb⟩, by omega⟩, rfl⟩
  · intro ab hab
    simp only [mem_coe, mem_filter] at hab
    simp only [mem_coe, mem_range]; omega

lemma M33_eq (m : ℕ) : M (m + 1) 3 3 =
    (((arrN m 3) ×ˢ (arrN m 3)).filter (fun ab => ∑ i, ab.1 i + ∑ i, ab.2 i = 3 * m)).card := by
  unfold M
  apply card_nbij' (fun pq : (Fin 3 → ℤ) × (Fin 3 → ℤ) => ((fun i => (pq.1 i - 1).toNat : Fin 3 → ℕ), (fun i => ((m : ℤ) + 1 - pq.2 i).toNat : Fin 3 → ℕ)))
    (fun ab : (Fin 3 → ℕ) × (Fin 3 → ℕ) => ((fun i => (ab.1 i : ℤ) + 1 : Fin 3 → ℤ), (fun i => (m : ℤ) + 1 - ab.2 i : Fin 3 → ℤ)))
  · rintro ⟨p, q⟩ h
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq,
      Fin.sum_univ_three, mem_range] at h ⊢
    push_cast at h
    obtain ⟨⟨hp, hq⟩, hs⟩ := h
    have := hp 0; have := hp 1; have := hp 2; have := hq 0; have := hq 1; have := hq 2
    refine ⟨⟨fun i => by have := hp i; omega, fun i => by have := hq i; omega⟩, by omega⟩
  · rintro ⟨a, b⟩ h
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq,
      Fin.sum_univ_three, mem_range] at h ⊢
    obtain ⟨⟨ha, hb⟩, hs⟩ := h
    push_cast
    refine ⟨⟨fun i => by have := ha i; omega, fun i => by have := hb i; omega⟩, by omega⟩
  · rintro ⟨p, q⟩ h
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq] at h
    push_cast at h
    ext i
    · have := h.1.1 i; simp; omega
    · have := h.1.2 i; simp; omega
  · rintro ⟨a, b⟩ _
    ext i <;> simp

lemma choose5 (a : ℕ) : ((a.choose 5 : ℕ) : ℚ) = (a : ℚ) * (a - 1) * (a - 2) * (a - 3) * (a - 4) / 120 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Polynomial.eval_mul, Nat.factorial] <;> ring

lemma coeff_PP6 (m : ℕ) : PowerSeries.coeff (3 * m) (PP m ^ 6) =
    ((3 * m + 5).choose 5 : ℚ) - 6 * ((2 * m + 4).choose 5) + 15 * ((m + 3).choose 5) := by
  set G : PowerSeries ℚ := PowerSeries.mk fun j => ((5 + j).choose 5 : ℚ) with hG
  have hinv : (1 - PowerSeries.X) ^ 6 * G = 1 := by
    have := (PowerSeries.invOneSubPow ℚ 6).inv_val
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at this
    simpa [hG, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose] using this
  have hP : PP m * (1 - PowerSeries.X) = 1 - PowerSeries.X ^ (m + 1) := by
    unfold PP; rw [mul_sub, mul_one, sum_mul]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ (fun i => PowerSeries.X ^ i * PowerSeries.X)]
      calc _ = (∑ x ∈ range (m + 1), PowerSeries.X ^ x - ∑ i ∈ range (m + 1), PowerSeries.X ^ i * PowerSeries.X)
            + PowerSeries.X ^ (m + 1) - PowerSeries.X ^ (m + 1) * PowerSeries.X := by ring
        _ = _ := by rw [ih]; ring
  have e : PP m ^ 6 = (1 - PowerSeries.X ^ (m + 1)) ^ 6 * G := by
    calc PP m ^ 6 = PP m ^ 6 * ((1 - PowerSeries.X) ^ 6 * G) := by rw [hinv, mul_one]
      _ = (PP m * (1 - PowerSeries.X)) ^ 6 * G := by ring
      _ = _ := by rw [hP]
  rw [e]
  have expand : ((1 - PowerSeries.X ^ (m + 1)) ^ 6 : PowerSeries ℚ) =
      1 - 6 * PowerSeries.X ^ (m + 1) + 15 * PowerSeries.X ^ (2 * (m + 1)) - 20 * PowerSeries.X ^ (3 * (m + 1))
      + 15 * PowerSeries.X ^ (4 * (m + 1)) - 6 * PowerSeries.X ^ (5 * (m + 1)) + PowerSeries.X ^ (6 * (m + 1)) := by
    ring
  rw [expand]
  simp only [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc]
  have c : ∀ (c : ℚ) (j : ℕ), PowerSeries.coeff (3 * m) (PowerSeries.C c * (PowerSeries.X ^ j * G)) =
      c * (if j ≤ 3 * m then ((5 + (3 * m - j)).choose 5 : ℚ) else 0) := by
    intro c j
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp [hG]
  have c1 : PowerSeries.coeff (3 * m) (PowerSeries.X ^ (6 * (m + 1)) * G) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have cG : PowerSeries.coeff (3 * m) G = ((5 + 3 * m).choose 5 : ℚ) := by simp [hG]
  rw [show (6 : PowerSeries ℚ) = PowerSeries.C (6 : ℚ) from (map_ofNat PowerSeries.C 6).symm,
    show (15 : PowerSeries ℚ) = PowerSeries.C (15 : ℚ) from (map_ofNat PowerSeries.C 15).symm,
    show (20 : PowerSeries ℚ) = PowerSeries.C (20 : ℚ) from (map_ofNat PowerSeries.C 20).symm, c, c, c, c, c, c1, cG]
  rw [if_neg (show ¬ 3 * (m + 1) ≤ 3 * m by omega), if_neg (show ¬ 4 * (m + 1) ≤ 3 * m by omega),
    if_neg (show ¬ 5 * (m + 1) ≤ 3 * m by omega)]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m <;> simp <;> norm_num [Nat.choose]
  · rw [if_pos (by omega), if_pos (by omega),
      show 5 + (3 * m - (m + 1)) = 2 * m + 4 by omega, show 5 + (3 * m - 2 * (m + 1)) = m + 3 by omega,
      show 5 + 3 * m = 3 * m + 5 by ring]
    ring

lemma M33 (n : ℕ) : 20 * (M n 3 3 : ℤ) = 11 * (n : ℤ) ^ 5 + 5 * (n : ℤ) ^ 3 + 4 * n := by
  rcases n with _ | m
  · have : M 0 3 3 = 0 := by
      unfold M; rw [card_eq_zero, filter_eq_empty_iff]
      rintro ⟨p, q⟩ h
      simp only [mem_product, Fintype.mem_piFinset, mem_Icc] at h
      have := h.1 0; push_cast at this; omega
    simp [this]
  · have h := pair_coeff m (3 * m)
    rw [← M33_eq, coeff_PP6, choose5, choose5, choose5] at h
    have : (20 * (M (m + 1) 3 3 : ℚ)) = 11 * ((m + 1 : ℕ) : ℚ) ^ 5 + 5 * ((m + 1 : ℕ) : ℚ) ^ 3 + 4 * ((m + 1 : ℕ) : ℚ) := by
      rw [h]; push_cast; ring
    exact_mod_cast this

/-! ## Counting sign patterns by recursion -/

/-- the number of sign patterns of length `k` with `a` entries `1` and `b` entries `-1`. -/
def cf : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a = 0 ∧ b = 0 then 1 else 0
  | k + 1, a, b => cf k a b + (if a = 0 then 0 else cf k (a - 1) b) + (if b = 0 then 0 else cf k a (b - 1))

lemma card_Pp_cons {k : ℕ} (s : SignType) (τ : Fin k → SignType) :
    (Pp (Fin.cons s τ : Fin (k + 1) → SignType)).card = (if s = 1 then 1 else 0) + (Pp τ).card := by
  simp only [Pp, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma card_Pn_cons {k : ℕ} (s : SignType) (τ : Fin k → SignType) :
    (Pn (Fin.cons s τ : Fin (k + 1) → SignType)).card = (if s = -1 then 1 else 0) + (Pn τ).card := by
  simp only [Pn, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma cntS_eq : ∀ k a b : ℕ,
    (univ.filter (fun σ : Fin k → SignType => (Pp σ).card = a ∧ (Pn σ).card = b)).card = cf k a b := by
  intro k
  induction k with
  | zero =>
    intro a b
    have : ∀ σ : Fin 0 → SignType, (Pp σ).card = 0 ∧ (Pn σ).card = 0 := fun σ => by simp [Pp, Pn]
    by_cases h : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h
      rw [filter_true_of_mem (fun σ _ => this σ)]; simp [cf]
    · rw [show cf 0 a b = 0 by simp [cf, h], card_eq_zero, filter_eq_empty_iff]
      intro σ _ h'; exact h ⟨(this σ).1 ▸ h'.1.symm, (this σ).2 ▸ h'.2.symm⟩
  | succ k ih =>
    intro a b
    have key : ∀ (Q : SignType → (Fin k → SignType) → Prop) [∀ s τ, Decidable (Q s τ)],
        (univ.filter (fun σ : Fin (k + 1) → SignType => Q (σ 0) (Fin.tail σ))).card =
          ∑ s : SignType, (univ.filter (fun τ : Fin k → SignType => Q s τ)).card := by
      intro Q _
      rw [← card_sigma]
      apply card_nbij' (fun σ => (⟨σ 0, Fin.tail σ⟩ : (_ : SignType) × (Fin k → SignType)))
        (fun p => Fin.cons p.1 p.2)
      · intro σ h; simpa using h
      · intro p h; simpa using h
      · intro σ _; simp
      · intro p _; simp
    have e : (univ.filter (fun σ : Fin (k + 1) → SignType => (Pp σ).card = a ∧ (Pn σ).card = b)) =
        univ.filter (fun σ : Fin (k + 1) → SignType =>
          (if σ 0 = 1 then 1 else 0) + (Pp (Fin.tail σ)).card = a ∧
          (if σ 0 = -1 then 1 else 0) + (Pn (Fin.tail σ)).card = b) := by
      apply filter_congr; intro σ _
      rw [← card_Pp_cons, ← card_Pn_cons, Fin.cons_self_tail]
    rw [e]
    refine (key (fun s τ => (if s = 1 then 1 else 0) + (Pp τ).card = a ∧
      (if s = -1 then 1 else 0) + (Pn τ).card = b)).trans ?_
    have huniv : (univ : Finset SignType) = {0, -1, 1} := by decide
    rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [cf, show (0 : SignType) ≠ 1 by decide, show (0 : SignType) ≠ -1 by decide,
      show (-1 : SignType) ≠ 1 by decide, show (1 : SignType) ≠ -1 by decide, if_false, if_true, zero_add]
    rw [ih]
    rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos b with hb | hb
    · subst ha hb
      rw [show (univ.filter fun τ : Fin k → SignType => (Pp τ).card = 0 ∧ 1 + (Pn τ).card = 0) = ∅ by
          rw [filter_eq_empty_iff]; intro τ _ h; omega,
        show (univ.filter fun τ : Fin k → SignType => 1 + (Pp τ).card = 0 ∧ (Pn τ).card = 0) = ∅ by
          rw [filter_eq_empty_iff]; intro τ _ h; omega]
      simp
    · subst ha
      rw [show (univ.filter fun τ : Fin k → SignType => (Pp τ).card = 0 ∧ 1 + (Pn τ).card = b) =
          univ.filter fun τ : Fin k → SignType => (Pp τ).card = 0 ∧ (Pn τ).card = b - 1 by
          apply filter_congr; intro τ _; omega,
        show (univ.filter fun τ : Fin k → SignType => 1 + (Pp τ).card = 0 ∧ (Pn τ).card = b) = ∅ by
          rw [filter_eq_empty_iff]; intro τ _ h; omega, ih]
      simp [Nat.pos_iff_ne_zero.1 hb] <;> ring
    · subst hb
      rw [show (univ.filter fun τ : Fin k → SignType => 1 + (Pp τ).card = a ∧ (Pn τ).card = 0) =
          univ.filter fun τ : Fin k → SignType => (Pp τ).card = a - 1 ∧ (Pn τ).card = 0 by
          apply filter_congr; intro τ _; omega,
        show (univ.filter fun τ : Fin k → SignType => (Pp τ).card = a ∧ 1 + (Pn τ).card = 0) = ∅ by
          rw [filter_eq_empty_iff]; intro τ _ h; omega, ih]
      simp [Nat.pos_iff_ne_zero.1 ha]
    · rw [show (univ.filter fun τ : Fin k → SignType => 1 + (Pp τ).card = a ∧ (Pn τ).card = b) =
          univ.filter fun τ : Fin k → SignType => (Pp τ).card = a - 1 ∧ (Pn τ).card = b by
          apply filter_congr; intro τ _; omega,
        show (univ.filter fun τ : Fin k → SignType => (Pp τ).card = a ∧ 1 + (Pn τ).card = b) =
          univ.filter fun τ : Fin k → SignType => (Pp τ).card = a ∧ (Pn τ).card = b - 1 by
          apply filter_congr; intro τ _; omega, ih, ih]
      simp [Nat.pos_iff_ne_zero.1 ha, Nat.pos_iff_ne_zero.1 hb] <;> ring

lemma pos_add_neg_le {k : ℕ} (σ : Fin k → SignType) : (Pp σ).card + (Pn σ).card ≤ k := by
  rw [← card_union_of_disjoint (by
    rw [Pp, Pn, disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide))]
  exact (card_le_univ _).trans (by simp)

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

/-- the count of balanced zero-sum arrays of length `k`. -/
noncomputable def A (k n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin k => Icc (-(n : ℤ)) n).filter (fun v => ∑ i, v i = 0 ∧
    (univ.filter (fun i => 0 < v i)).card = (univ.filter (fun i => v i < 0)).card)).card

lemma A_eq (k n : ℕ) : A k n = ∑ σ ∈ univ.filter (fun σ : Fin k → SignType => (Pp σ).card = (Pn σ).card),
    M n (Pp σ).card (Pp σ).card := by
  unfold A
  rw [card_eq_sum_card_fiberwise (f := fun v => fun i => SignType.sign (v i)) (t := univ)
    (fun _ _ => mem_univ _), sum_filter]
  apply sum_congr rfl; intro σ _
  split_ifs with hb
  · rw [show M n (Pp σ).card (Pp σ).card = M n (Pp σ).card (Pn σ).card by rw [hb], ← fib_eq]
    unfold fib; congr 1; ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hv, hs, -⟩, hf⟩; exact ⟨hv, hf, hs⟩
    · rintro ⟨hv, hf, hs⟩
      obtain ⟨e1, e2⟩ := pos_eq v σ hf
      exact ⟨⟨hv, hs, by rw [e1, e2, hb]⟩, hf⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro v hv hf
    simp only [mem_filter] at hv
    obtain ⟨e1, e2⟩ := pos_eq v σ hf
    exact hb (by rw [← e1, ← e2]; exact hv.2.2)

lemma group (k n J : ℕ) (hJ : ∀ σ ∈ univ.filter (fun σ : Fin k → SignType => (Pp σ).card = (Pn σ).card),
    (Pp σ).card < J) :
    A k n = ∑ j ∈ range J, (univ.filter (fun σ : Fin k → SignType =>
      (Pp σ).card = (Pn σ).card ∧ (Pp σ).card = j)).card * M n j j := by
  rw [A_eq, ← sum_fiberwise_of_maps_to (g := fun σ => (Pp σ).card) (t := range J)
    (fun σ h => mem_range.2 (hJ σ h))]
  apply sum_congr rfl; intro j _
  rw [sum_congr rfl (fun σ hσ => by rw [(mem_filter.1 hσ).2]), sum_const, smul_eq_mul, filter_filter]



lemma decomp (n : ℕ) : A 7 n = 1 * M n 0 0 + 42 * M n 1 1 + 210 * M n 2 2 + 140 * M n 3 3 := by
  have h0 : (univ.filter (fun σ : Fin 7 → SignType => (Pp σ).card = (Pn σ).card ∧
    (Pp σ).card = 0)).card = 1 := by
    rw [show (univ.filter (fun σ : Fin 7 → SignType => (Pp σ).card = (Pn σ).card ∧ (Pp σ).card = 0)) =
      univ.filter (fun σ : Fin 7 → SignType => (Pp σ).card = 0 ∧ (Pn σ).card = 0) by
      apply filter_congr; intro σ _; omega, cntS_eq]; decide
  have h1 : (univ.filter (fun σ : Fin 7 → SignType => (Pp σ).card = (Pn σ).card ∧
    (Pp σ).card = 1)).card = 42 := by
    rw [show (univ.filter (fun σ : Fin 7 → SignType => (Pp σ).card = (Pn σ).card ∧ (Pp σ).card = 1)) =
      univ.filter (fun σ : Fin 7 → SignType => (Pp σ).card = 1 ∧ (Pn σ).card = 1) by
      apply filter_congr; intro σ _; omega, cntS_eq]; decide
  have h2 : (univ.filter (fun σ : Fin 7 → SignType => (Pp σ).card = (Pn σ).card ∧
    (Pp σ).card = 2)).card = 210 := by
    rw [show (univ.filter (fun σ : Fin 7 → SignType => (Pp σ).card = (Pn σ).card ∧ (Pp σ).card = 2)) =
      univ.filter (fun σ : Fin 7 → SignType => (Pp σ).card = 2 ∧ (Pn σ).card = 2) by
      apply filter_congr; intro σ _; omega, cntS_eq]; decide
  have h3 : (univ.filter (fun σ : Fin 7 → SignType => (Pp σ).card = (Pn σ).card ∧
    (Pp σ).card = 3)).card = 140 := by
    rw [show (univ.filter (fun σ : Fin 7 → SignType => (Pp σ).card = (Pn σ).card ∧ (Pp σ).card = 3)) =
      univ.filter (fun σ : Fin 7 → SignType => (Pp σ).card = 3 ∧ (Pn σ).card = 3) by
      apply filter_congr; intro σ _; omega, cntS_eq]; decide
  rw [group 7 n 4 (fun σ _ => by have := pos_add_neg_le σ; simp only [mem_filter] at *; omega)]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [h0, h1, h2, h3]

lemma closed (n : ℕ) : (a n : ℚ) = (1 : ℚ) * (n : ℚ) ^ 0 + (140 : ℚ) * (n : ℚ) ^ 1 + (175 : ℚ) * (n : ℚ) ^ 3 + (77 : ℚ) * (n : ℚ) ^ 5 := by
  have e : a n = A 7 n := rfl
  rw [e, decomp]
  have m2 : (M n 2 2 : ℚ) = (2 * (n : ℚ) ^ 3 + n) / 3 := by
    have := M22 n; rw [eq_div_iff (by norm_num)]; exact_mod_cast (by linarith : (M n 2 2 : ℤ) * 3 = 2 * (n : ℤ) ^ 3 + n)
  have m3 : (M n 3 3 : ℚ) = (11 * (n : ℚ) ^ 5 + 5 * (n : ℚ) ^ 3 + 4 * n) / 20 := by
    have := M33 n; rw [eq_div_iff (by norm_num)]; exact_mod_cast (by linarith : (M n 3 3 : ℤ) * 20 = 11 * (n : ℤ) ^ 5 + 5 * (n : ℤ) ^ 3 + 4 * n)
  push_cast
  rw [M00, M11, m2, m3]
  push_cast
  ring

end OMA.P201815

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a201815.main := by
  ext m
  have hX : ((1 - X) ^ 6 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (-6 : ℚ) * X ^ 1 + C (15 : ℚ) * X ^ 2 + C (-20 : ℚ) * X ^ 3 + C (15 : ℚ) * X ^ 4 + C (-6 : ℚ) * X ^ 5 + C (1 : ℚ) * X ^ 6 := by
    simp only [map_neg, map_one, map_ofNat, map_natCast]; ring
  rw [hX]
  have hN : (393 + 1787 * X + 4882 * X ^ 2 + 1782 * X ^ 3 + 397 * X ^ 4 - X ^ 5 : PowerSeries ℚ) = X ^ 0 * C (393 : ℚ) + X ^ 1 * C (1787 : ℚ) + X ^ 2 * C (4882 : ℚ) + X ^ 3 * C (1782 : ℚ) + X ^ 4 * C (397 : ℚ) + X ^ 5 * C (-1 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hN]
  simp only [mul_add, map_add, coeff_mk, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow', coeff_X_pow,
    coeff_mul_C, coeff_X, Nat.zero_le, if_true, Nat.sub_zero]
  have t1 : (OMA.S_oeis_a201815.a 1 : ℚ) = 393 := by rw [OMA.P201815.closed]; norm_num
  have t2 : (OMA.S_oeis_a201815.a 2 : ℚ) = 4145 := by rw [OMA.P201815.closed]; norm_num
  have t3 : (OMA.S_oeis_a201815.a 3 : ℚ) = 23857 := by rw [OMA.P201815.closed]; norm_num
  have t4 : (OMA.S_oeis_a201815.a 4 : ℚ) = 90609 := by rw [OMA.P201815.closed]; norm_num
  have t5 : (OMA.S_oeis_a201815.a 5 : ℚ) = 263201 := by rw [OMA.P201815.closed]; norm_num
  have t6 : (OMA.S_oeis_a201815.a 6 : ℚ) = 637393 := by rw [OMA.P201815.closed]; norm_num
  have t7 : (OMA.S_oeis_a201815.a 7 : ℚ) = 1355145 := by rw [OMA.P201815.closed]; norm_num
  rcases Nat.lt_or_ge m 7 with hm | hm
  · interval_cases m <;> norm_num [t1, t2, t3, t4, t5, t6, t7]
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 7 := ⟨m - 7, by omega⟩
    simp only [if_pos (show 1 ≤ p + 7 by omega), if_pos (show 2 ≤ p + 7 by omega), if_pos (show 3 ≤ p + 7 by omega), if_pos (show 4 ≤ p + 7 by omega), if_pos (show 5 ≤ p + 7 by omega), if_pos (show 6 ≤ p + 7 by omega)]
    try simp only [if_neg (show ¬ (p + 7 = 0) by omega), if_neg (show ¬ (p + 7 = 1) by omega), if_neg (show ¬ (p + 7 = 2) by omega), if_neg (show ¬ (p + 7 = 3) by omega), if_neg (show ¬ (p + 7 = 4) by omega), if_neg (show ¬ (p + 7 = 5) by omega)]
    rw [show p + 7 - 1 = p + 6 by omega, show p + 7 - 2 = p + 5 by omega, show p + 7 - 3 = p + 4 by omega, show p + 7 - 4 = p + 3 by omega, show p + 7 - 5 = p + 2 by omega, show p + 7 - 6 = p + 1 by omega]
    rw [OMA.P201815.closed (p + 7 + 1), OMA.P201815.closed (p + 6 + 1), OMA.P201815.closed (p + 5 + 1), OMA.P201815.closed (p + 4 + 1), OMA.P201815.closed (p + 3 + 1), OMA.P201815.closed (p + 2 + 1), OMA.P201815.closed (p + 1 + 1)]
    push_cast
    ring
