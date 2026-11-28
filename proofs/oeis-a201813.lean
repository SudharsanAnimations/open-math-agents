import OMAStatements.S_oeis_a201813
import Mathlib

/-! Proof for OEIS A201813: decomposition by sign pattern `σ : Fin 5 → SignType`. The arrays with a
given balanced pattern with `j` positive and `j` negative entries are in bijection with pairs of
`j`-tuples in `[1, n]` with equal sums; there are `1, 20, 30` balanced patterns for `j = 0, 1, 2`
(counted by the recursion `c(k+1,a,b) = c(k,a,b) + c(k,a-1,b) + c(k,a,b-1)`), and the pair counts are `1`, `n` and `(2n^3 + n)/3` (the last via
`∑_(a,c) (n - |a - c|)`). Hence `a(n) = 20n^3 + 30n + 1`, and the g.f. follows coefficientwise.
Credit: Sudharsan Rajendiran -/

namespace OMA.P201813
open Finset OMA.S_oeis_a201813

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



lemma decomp (n : ℕ) : A 5 n = 1 * M n 0 0 + 20 * M n 1 1 + 30 * M n 2 2 := by
  have h0 : (univ.filter (fun σ : Fin 5 → SignType => (Pp σ).card = (Pn σ).card ∧
    (Pp σ).card = 0)).card = 1 := by
    rw [show (univ.filter (fun σ : Fin 5 → SignType => (Pp σ).card = (Pn σ).card ∧ (Pp σ).card = 0)) =
      univ.filter (fun σ : Fin 5 → SignType => (Pp σ).card = 0 ∧ (Pn σ).card = 0) by
      apply filter_congr; intro σ _; omega, cntS_eq]; decide
  have h1 : (univ.filter (fun σ : Fin 5 → SignType => (Pp σ).card = (Pn σ).card ∧
    (Pp σ).card = 1)).card = 20 := by
    rw [show (univ.filter (fun σ : Fin 5 → SignType => (Pp σ).card = (Pn σ).card ∧ (Pp σ).card = 1)) =
      univ.filter (fun σ : Fin 5 → SignType => (Pp σ).card = 1 ∧ (Pn σ).card = 1) by
      apply filter_congr; intro σ _; omega, cntS_eq]; decide
  have h2 : (univ.filter (fun σ : Fin 5 → SignType => (Pp σ).card = (Pn σ).card ∧
    (Pp σ).card = 2)).card = 30 := by
    rw [show (univ.filter (fun σ : Fin 5 → SignType => (Pp σ).card = (Pn σ).card ∧ (Pp σ).card = 2)) =
      univ.filter (fun σ : Fin 5 → SignType => (Pp σ).card = 2 ∧ (Pn σ).card = 2) by
      apply filter_congr; intro σ _; omega, cntS_eq]; decide
  rw [group 5 n 3 (fun σ _ => by have := pos_add_neg_le σ; simp only [mem_filter] at *; omega)]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [h0, h1, h2]

lemma closed (n : ℕ) : (a n : ℚ) = (1 : ℚ) * (n : ℚ) ^ 0 + (30 : ℚ) * (n : ℚ) ^ 1 + (20 : ℚ) * (n : ℚ) ^ 3 := by
  have e : a n = A 5 n := rfl
  rw [e, decomp]
  have m2 : (M n 2 2 : ℚ) = (2 * (n : ℚ) ^ 3 + n) / 3 := by
    have := M22 n; rw [eq_div_iff (by norm_num)]; exact_mod_cast (by linarith : (M n 2 2 : ℤ) * 3 = 2 * (n : ℤ) ^ 3 + n)
  push_cast
  rw [M00, M11, m2]
  push_cast
  ring

end OMA.P201813

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a201813.main := by
  ext m
  have hX : ((1 - X) ^ 4 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (-4 : ℚ) * X ^ 1 + C (6 : ℚ) * X ^ 2 + C (-4 : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4 := by
    simp only [map_neg, map_one, map_ofNat, map_natCast]; ring
  rw [hX]
  have hN : (51 + 17 * X + 53 * X ^ 2 - X ^ 3 : PowerSeries ℚ) = X ^ 0 * C (51 : ℚ) + X ^ 1 * C (17 : ℚ) + X ^ 2 * C (53 : ℚ) + X ^ 3 * C (-1 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hN]
  simp only [mul_add, map_add, coeff_mk, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow', coeff_X_pow,
    coeff_mul_C, coeff_X, Nat.zero_le, if_true, Nat.sub_zero]
  have t1 : (OMA.S_oeis_a201813.a 1 : ℚ) = 51 := by rw [OMA.P201813.closed]; norm_num
  have t2 : (OMA.S_oeis_a201813.a 2 : ℚ) = 221 := by rw [OMA.P201813.closed]; norm_num
  have t3 : (OMA.S_oeis_a201813.a 3 : ℚ) = 631 := by rw [OMA.P201813.closed]; norm_num
  have t4 : (OMA.S_oeis_a201813.a 4 : ℚ) = 1401 := by rw [OMA.P201813.closed]; norm_num
  have t5 : (OMA.S_oeis_a201813.a 5 : ℚ) = 2651 := by rw [OMA.P201813.closed]; norm_num
  rcases Nat.lt_or_ge m 5 with hm | hm
  · interval_cases m <;> norm_num [t1, t2, t3, t4, t5]
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 5 := ⟨m - 5, by omega⟩
    simp only [if_pos (show 1 ≤ p + 5 by omega), if_pos (show 2 ≤ p + 5 by omega), if_pos (show 3 ≤ p + 5 by omega), if_pos (show 4 ≤ p + 5 by omega)]
    try simp only [if_neg (show ¬ (p + 5 = 0) by omega), if_neg (show ¬ (p + 5 = 1) by omega), if_neg (show ¬ (p + 5 = 2) by omega), if_neg (show ¬ (p + 5 = 3) by omega)]
    rw [show p + 5 - 1 = p + 4 by omega, show p + 5 - 2 = p + 3 by omega, show p + 5 - 3 = p + 2 by omega, show p + 5 - 4 = p + 1 by omega]
    rw [OMA.P201813.closed (p + 5 + 1), OMA.P201813.closed (p + 4 + 1), OMA.P201813.closed (p + 3 + 1), OMA.P201813.closed (p + 2 + 1), OMA.P201813.closed (p + 1 + 1)]
    push_cast
    ring
