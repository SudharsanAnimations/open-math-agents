import OMAStatements.S_mo_211107
import Mathlib

/-! Proof for MathOverflow 211107: a subset `C` of `Fin m × Fin k` is the same as the family of its
fibres `C_i = {b | (i, b) ∈ C}`, with `|C| = Σ |C_i|` and `|T_i ∩ C| = |C_i|`. Hence the generating
polynomial `Σ_C [max_i |T_i ∩ C| ≤ j] X^|C|` equals `∏_i Σ_{s ⊆ Fin k, |s| ≤ j} X^|s|`, and each
factor is `Σ_{i ≤ j} C(k, i) X^i` by grouping subsets by size. Taking the coefficient of `X^k`
gives `N(m, k, j)`. For `j ≥ 1`, the subsets with maximum `≤ j` split into those with maximum
exactly `j` and those with maximum `≤ j - 1`, giving `n = N(j) - N(j - 1)`.
Credit: Sudharsan Rajendiran -/

namespace OMA.P_mo211107
open Finset Polynomial OMA.S_mo_211107

/-- The fibre of `C` over `i`. -/
def fib {m k : ℕ} (C : Finset (Fin m × Fin k)) (i : Fin m) : Finset (Fin k) :=
  univ.filter fun b => (i, b) ∈ C

/-- Subsets of the product correspond to families of fibres. -/
def fibEquiv (m k : ℕ) : (Fin m → Finset (Fin k)) ≃ Finset (Fin m × Fin k) where
  toFun f := univ.filter fun p => p.2 ∈ f p.1
  invFun C := fib C
  left_inv f := by
    funext i; ext b; simp [fib]
  right_inv C := by
    ext p; simp [fib]

lemma card_block_inter {m k : ℕ} (C : Finset (Fin m × Fin k)) (i : Fin m) :
    (block m k i ∩ C).card = (fib C i).card := by
  have : block m k i ∩ C = (fib C i).map ⟨fun b => (i, b), fun a b h => by simpa using h⟩ := by
    ext ⟨a, b⟩
    simp only [block, mem_inter, mem_product, mem_singleton, mem_univ, and_true, mem_map,
      fib, mem_filter, true_and]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨b, h, rfl⟩
    · rintro ⟨c, h, hc⟩
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨rfl, h⟩
  rw [this, card_map]

lemma card_fibEquiv {m k : ℕ} (f : Fin m → Finset (Fin k)) :
    (fibEquiv m k f).card = ∑ i, (f i).card := by
  simp only [fibEquiv, Equiv.coe_fn_mk]
  rw [card_filter, Fintype.sum_prod_type]
  simp

lemma fib_fibEquiv {m k : ℕ} (f : Fin m → Finset (Fin k)) (i : Fin m) :
    fib (fibEquiv m k f) i = f i := by
  have := (fibEquiv m k).left_inv f
  exact congrFun this i

lemma maxMeet_le {m k : ℕ} (C : Finset (Fin m × Fin k)) (j : ℕ) :
    maxMeet m k C ≤ j ↔ ∀ i, (fib C i).card ≤ j := by
  simp [maxMeet, Finset.sup_le_iff, card_block_inter]

lemma factor_eq (k j : ℕ) :
    (∑ s : Finset (Fin k), if s.card ≤ j then (X : ℕ[X]) ^ s.card else 0) = blockPoly k j := by
  have h1 := Finset.sum_powerset_apply_card (α := ℕ[X])
    (f := fun n => if n ≤ j then (X : ℕ[X]) ^ n else 0) (x := (univ : Finset (Fin k)))
  rw [powerset_univ] at h1
  rw [h1, blockPoly, card_univ, Fintype.card_fin]
  set g : ℕ → ℕ[X] := fun i => if i ≤ j then C (k.choose i) * X ^ i else 0 with hg
  have hA : (∑ i ∈ range (k + 1), k.choose i • (if i ≤ j then (X : ℕ[X]) ^ i else 0)) =
      ∑ i ∈ range (k + j + 1), g i := by
    have hs : range (k + 1) ⊆ range (k + j + 1) := by
      intro x hx; simp only [mem_range] at hx ⊢; omega
    have hz : ∀ x ∈ range (k + j + 1), x ∉ range (k + 1) → g x = 0 := by
      intro x _ hx'
      simp only [mem_range] at hx'
      simp [hg, Nat.choose_eq_zero_of_lt (show k < x by omega)]
    rw [← Finset.sum_subset hs hz]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hg]
    split_ifs <;> simp [nsmul_eq_mul]
  have hB : (∑ i ∈ range (j + 1), C (k.choose i) * (X : ℕ[X]) ^ i) =
      ∑ i ∈ range (k + j + 1), g i := by
    have hs : range (j + 1) ⊆ range (k + j + 1) := by
      intro x hx; simp only [mem_range] at hx ⊢; omega
    have hz : ∀ x ∈ range (k + j + 1), x ∉ range (j + 1) → g x = 0 := by
      intro x _ hx'
      simp only [mem_range] at hx'
      simp [hg, show ¬ x ≤ j by omega]
    rw [← Finset.sum_subset hs hz]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [mem_range] at hi
    simp [hg, show i ≤ j by omega]
  rw [hA, hB]

lemma genfun_eq (m k j : ℕ) :
    (∑ C : Finset (Fin m × Fin k), if maxMeet m k C ≤ j then (X : ℕ[X]) ^ C.card else 0) =
      blockPoly k j ^ m := by
  rw [← Fintype.sum_equiv (fibEquiv m k) (fun f => ∏ i, if (f i).card ≤ j then
      (X : ℕ[X]) ^ (f i).card else 0)]
  · rw [← factor_eq, ← Fin.prod_const, Fintype.prod_sum]
  · intro f
    rw [Finset.prod_ite_zero]
    have hiff : (∀ i ∈ univ, (f i).card ≤ j) ↔ maxMeet m k (fibEquiv m k f) ≤ j := by
      simp [maxMeet_le, fib_fibEquiv]
    by_cases h : ∀ i ∈ univ, (f i).card ≤ j
    · rw [if_pos h, if_pos (hiff.1 h), card_fibEquiv, Finset.prod_pow_eq_pow_sum]
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

lemma bigN_eq (m k j : ℕ) : bigN m k j = ((blockPoly k j) ^ m).coeff k := by
  rw [← genfun_eq, finsetSum_coeff, bigN, powersetCard_eq_filter, powerset_univ, filter_filter,
    card_filter]
  apply Finset.sum_congr rfl
  intro C _
  rw [apply_ite (fun p : ℕ[X] => p.coeff k), coeff_X_pow, coeff_zero]
  by_cases h1 : C.card = k <;> by_cases h2 : maxMeet m k C ≤ j <;> simp [h1, h2] <;> omega

lemma smallN_add (m k j : ℕ) (hj : 1 ≤ j) : smallN m k j + bigN m k (j - 1) = bigN m k j := by
  have h := card_filter_add_card_filter_not
    (s := (powersetCard k (univ : Finset (Fin m × Fin k))).filter fun C => maxMeet m k C ≤ j)
    (fun C => maxMeet m k C = j)
  rw [filter_filter, filter_filter] at h
  rw [smallN, bigN, bigN, ← h]
  congr 1
  · congr 1; ext C; simp only [mem_filter]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.le, h2⟩
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
  · congr 1; ext C; simp only [mem_filter]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega⟩

end OMA.P_mo211107

theorem OMA.solution : type_of% @OMA.S_mo_211107.main := by
  intro m k j
  refine ⟨OMA.P_mo211107.bigN_eq m k j, fun hj => ?_⟩
  have := OMA.P_mo211107.smallN_add m k j hj
  omega
