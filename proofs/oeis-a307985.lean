import OMAStatements.S_oeis_a307985
import Mathlib

/-! Proof for OEIS A307985: perimeter and ordering give `2b < n < 4b`, so `b ∣ n` forces `n = 3b`; writing
`a = b - t`, `c = b + t` with `2t < b` gives `a(3m) = ⌊(m+1)/2⌋` and `a(n) = 0` for `3 ∤ n`;
the recurrence follows.
Credit: Sudharsan Rajendiran -/

namespace OMA.P307985
open OMA.S_oeis_a307985

lemma eq_three_mul {n x y z : ℕ} (hx : 1 ≤ x) (hs : x + y + z = n) (hxy : x ≤ y) (hyz : y ≤ z)
    (ht : z < x + y) (hd : y ∣ n) : n = 3 * y := by
  obtain ⟨q, rfl⟩ := hd
  have hy : 0 < y := by omega
  have h1 : y * 2 < y * q := by omega
  have h2 : y * q < y * 4 := by omega
  have := Nat.lt_of_mul_lt_mul_left h1
  have := Nat.lt_of_mul_lt_mul_left h2
  have : q = 3 := by omega
  subst this; ring

lemma closed (n : ℕ) : a n = if n % 3 = 0 then (n / 3 + 1) / 2 else 0 := by
  unfold a
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    have : triangles (3 * m) =
        (Finset.range ((m + 1) / 2)).image (fun t => (m - t, m, m + t)) := by
      ext ⟨x, y, z⟩
      simp only [triangles, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hx1, -⟩, -, -⟩, hs, hxy, hyz, ht, hd⟩
        have := eq_three_mul hx1 hs hxy hyz ht hd
        exact ⟨z - m, by omega, by omega, by omega, by omega⟩
      · rintro ⟨t, htm, rfl, rfl, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
          by omega, by omega, by omega, by omega, Dvd.intro_left 3 rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun s t hst => by
      simp only [Prod.mk.injEq] at hst; omega), Finset.card_range]
    congr 2; omega
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨x, y, z⟩ hp
    simp only [triangles, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨hx1, -⟩, -, -⟩, hs, hxy, hyz, ht, hd⟩ := hp
    have := eq_three_mul hx1 hs hxy hyz ht hd
    omega

end OMA.P307985

theorem OMA.solution : type_of% @OMA.S_oeis_a307985.main := by
  intro n hn
  simp only [OMA.P307985.closed]
  have h3 : (n - 3) % 3 = n % 3 ∧ (n - 6) % 3 = n % 3 ∧ (n - 9) % 3 = n % 3 := by omega
  rw [h3.1, h3.2.1, h3.2.2]
  split_ifs with h
  · have e : (n / 3 + 1) / 2 + ((n - 9) / 3 + 1) / 2 = ((n - 3) / 3 + 1) / 2 + ((n - 6) / 3 + 1) / 2 := by
      omega
    have e' : (((n / 3 + 1) / 2 : ℕ) : ℤ) + (((n - 9) / 3 + 1) / 2 : ℕ) =
        (((n - 3) / 3 + 1) / 2 : ℕ) + (((n - 6) / 3 + 1) / 2 : ℕ) := by exact_mod_cast e
    linarith
  · simp
