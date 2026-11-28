import OMAStatements.S_oeis_a381005
import Mathlib

/-! Proof for OEIS A381005: with `W = 2^(2(n-1))` one has `a = 8W(2W+1)`, `b = (6W+1)(2W-1)`, `c = 20W^2 + 4W + 1`; the
Pythagorean identity is a polynomial identity, and each factor of `a` is coprime to each factor of
`b` by an explicit Bezout relation.
Credit: Sudharsan Rajendiran -/

theorem OMA.solution : type_of% @OMA.S_oeis_a381005.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold OMA.S_oeis_a381005.a OMA.S_oeis_a381005.b OMA.S_oeis_a381005.c
  set W := 2 ^ (2 * m) with hW
  have hW1 : 1 ≤ W := Nat.one_le_two_pow
  have e1 : 2 ^ (4 * (m + 1)) = 16 * W ^ 2 := by
    rw [hW, ← pow_mul, show 4 * (m + 1) = 2 * m * 2 + 4 by ring, pow_add]; ring
  have e2 : 2 ^ (2 * (m + 1) + 1) = 8 * W := by
    rw [hW, show 2 * (m + 1) + 1 = 2 * m + 3 by ring, pow_add]; ring
  have e3 : 2 ^ (4 * (m + 1) - 2) = 4 * W ^ 2 := by
    rw [hW, ← pow_mul, show 4 * (m + 1) - 2 = 2 * m * 2 + 2 by omega, pow_add]; ring
  have e4 : 2 ^ (2 * (m + 1)) = 4 * W := by
    rw [hW, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; ring
  rw [e1, e2, e3, e4]
  have hV : W ≤ W ^ 2 := by nlinarith
  have hb : (((16 * W ^ 2 - 4 * W ^ 2 - 4 * W - 1 : ℕ)) : ℤ) = (6 * W + 1) * (2 * W - 1) := by
    have h : 16 * W ^ 2 - 4 * W ^ 2 - 4 * W - 1 + 4 * W + 1 = 12 * W ^ 2 := by omega
    have h' : ((16 * W ^ 2 - 4 * W ^ 2 - 4 * W - 1 : ℕ) : ℤ) + 4 * W + 1 = 12 * W ^ 2 := by
      exact_mod_cast h
    linear_combination h'
  have ha : ((16 * W ^ 2 + 8 * W : ℕ) : ℤ) = 8 * W * (2 * W + 1) := by push_cast; ring
  have hc : ((16 * W ^ 2 + 4 * W ^ 2 + 4 * W + 1 : ℕ) : ℤ) = 20 * W ^ 2 + 4 * W + 1 := by
    push_cast; ring
  refine ⟨?_, ?_⟩
  · have : ((16 * W ^ 2 + 8 * W : ℕ) : ℤ) ^ 2 + ((16 * W ^ 2 - 4 * W ^ 2 - 4 * W - 1 : ℕ) : ℤ) ^ 2 =
        ((16 * W ^ 2 + 4 * W ^ 2 + 4 * W + 1 : ℕ) : ℤ) ^ 2 := by
      rw [ha, hb, hc]; ring
    exact_mod_cast this
  · have hcop : Nat.Coprime (16 * W ^ 2 + 8 * W) (16 * W ^ 2 - 4 * W ^ 2 - 4 * W - 1) := by
      rw [← Nat.isCoprime_iff_coprime, ha, hb]
      set w : ℤ := (W : ℤ)
      have c2a : IsCoprime (2 : ℤ) (6 * w + 1) := ⟨-(3 * w), 1, by ring⟩
      have c2b : IsCoprime (2 : ℤ) (2 * w - 1) := ⟨w, -1, by ring⟩
      have cwa : IsCoprime w (6 * w + 1) := ⟨-6, 1, by ring⟩
      have cwb : IsCoprime w (2 * w - 1) := ⟨2, -1, by ring⟩
      have cua : IsCoprime (2 * w + 1) (6 * w + 1) := ⟨1 - 3 * w, w, by ring⟩
      have cub : IsCoprime (2 * w + 1) (2 * w - 1) := ⟨1 - w, w, by ring⟩
      have c8 : ∀ z : ℤ, IsCoprime 2 z → IsCoprime 8 z := fun z h => by
        have := h.pow_left (m := 3); norm_num at this; exact this
      refine IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) ?_
      · exact (c8 _ c2a).mul_right (c8 _ c2b)
      · exact cwa.mul_right cwb
      · exact cua.mul_right cub
    rw [hcop, Nat.gcd_one_left]
