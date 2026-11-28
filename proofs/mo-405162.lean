import OMAStatements.S_mo_405162
import Mathlib

/-! Proof of MathOverflow 405162, following the accepted answer: over `ℝ` take `(0, -∛4)`;
over `ℚ_p`, Hensel's lemma gives `t ∈ ℤ_p`, `t ≠ 0`, with `t + p t² + p⁴ + 4 t⁴ = 0`, and then
`(p / t, 1 / t)` is a solution.
Credit: Sudharsan Rajendiran -/

namespace OMA.P405162
open Polynomial

theorem real_part : ∃ x y : ℝ, y ^ 3 + x * y + x ^ 4 + 4 = 0 := by
  refine ⟨0, -((4 : ℝ) ^ ((1 : ℝ) / 3)), ?_⟩
  have h : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have : (-((4 : ℝ) ^ ((1 : ℝ) / 3))) ^ 3 = -(((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
  rw [this, h]; ring

theorem padic_part (p : ℕ) [hp : Fact p.Prime] : ∃ x y : ℚ_[p], y ^ 3 + x * y + x ^ 4 + 4 = 0 := by
  -- g(T) = T + p T^2 + p^4 + 4 T^4
  set F : ℤ_[p][X] := X + C (p : ℤ_[p]) * X ^ 2 + C ((p : ℤ_[p]) ^ 4) + 4 * X ^ 4 with hF
  have hF0 : F.aeval (0 : ℤ_[p]) = (p : ℤ_[p]) ^ 4 := by simp [hF]
  have hF'0 : F.derivative.aeval (0 : ℤ_[p]) = 1 := by
    simp [hF, derivative_mul, derivative_pow, derivative_natCast]
  have hnorm : ‖F.aeval (0 : ℤ_[p])‖ < ‖F.derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
    rw [hF0, hF'0, norm_one, one_pow, norm_pow, PadicInt.norm_p]
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ h1
    calc ((p : ℝ)⁻¹) ^ 4 < 1 ^ 4 := by
          apply pow_lt_pow_left₀ this (by positivity) (by norm_num)
      _ = 1 := by norm_num
  obtain ⟨z, hz, -, -, -⟩ := hensels_lemma hnorm
  have hz' : z + (p : ℤ_[p]) * z ^ 2 + (p : ℤ_[p]) ^ 4 + 4 * z ^ 4 = 0 := by
    simpa [hF] using hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    have : (p : ℤ_[p]) ^ 4 = 0 := by simpa using hz'
    exact (pow_ne_zero 4 (by exact_mod_cast hp.out.ne_zero : (p : ℤ_[p]) ≠ 0)) this
  set t : ℚ_[p] := (z : ℚ_[p]) with ht
  have ht0 : t ≠ 0 := by simpa [ht] using hz0
  have htq : t + (p : ℚ_[p]) * t ^ 2 + (p : ℚ_[p]) ^ 4 + 4 * t ^ 4 = 0 := by
    have := congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) hz'
    push_cast at this
    have h4 : ((4 : ℤ_[p]) : ℚ_[p]) = 4 := by
      have := PadicInt.coe_natCast (p := p) 4
      simpa using this
    rw [h4] at this
    simpa [ht] using this
  refine ⟨(p : ℚ_[p]) / t, 1 / t, ?_⟩
  field_simp
  linear_combination htq

end OMA.P405162

theorem OMA.solution : type_of% @OMA.S_mo_405162.main := by
  refine ⟨OMA.P405162.real_part, fun p hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact OMA.P405162.padic_part p
