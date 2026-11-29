import Mathlib

/-!
# OEIS A335793: hare pop-stack sortable Cayley permutations

Source: https://oeis.org/A335793
Credit: Sudharsan Rajendiran

A335793(n) is the number of hare pop-stack sortable Cayley permutations of length `n`; by the
comment on the OEIS page (see G. Cerbai, Sorting Cayley permutations with pattern-avoiding machines,
arXiv:2003.02536), these are exactly the Cayley permutations avoiding the patterns `231`, `312` and
`2121`, and we use this characterization as the definition. Colin Barker conjectured (Jun 24 2020) the
g.f. `(1 - 4x + 4x^2 - 2x^3)/(1 - 5x + 6x^2 - 4x^3)` and the recurrence
`a(n) = 5a(n-1) - 6a(n-2) + 4a(n-3)` for `n > 3` (marked as correct on the OEIS page). We state both,
the g.f. as an identity of formal power series over `ℚ` with the denominator multiplied across.

Conventions: a Cayley permutation of length `n` is a word `w : Fin n → ℕ` with entries in `[1, n]`
such that every value between `1` and the largest entry occurs. Avoiding `231` means there are no
positions `i < j < k` with `w k < w i < w j`; avoiding `312` means no `i < j < k` with
`w j < w k < w i`; avoiding `2121` means no `i < j < k < l` with `w i = w k`, `w j = w l` and
`w j < w i`.
-/

namespace OMA.S_oeis_a335793

/-- `w` is a Cayley permutation: every value from `1` up to any entry occurs as an entry. -/
abbrev IsCayley {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, ∀ v ∈ Finset.Icc 1 (w i), ∃ j : Fin n, w j = v

/-- `w` avoids `231`: no positions `i < j < k` with `w k < w i < w j`. -/
abbrev Avoids231 {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ (w k < w i ∧ w i < w j)

/-- `w` avoids `312`: no positions `i < j < k` with `w j < w k < w i`. -/
abbrev Avoids312 {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ (w j < w k ∧ w k < w i)

/-- `w` avoids `2121`: no positions `i < j < k < l` with `w i = w k > w j = w l`. -/
abbrev Avoids2121 {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (w i = w k ∧ w j = w l ∧ w j < w i)

/-- A335793(n): the number of Cayley permutations of length `n` avoiding `231`, `312` and `2121`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (((((Fintype.piFinset fun _ : Fin n => Finset.Icc 1 n).filter (fun w => IsCayley w)).filter
    (fun w => Avoids231 w)).filter (fun w => Avoids312 w)).filter (fun w => Avoids2121 w)).card

open PowerSeries in
theorem main :
    ((PowerSeries.mk fun n => (a n : ℚ)) * (1 - 5 * X + 6 * X ^ 2 - 4 * X ^ 3) =
        1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3) ∧
      ∀ n : ℕ, 3 < n →
        (a n : ℤ) = 5 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) := by
  sorry

end OMA.S_oeis_a335793
