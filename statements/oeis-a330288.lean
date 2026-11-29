import Mathlib

/-!
# OEIS A330288: merging smallest odd and smallest even elements

Source: https://oeis.org/A330288
Credit: Sudharsan Rajendiran

A330288(n) (offset 1): start with the list of numbers from `1` to `n`. As long as the list has odd
and even elements, append to the list the sum of the smallest odd and smallest even elements, taken
with multiplicity, and delete these terms from the list. `a(n)` is the largest element in the final
list. Jon E. Schoenfield conjectured (Dec 28 2019) that `a(4) = 10` is the only even term.

Conventions: the list is a multiset `M` of natural numbers. One step, applied when `M` has both an
odd and an even element, with `o` the smallest odd and `e` the smallest even element of `M`,
removes all copies of `o` and of `e` and inserts the single element `o * count o + e * count e`;
when `M` lacks odd or even elements the step does nothing. Each effective step lowers the size of
`M` by at least one, so after `n` steps starting from `{1, ..., n}` the process has terminated.
-/

namespace OMA.S_oeis_a330288

open Classical in
/-- One step of the procedure (the identity once there are no odd or no even elements). -/
noncomputable def step (M : Multiset ℕ) : Multiset ℕ :=
  if (∃ x ∈ M, Odd x) ∧ (∃ x ∈ M, Even x) then
    M.filter (fun x => x ≠ sInf {y | y ∈ M ∧ Odd y} ∧ x ≠ sInf {y | y ∈ M ∧ Even y}) +
      {sInf {y | y ∈ M ∧ Odd y} * M.count (sInf {y | y ∈ M ∧ Odd y}) +
        sInf {y | y ∈ M ∧ Even y} * M.count (sInf {y | y ∈ M ∧ Even y})}
  else M

/-- The final list obtained from `{1, ..., n}`. -/
noncomputable def final (n : ℕ) : Multiset ℕ := step^[n] (Finset.Icc 1 n).val

/-- A330288(n): the largest element of the final list. -/
noncomputable def a (n : ℕ) : ℕ := (final n).sup

theorem main : ∀ n : ℕ, 1 ≤ n → (Even (a n) ↔ n = 4) := by
  sorry

end OMA.S_oeis_a330288
