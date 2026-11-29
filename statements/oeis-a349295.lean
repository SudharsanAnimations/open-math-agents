import Mathlib

/-!
# OEIS A349295: integer edge-length 6-tuples of tetrahedra

Source: https://oeis.org/A349295
Credit: Sudharsan Rajendiran

A349295(n) (offset 0) is the number of ordered 6-tuples `(a_1, ..., a_6)` with all terms in
`{1, ..., n}` such that there is a tetrahedron `ABCD` with these edge lengths, where `a_1, a_2, a_3`
form a face and `a_1, a_2, a_3` are opposite to `a_4, a_5, a_6` respectively. The entry
conjectures that `a(n)/n^6` decreases with `n` and tends to a limit `0.10292439 ± 0.00000024`
(a Monte Carlo estimate at the 95% level). We state: `a(n)/n^6` is strictly decreasing for
`n ≥ 1` (`a(0) = 0` is excluded since `0/0` is meaningless), and it converges to a limit `L` with
`|L - 0.10292439| ≤ 0.00000024`.

Conventions: a tetrahedron is four affinely independent points `A, B, C, D` in Euclidean
3-space, with `BC = a_1`, `CA = a_2`, `AB = a_3` (face `ABC`) and opposite edges `AD = a_4`,
`BD = a_5`, `CD = a_6`. Indices `a_1, ..., a_6` are `t 0, ..., t 5`.
-/

namespace OMA.S_oeis_a349295

/-- The 6-tuple `t` is the edge-length tuple of a (nondegenerate) tetrahedron. -/
def IsTetra (t : Fin 6 → ℕ) : Prop :=
  ∃ A B C D : EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ ![A, B, C, D] ∧
    dist B C = t 0 ∧ dist C A = t 1 ∧ dist A B = t 2 ∧
    dist A D = t 3 ∧ dist B D = t 4 ∧ dist C D = t 5

/-- A349295(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : Fin 6 → ℕ | (∀ i, 1 ≤ t i ∧ t i ≤ n) ∧ IsTetra t}

/-- The ratio `a(n) / n^6`. -/
noncomputable def r (n : ℕ) : ℝ := (a n : ℝ) / (n : ℝ) ^ 6

theorem main :
    (∀ n : ℕ, 1 ≤ n → r (n + 1) < r n) ∧
      ∃ L : ℝ, Filter.Tendsto r Filter.atTop (nhds L) ∧
        |L - 10292439 / 10 ^ 8| ≤ 24 / 10 ^ 8 := by
  sorry

end OMA.S_oeis_a349295
