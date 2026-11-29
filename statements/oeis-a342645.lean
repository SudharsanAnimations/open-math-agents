import Mathlib

/-!
# OEIS A342645: n! times the coefficients of the polynomial counting permutations by major index

Source: https://oeis.org/A342645
Credit: Sudharsan Rajendiran

For fixed `n`, the number of permutations of `x` letters with major index `n` (the `n`-th column of
A008302) eventually agrees with a polynomial in `x`; A342645 (offset 0) is the triangle with
`T(n, k) = n!` times the coefficient of `x^k` in that polynomial, `0 ≤ k ≤ n`. The entry lists
the conjectures
`T(n, n) = 1`, `T(n, n-1) = (-3n + n^2)/2`, `T(n, n-2) = (-2n + 21n^2 - 22n^3 + 3n^4)/24`,
`T(n, n-3) = (96n - 134n^2 + 13n^3 + 37n^4 - 13n^5 + n^6)/48`.
We state these four, each for every `n` for which `T(n, n - m)` is an entry of the triangle
(`n ≥ m`), over `ℚ`. The entry also has a general conjecture (for each `m`, `T(n, n-m)` is a
polynomial in `n` of degree `2m` with leading coefficient `|A290030(m)/A053657(m+1)|`); it refers to
two further sequences and is not included here.

Conventions: the major index of `σ : Equiv.Perm (Fin x)` is the sum of the positions `i + 1`
(1-based) of the descents `σ(i) > σ(i+1)`. The polynomial is any `P : ℚ[X]` that agrees with the
count for all sufficiently large `x` (such a `P` is unique); the claims are stated for every such `P`.
-/

namespace OMA.S_oeis_a342645

/-- The major index of a permutation of `Fin x`: the sum of the 1-based descent positions. -/
def maj {x : ℕ} (σ : Equiv.Perm (Fin x)) : ℕ :=
  ∑ i : Fin x, if h : (i : ℕ) + 1 < x then (if σ ⟨i + 1, h⟩ < σ i then (i : ℕ) + 1 else 0) else 0

/-- The number of permutations of `x` letters with major index `n` (A008302). -/
def count (x n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin x) => maj σ = n)).card

/-- `P` is the polynomial describing the number of permutations of `x` letters with major index
`n`: it agrees with the count for all sufficiently large `x`. -/
def Describes (n : ℕ) (P : Polynomial ℚ) : Prop :=
  ∃ N : ℕ, ∀ x : ℕ, N ≤ x → P.eval (x : ℚ) = count x n

theorem main :
    ∀ (n : ℕ) (P : Polynomial ℚ), Describes n P →
      (n.factorial : ℚ) * P.coeff n = 1 ∧
      (1 ≤ n → (n.factorial : ℚ) * P.coeff (n - 1) = (-3 * (n : ℚ) + (n : ℚ) ^ 2) / 2) ∧
      (2 ≤ n → (n.factorial : ℚ) * P.coeff (n - 2) =
        (-2 * (n : ℚ) + 21 * (n : ℚ) ^ 2 - 22 * (n : ℚ) ^ 3 + 3 * (n : ℚ) ^ 4) / 24) ∧
      (3 ≤ n → (n.factorial : ℚ) * P.coeff (n - 3) =
        (96 * (n : ℚ) - 134 * (n : ℚ) ^ 2 + 13 * (n : ℚ) ^ 3 + 37 * (n : ℚ) ^ 4 -
          13 * (n : ℚ) ^ 5 + (n : ℚ) ^ 6) / 48) := by
  sorry

end OMA.S_oeis_a342645
