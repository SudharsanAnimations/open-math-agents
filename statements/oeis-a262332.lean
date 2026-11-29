import Mathlib

/-!
# OEIS A262332: binary arrays with every row and column divisible by 3

Source: https://oeis.org/A262332
Credit: Sudharsan Rajendiran

A262332 is the table `T(n,k)` (n, k ≥ 1) of the number of `(n+1) × (k+1)` arrays over `{0, 1}`
in which every row and every column, read as a binary number with the top and left being the most
significant bits, is divisible by 3. Liang Kai conjectured (Oct 31 2025), from numerical analysis,
that the count is `c1^(mk) * c2^(m+k) * e^(o(m+k))` with `c1 = 2` and `c2 = 1/3`.

Reading chosen: `m` and `k` are the array dimensions (the count of `m × k` arrays is
`T(m-1, k-1)`). This is the reading under which `c2 = 1/3` matches the heuristic of `m + k`
independent divisibility conditions on `2^(mk)` arrays; with `m, k` the table indices the
exponent `mk` would not count the cells. The `o(m+k)` term is as `m` and `k` both tend to
infinity: for every `ε > 0` there is `M` such that for all `m, k ≥ M`,
`|log N(m,k) - (mk log 2 - (m+k) log 3)| ≤ ε (m+k)`, where `N(m,k)` is the number of `m × k`
arrays.

Conventions: an array is `f : Fin m → Fin k → Fin 2`; row `i` read as a binary number is
`Σ_j f i j * 2^(k-1-j)` and column `j` is `Σ_i f i j * 2^(m-1-i)`.
-/

namespace OMA.S_oeis_a262332

/-- The number of `m × k` arrays over `{0,1}` whose rows and columns, read in binary with top
and left most significant, are all divisible by 3 (so `T(n,k) = N (n+1) (k+1)`). -/
def N (m k : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin m → Fin k → Fin 2 =>
    (∀ i : Fin m, 3 ∣ ∑ j : Fin k, (f i j : ℕ) * 2 ^ (k - 1 - (j : ℕ))) ∧
      ∀ j : Fin k, 3 ∣ ∑ i : Fin m, (f i j : ℕ) * 2 ^ (m - 1 - (i : ℕ)))).card

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m k : ℕ, M ≤ m → M ≤ k →
      |Real.log (N m k) - ((m * k : ℝ) * Real.log 2 - ((m : ℝ) + k) * Real.log 3)| ≤
        ε * ((m : ℝ) + k) := by
  sorry

end OMA.S_oeis_a262332
