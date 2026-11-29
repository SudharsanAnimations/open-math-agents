import Mathlib

/-!
# OEIS A145878: permutations of [n] by number of strong fixed points

Source: https://oeis.org/A145878
Credit: Sudharsan Rajendiran

A145878 is the triangle `T(n,k)` (`0 ≤ k ≤ n`, offset 0) giving the number of permutations of
`[n]` having `k` strong fixed points, where `j` is a strong fixed point (splitter) of `p` if
`p(i) < j` for `i < j` and `p(i) > j` for `i > j`. Daniel A. McGinnis (Oct 2018) conjectured:
* `T(n,k) = Sum_{i=1..n-k+1} T(n-i,k-1) T(i-1,0)` (for `1 ≤ k ≤ n`);
* `T(3+k,k) = 3k+3`, `T(4+k,k) = (k+1)(k+28)/2`, `T(5+k,k) = (k+1)(3k+77)`,
  `T(6+k,k) = (k+1)(k^2+110k+2982)/6`, `T(7+k,k) = (k+1)(3k^2+235k+7352)/2` (for `k ≥ 0`).
We state all of them as a conjunction, clearing the denominators `2` and `6`.

Conventions: permutations of `[n]` are `Equiv.Perm (Fin n)` (positions and values shifted down by
one, which does not change the notion); `j` is a strong fixed point of `σ` if `σ i < j` for all
`i < j` and `j < σ i` for all `i > j`. Checked against the data (brute force for `n ≤ 8`) and, via
the g.f. `1/(1 - (I(x) - x + y x))` of the entry, for `n ≤ 22`.
-/

namespace OMA.S_oeis_a145878

/-- `j` is a strong fixed point of `σ`. -/
abbrev IsStrong {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  (∀ i : Fin n, i < j → σ i < j) ∧ (∀ i : Fin n, j < i → j < σ i)

/-- The number of strong fixed points of `σ`. -/
def strong {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun j => IsStrong σ j).card

/-- A145878: `T n k`, the number of permutations of `[n]` with exactly `k` strong fixed points. -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => strong σ = k).card

/-- Conjectures of D. A. McGinnis: the convolution recurrence and five closed forms. -/
theorem main :
    (∀ n k : ℕ, 1 ≤ k → k ≤ n →
      T n k = ∑ i ∈ Finset.Icc 1 (n - k + 1), T (n - i) (k - 1) * T (i - 1) 0) ∧
    (∀ k : ℕ, T (3 + k) k = 3 * k + 3) ∧
    (∀ k : ℕ, 2 * T (4 + k) k = (k + 1) * (k + 28)) ∧
    (∀ k : ℕ, T (5 + k) k = (k + 1) * (3 * k + 77)) ∧
    (∀ k : ℕ, 6 * T (6 + k) k = (k + 1) * (k ^ 2 + 110 * k + 2982)) ∧
    (∀ k : ℕ, 2 * T (7 + k) k = (k + 1) * (3 * k ^ 2 + 235 * k + 7352)) := by
  sorry

end OMA.S_oeis_a145878
