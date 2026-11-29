import Mathlib

/-!
# OEIS A078798: total Manhattan displacement of self-avoiding walks on the square lattice

Source: https://oeis.org/A078798
Credit: Sudharsan Rajendiran

A078798(n) is the sum of the Manhattan distances `|i| + |j|` of the end points `(i, j)` over all
self-avoiding `n`-step walks on the square lattice starting at the origin with the first step
specified; A046661(n) is the number of these walks, so `a(n)/A046661(n)` is the mean Manhattan
displacement. The entry gives the conjectured asymptotic behavior: the limit as `n -> infinity`
of `a(n)/(A046661(n) n^(3/4))` is a constant.

Formalization (offset 1): a walk is `w : Fin n → Fin 4` (step directions east, north, west,
south), with the first step fixed to east; `pos w k` is the position after the first `k` steps,
and the walk is self-avoiding when `k ↦ pos w k` is injective on `0..n`. `cnt n` is A046661(n)
and `a n` is A078798(n) (both reproduce the listed terms). We read the conjectured asymptotic
behavior as: there is a constant `c > 0` with `a(n)/(A046661(n) n^(3/4)) → c` (a positive
constant, as an asymptotic law `mean displacement ≍ c n^(3/4)` requires).
-/

namespace OMA.S_oeis_a078798

/-- Unit steps: east, north, west, south. -/
def step : Fin 4 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- Position after the first `k` steps of the walk `w`. -/
def pos {n : ℕ} (w : Fin n → Fin 4) (k : ℕ) : ℤ × ℤ :=
  ∑ i : Fin n, if i.val < k then step (w i) else 0

open Classical in
/-- Self-avoiding `n`-step walks with first step east. -/
noncomputable def walks (n : ℕ) : Finset (Fin n → Fin 4) :=
  (Finset.univ.filter fun w : Fin n → Fin 4 => ∀ i : Fin n, i.val = 0 → w i = 0).filter
    fun w : Fin n → Fin 4 => ∀ k ∈ Finset.range (n + 1), ∀ l ∈ Finset.range (n + 1), pos w k = pos w l → k = l

/-- A046661(n): the number of such walks. -/
noncomputable def cnt (n : ℕ) : ℕ := (walks n).card

/-- A078798(n): the sum of the Manhattan distances of the end points of these walks. -/
noncomputable def a (n : ℕ) : ℕ := ∑ w ∈ walks n, ((pos w n).1.natAbs + (pos w n).2.natAbs)

theorem main : ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((cnt n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4)))
      Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a078798
