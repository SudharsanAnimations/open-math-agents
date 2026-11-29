import Mathlib

/-!
# OEIS A189034: positions of 0 in the Wythoff-based zero-one sequence s

Source: https://oeis.org/A189034
Credit: Sudharsan Rajendiran

Let `p = A000201` be the lower Wythoff sequence `p(k) = floor(k * phi)` and `q = A001950` the
upper Wythoff sequence `q(k) = floor(k * phi^2)`, `phi = (1 + sqrt 5)/2`. The zero-one sequence `s`
is defined by `s(1) = 0`, `s(p(k)) = s(k)`, `s(q(k)) = 1 - s(k)` (`k ≥ 1`); A189034 lists the
positions of 0 in `s`. It is conjectured (Clark Kimberling, at A095076) that `s` is A095076, the
parity of the number of 1's in the Zeckendorf expansion; with the offsets of the two entries
(`s` starts at 1, A095076 at 0) this reads `s(n) = A095076(n - 1)` for `n ≥ 1`, which matches the
listed data.

Conventions: since `p` and `q` partition the positive integers (Beatty) and `p(k), q(k) > k` for
`k ≥ 2`, the defining equations determine `s` on `n ≥ 1` uniquely; we therefore state the conjecture
for every `s : ℕ → ℕ` satisfying them. The number of 1's in the Zeckendorf expansion of `m` is the
length of `Nat.zeckendorf m` (the list of Fibonacci indices used).
-/

namespace OMA.S_oeis_a189034

/-- The golden ratio. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- The lower Wythoff sequence `p(k) = floor(k * phi)`. -/
noncomputable def p (k : ℕ) : ℕ := ⌊(k : ℝ) * phi⌋₊

/-- The upper Wythoff sequence `q(k) = floor(k * phi^2)`. -/
noncomputable def q (k : ℕ) : ℕ := ⌊(k : ℝ) * phi ^ 2⌋₊

/-- A095076(m): the parity of the number of 1's in the Zeckendorf expansion of `m`. -/
def zeckParity (m : ℕ) : ℕ := (Nat.zeckendorf m).length % 2

/-- `s` satisfies the defining equations of the zero-one sequence. -/
def IsS (s : ℕ → ℕ) : Prop :=
  s 1 = 0 ∧ (∀ k : ℕ, 1 ≤ k → s (p k) = s k) ∧ (∀ k : ℕ, 1 ≤ k → s (q k) = 1 - s k)

theorem main : ∀ s : ℕ → ℕ, IsS s → ∀ n : ℕ, 1 ≤ n → s n = zeckParity (n - 1) := by
  sorry

end OMA.S_oeis_a189034
