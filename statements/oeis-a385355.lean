import Mathlib

/-!
# OEIS A385355: n X n matrices over GF(2) by nullity of A^n

Source: https://oeis.org/A385355
Credit: Sudharsan Rajendiran

T(n,k) is the number of `n X n` matrices `A` over GF(2) such that the dimension of the null space of
`A^n` is `k` (`n >= 0`, `0 <= k <= n`). The entry conjectures that, as `n -> oo`, the probability that the
nullity of such a random matrix equals `k` is
`Product_{i>=1} (1-1/2^i) * 2^binomial(k,2) / A005329(k)`, where `A005329(k) = Product_{i=1..k} (2^i - 1)`.

Reading: the entry writes `Product_{i>=1} (1-1/2^i * 2^binomial(k,2)/A005329(k))`; we read it as the
product `Product_{i>=1} (1 - 1/2^i)` times `2^binomial(k,2)/A005329(k)`. This is the reading under which
the limits sum to `1` over `k` and that matches the data (for `k = 0, 1` both readings agree).

Conventions: the probability is `T(n,k) / 2^(n^2)`; the null space of `A^n` is the kernel of
`Matrix.toLin' (A ^ n)`, and its dimension is `Module.finrank`. The infinite product is the `tprod`
`∏' i : ℕ, (1 - (1/2)^(i+1))` in `ℝ`.
-/

namespace OMA.S_oeis_a385355

/-- T(n,k): the number of `n X n` matrices over `ZMod 2` whose `n`-th power has nullity `k`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  {A : Matrix (Fin n) (Fin n) (ZMod 2) |
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A ^ n))) = k}.ncard

/-- A005329(k) = Product_{i=1..k} (2^i - 1). -/
def q2fact (k : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 k, (2 ^ i - 1)

theorem main :
    ∀ k : ℕ, Filter.Tendsto (fun n : ℕ => (T n k : ℝ) / (2 : ℝ) ^ (n ^ 2)) Filter.atTop
      (nhds ((∏' i : ℕ, (1 - (1 / 2 : ℝ) ^ (i + 1))) * (2 : ℝ) ^ (k.choose 2) / (q2fact k : ℝ))) := by
  sorry

end OMA.S_oeis_a385355
