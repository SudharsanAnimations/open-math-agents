import Mathlib

/-!
# MathOverflow 325563: a curious q-identity

Source: https://mathoverflow.net/questions/325563
Credit: Sudharsan Rajendiran

Let `[x]_q = (1 - q^x)/(1 - q)` and let `A_n(x, q)` be the `n × n` matrix with entries
`q^(binom(i-j, 2)) * qbinom(i+j+x, i-j+1)` for `0 ≤ i, j ≤ n-1`. For `n+1 ≤ m ≤ 2n-1`, computer
experiments (stated in the question) suggest `A_n(-m, q) v_{n,m} = 0`, where `v_{n,m}` has entries
`q^((M-j)(M+5-3j)/2) [m]_q/[m-j]_q qbinom(m-j, j)` for even `m` and
`q^((M-j)(M+7-3j)/2) [m]_q/[m-j]_q qbinom(m-j, j)` for odd `m`, with `M = ⌊m/2⌋`.

Conventions: the identity is between rational functions of `q`; we state it for every real
`q > 0` with `q ≠ 1` (equivalent, since a rational function vanishing on infinitely many points
is zero). Powers of `q` are integer powers (`zpow`). `binom(x, 2) = x(x-1)/2` for every integer
`x`. The q-binomial with integer top `x` and integer bottom `k` is
`qbinom(x, k) = ∏_{t<k} (1 - q^(x-t))/(1 - q^(t+1))` for `k ≥ 0` and `0` for `k < 0`; for
`0 ≤ k ≤ x` this is the Gaussian binomial, and it is the standard extension to negative top.
The exponent `(M-j)(M+c-3j)` is always even, so the integer division by `2` is exact. These
conventions were checked numerically to satisfy the identity for `n ≤ 8`.
-/

namespace OMA.S_mo_325563

/-- The q-integer `[x]_q = (1 - q^x)/(1 - q)`. -/
noncomputable def qint (q : ℝ) (x : ℤ) : ℝ := (1 - q ^ x) / (1 - q)

/-- The q-binomial coefficient with integer top `x` and integer bottom `k` (zero if `k < 0`). -/
noncomputable def qbinom (q : ℝ) (x k : ℤ) : ℝ :=
  if k < 0 then 0 else
    ∏ t ∈ Finset.range k.toNat, (1 - q ^ (x - (t : ℤ))) / (1 - q ^ ((t : ℤ) + 1))

/-- `binom(x, 2) = x(x-1)/2` for an integer `x`. -/
def choose2 (x : ℤ) : ℤ := x * (x - 1) / 2

/-- The matrix `A_n(x, q)` with entries `q^(binom(i-j,2)) qbinom(i+j+x, i-j+1)`, `0 ≤ i, j ≤ n-1`. -/
noncomputable def A (q : ℝ) (n : ℕ) (x : ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => q ^ choose2 ((i : ℤ) - j) * qbinom q ((i : ℤ) + j + x) ((i : ℤ) - j + 1)

/-- The vector `v_{n,m}`: entry `j` is `q^((M-j)(M+c-3j)/2) [m]_q/[m-j]_q qbinom(m-j, j)` with
`M = ⌊m/2⌋`, `c = 5` for even `m` and `c = 7` for odd `m`. -/
noncomputable def v (q : ℝ) (n m : ℕ) : Fin n → ℝ :=
  fun j =>
    let M : ℤ := ((m / 2 : ℕ) : ℤ)
    let c : ℤ := if Even m then 5 else 7
    q ^ ((M - j) * (M + c - 3 * j) / 2) * qint q m / qint q ((m : ℤ) - j) *
      qbinom q ((m : ℤ) - j) j

theorem main :
    ∀ n m : ℕ, n + 1 ≤ m → m ≤ 2 * n - 1 → ∀ q : ℝ, 0 < q → q ≠ 1 →
      (A q n (-(m : ℤ))).mulVec (v q n m) = 0 := by
  sorry

end OMA.S_mo_325563
