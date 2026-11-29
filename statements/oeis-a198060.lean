import Mathlib

/-!
# OEIS A198060: meander array, Gauss congruences along its rows

Source: https://oeis.org/A198060
Credit: Sudharsan Rajendiran

A198060 is the array (read by antidiagonals) with, for `m, n >= 0`,
`A(m,n) = Sum_{k=0..n} Sum_{j=0..m} Sum_{i=0..m} (-1)^(j+i) C(i,j) C(n,k)^(m+1) (n+1)^j (k+1)^(-j)`.
Row `m = 0` is `2^n`, row 1 is A001700, row 2 is A197657, and so on.

Peter Bala (Apr 22 2022) conjectured:
1) the `m`-th row entries satisfy the Gauss congruences
   `T(m, n p^r - 1) = T(m, n p^(r-1) - 1) (mod p^r)` for primes `p >= 3` and positive integers
   `n` and `r`;
2) for `m` even, `T(m, p^r - 1) = 2^(p^r - 1) (mod p^2)` for primes `p >= 3` and positive
   integers `r`.
Here `T(m, n)` denotes the array entry `A(m, n)` (row `m`, column `n`); this is the reading under
which row 0 is `2^n`, as conjecture 2 requires, and it is confirmed numerically.

Bala's third conjecture (supercongruences mod `p^(3r)` for odd `m`) is printed in the entry with
the index `n*p*(r-1) - 1`, an evident misprint; it is not stated here (its cases `m = 3, 5` are the
conjectures of the row entries A198256 and A198258).

Conventions: `A` is defined over `ℚ` by exactly the triple sum above (its values are integers),
and each congruence is stated as divisibility of the difference in the integers,
`∃ z : ℤ, x - y = p^e z`. The indices `n p^r - 1` and `n p^(r-1) - 1` are natural numbers since
`n, r >= 1`.
-/

namespace OMA.S_oeis_a198060

/-- The array entry `A(m,n)` of A198060, defined over `ℚ` by the triple sum of the entry. -/
def A (m n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1),
    (-1 : ℚ) ^ (j + i) * (i.choose j : ℚ) * (n.choose k : ℚ) ^ (m + 1) *
      ((n : ℚ) + 1) ^ j / ((k : ℚ) + 1) ^ j

theorem main :
    (∀ m p n r : ℕ, p.Prime → 3 ≤ p → 1 ≤ n → 1 ≤ r →
      ∃ z : ℤ, A m (n * p ^ r - 1) - A m (n * p ^ (r - 1) - 1) = ((p : ℚ) ^ r) * (z : ℚ)) ∧
    (∀ m p r : ℕ, Even m → p.Prime → 3 ≤ p → 1 ≤ r →
      ∃ z : ℤ, A m (p ^ r - 1) - 2 ^ (p ^ r - 1) = ((p : ℚ) ^ 2) * (z : ℚ)) := by
  sorry

end OMA.S_oeis_a198060
