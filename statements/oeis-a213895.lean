import Mathlib

/-!
# OEIS A213895: fixed points of the minimal number of 6's making n*[n,6,...,6,n] = [x,...,x]

Source: https://oeis.org/A213895
Credit: Sudharsan Rajendiran

For `n ≥ 2` let `h(n)` be the least number `m ≥ 1` of 6's such that the simple continued
fraction of `n * [n, 6, ..., 6, n]` (with `m` copies of 6) has equal first and last
entries, i.e. is of the form `[x, ..., x]` (example from the entry: `7 * [7,6,6,6,6,6,6,6,7] = [50,7,2,1,4,4,4,1,2,7,50]`, so `h(7) = 7`).
A213895 lists the fixed points of `h`, the `n` with `h(n) = n`. The entry conjectures that these
are analogous to the primes A000057 for Fibonacci sequences, with the sequences satisfying
`f(n) = 6 f(n-1) + f(n-2)` (such as A005668, A015451, A179237) in place of Fibonacci sequences: a prime is in
the sequence if and only if it divides some term of every such sequence with arbitrary positive
integer values `f(1)`, `f(2)`. We state this for every prime `p`.

Conventions: the continued fraction of a positive rational `a / b` is the list of quotients of
the Euclidean algorithm (`cf a b`, the standard expansion whose last entry exceeds 1 unless it has
length one); `val l` evaluates a finite continued fraction; `h k n = 0` if no such `m` exists.
The sequences are `f : ℕ → ℕ` with `0 < f 1`, `0 < f 2` and the recurrence for all `n ≥ 3`.
-/

namespace OMA.S_oeis_a213895

/-- The simple continued fraction of `a / b`: the Euclidean-algorithm quotients. -/
def cf (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | b + 1 => (a / (b + 1)) :: cf (b + 1) (a % (b + 1))
termination_by b => b
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos b)

/-- The value of the finite continued fraction `[x0, x1, ..., xr]`. -/
def val : List ℕ → ℚ
  | [] => 0
  | [x] => x
  | x :: y :: t => x + 1 / val (y :: t)

/-- The continued fraction `[n, k, ..., k, n]` with `m` copies of `k`. -/
def block (k n m : ℕ) : List ℕ := n :: (List.replicate m k ++ [n])

/-- The continued fraction of `n * [n, k, ..., k, n]` (with `m` copies of `k`). -/
def prodCF (k n m : ℕ) : List ℕ :=
  ((n : ℚ) * val (block k n m)).num.natAbs |> fun a => cf a ((n : ℚ) * val (block k n m)).den

/-- `h(n)`: the least `m ≥ 1` such that the continued fraction of `n * [n, k, ..., k, n]` has
equal first and last entries. -/
noncomputable def h (k n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ (prodCF k n m).head? = (prodCF k n m).getLast?}

theorem main :
    ∀ p : ℕ, p.Prime →
      (h 6 p = p ↔
        ∀ f : ℕ → ℕ, 0 < f 1 → 0 < f 2 → (∀ n, 3 ≤ n → f n = 6 * f (n - 1) + f (n - 2)) →
          ∃ n, 1 ≤ n ∧ p ∣ f n) := by
  sorry

end OMA.S_oeis_a213895
