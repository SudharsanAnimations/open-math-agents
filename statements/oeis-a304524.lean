import Mathlib

/-!
# OEIS A304524: record primes for the 3x+1 residue res(p)

Source: https://oeis.org/A304524
Credit: Sudharsan Rajendiran

For a number `n` whose 3x+1 trajectory reaches 1, let `D = A006666(n)` be the number of halving
steps and `U = A006667(n)` the number of tripling steps needed to reach 1; the residue is
`res(n) = 2^D / (n 3^U)`. A304524 lists the primes `p` for which `res(p)` sets a new record. The
entry conjectures that for all primes `p`, `res(p) < res(993) = 2^61/(3^32 * 993) = 1.253142...`.

Conventions: the 3x+1 map is `n ↦ n/2` for even `n` and `n ↦ 3n+1` for odd `n`; `k` is the
number of steps of the trajectory of `p` until it first reaches 1, and `D`, `U` count the even and
odd values among the first `k` iterates. The claim is stated for every prime whose trajectory
reaches 1 (the residue is only defined for those). We compute in `ℚ`.
-/

namespace OMA.S_oeis_a304524

/-- The 3x+1 map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The number of halving steps among the first `k` steps from `n`. -/
def halvings (n k : ℕ) : ℕ := ((Finset.range k).filter (fun i => T^[i] n % 2 = 0)).card

/-- The number of tripling steps among the first `k` steps from `n`. -/
def triplings (n k : ℕ) : ℕ := ((Finset.range k).filter (fun i => T^[i] n % 2 = 1)).card

/-- Conjecture: `res(p) < 2^61/(3^32 * 993)` for every prime `p` (whose trajectory reaches 1,
after exactly `k` steps). -/
theorem main :
    ∀ p k : ℕ, p.Prime → T^[k] p = 1 → (∀ j < k, T^[j] p ≠ 1) →
      (2 : ℚ) ^ halvings p k / ((p : ℚ) * 3 ^ triplings p k) < 2 ^ 61 / (3 ^ 32 * 993) := by
  sorry

end OMA.S_oeis_a304524
