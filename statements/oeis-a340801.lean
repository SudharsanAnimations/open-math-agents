import Mathlib

/-!
# OEIS A340801: a map sending odd primes p to p^2 - 2, even n to n/2, other n to n - 1

Source: https://oeis.org/A340801
Credit: Sudharsan Rajendiran

A340801(n) = f(n), where f(n) = n^2 - 2 if n is an odd prime, f(n) = n/2 if n is even, and
f(n) = n - 1 otherwise (offset 1). The OEIS entry states two conjectures:
Conjecture 1: iterating f on an integer n > 1 never repeats a value, f^i(n) ≠ f^j(n) for i ≠ j.
Conjecture 2: every integer n ≥ 1 eventually reaches 1 under iteration of f.

Conventions: we define f on all of ℕ (so f 0 = 0 and f 1 = 0, matching a(1) = 0). Since 0 is a
fixed point reached right after 1, Conjecture 1 taken literally would contradict Conjecture 2; we
state it for the iterates that are nonzero, i.e. for the part of the orbit up to and including 1:
for n > 1 and i < j, if f^[j] n ≠ 0 then f^[i] n ≠ f^[j] n. Conjecture 2 is stated for all n ≥ 1.
-/

namespace OMA.S_oeis_a340801

/-- The map of A340801: n^2 - 2 for odd primes, n/2 for even n, n - 1 otherwise. -/
def f (n : ℕ) : ℕ :=
  if n.Prime ∧ n ≠ 2 then n ^ 2 - 2 else if Even n then n / 2 else n - 1

theorem main :
    (∀ n : ℕ, 1 < n → ∀ i j : ℕ, i < j → f^[j] n ≠ 0 → f^[i] n ≠ f^[j] n) ∧
      (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, f^[k] n = 1) := by
  sorry

end OMA.S_oeis_a340801
