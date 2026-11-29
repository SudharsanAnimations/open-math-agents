import Mathlib

/-!
# OEIS A061303: chains of primes p, then the least prime 1 mod the previous one

Source: https://oeis.org/A061303
Credit: Sudharsan Rajendiran

For a prime `p`, let `s(p,0) = p` and let `s(p,n+1)` be the smallest prime `≡ 1 (mod s(p,n))`;
`S(p)` is the sequence `{s(p,n) : n = 0, 1, ...}`. A061303 lists the primes that start new chains.
The entry records the conjecture that for primes `p` and `q` the sequences `S(p)` and `S(q)` are
disjoint, unless one is contained in the other.

Conventions: `s p n` is defined for every natural `p` by recursion, the next term being the `sInf`
of the primes `q` with `q % s = 1` (nonempty for prime `s` by Dirichlet's theorem); the claim is
stated for primes `p, q` about the sets of values `Set.range (s p)` and `Set.range (s q)`.
-/

namespace OMA.S_oeis_a061303

/-- The chain `s(p,n)`: `s(p,0) = p`, `s(p,n+1)` the least prime congruent to `1` mod `s(p,n)`. -/
noncomputable def s (p : ℕ) : ℕ → ℕ
  | 0 => p
  | n + 1 => sInf {q : ℕ | q.Prime ∧ q % s p n = 1}

theorem main : ∀ p q : ℕ, p.Prime → q.Prime →
    Disjoint (Set.range (s p)) (Set.range (s q)) ∨
      Set.range (s p) ⊆ Set.range (s q) ∨ Set.range (s q) ⊆ Set.range (s p) := by
  sorry

end OMA.S_oeis_a061303
