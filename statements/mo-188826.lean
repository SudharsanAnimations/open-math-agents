import Mathlib

/-!
# MO 188826: odd prime divisors of p - 1 as high-degree residues modulo p

Source: https://mathoverflow.net/questions/188826
Credit: Sudharsan Rajendiran

Let `p = 2n(n+1) + 1` be prime, `n` a positive integer. The question asks whether every odd prime
divisor `q` of `p - 1` can be a residue of degree `2(n+1)` modulo `p`, i.e. whether one can have
`q^n ≡ 1 (mod p)` for every odd prime `q ∣ p - 1`. This is described as heuristically extremely
unlikely, and a computer search found no such primes for `1 < n ≤ 10^7` (`n = 1`, `p = 5`, is a
trivial exception since `p - 1 = 4` has no odd prime divisor). We state the expected negative
answer: for every `n > 1` with `p = 2n(n+1) + 1` prime, some odd prime `q ∣ p - 1` has
`q^n ≢ 1 (mod p)`.
-/

namespace OMA.S_mo_188826

theorem main :
    ∀ n : ℕ, 1 < n → (2 * n * (n + 1) + 1).Prime →
      ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ 2 * n * (n + 1) ∧
        ¬ q ^ n ≡ 1 [MOD 2 * n * (n + 1) + 1] := by
  sorry

end OMA.S_mo_188826
