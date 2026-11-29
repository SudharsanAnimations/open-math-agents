import Mathlib

/-!
# OEIS A330221: a conjectured splitting criterion for class groups of exponent at most 2

Source: https://oeis.org/A330221
Credit: Sudharsan Rajendiran

For `d > 0` with `-d` a fundamental discriminant, let `K = ℚ(√-d)`. The entry (comment by
Jianing Song) notes that the class group of `O_K` has exponent `≤ 2` iff for all primes
`p < 2√d/π`, either (a) Kronecker(-d, p) is `0` or `-1`, or (b) Kronecker(-d, p) = 1 and
`4p^2 - d` is a square; and it conjectures that if the bound `2√d/π` is replaced by `√(d/4)`,
this criterion still gives exactly A003644 (the `d` whose class group has exponent `≤ 2`).
We state this conjecture: for every such `d`, the class group has exponent `≤ 2` iff every prime
`p < √(d/4)` satisfies (a) or (b).

Conventions:
* `-d` is a fundamental discriminant iff `d ≡ 3 (mod 4)` and `d` is squarefree, or `d = 4m` with
  `m ≡ 1, 2 (mod 4)` and `m` squarefree.
* The class group of `O_K` is identified, as usual, with the form class group of primitive
  positive definite binary quadratic forms `a x^2 + b x y + c y^2` with `b^2 - 4ac = -d` under
  proper (`SL₂(ℤ)`) equivalence; the inverse of the class of `(a, b, c)` is the class of
  `(a, -b, c)`. So the exponent is `≤ 2` iff every such form is properly equivalent to
  `(a, -b, c)`. Proper equivalence of `f` to `g` means `g(x, y) = f(p x + q y, r x + s y)` for
  some integers with `p s - q r = 1`, written out on coefficients.
* For a prime `p`, Kronecker(-d, p) = 1 iff `p ∤ d` and `-d` is a square modulo `4p`
  (for odd `p`: `-d` is a nonzero square mod `p`; for `p = 2`: `-d ≡ 1 (mod 8)`).
* These definitions reproduce all terms of A003644.
-/

namespace OMA.S_oeis_a330221

/-- `-d` is a fundamental discriminant. -/
def IsFundNeg (d : ℕ) : Prop :=
  (d % 4 = 3 ∧ Squarefree d) ∨ (d % 4 = 0 ∧ ((d / 4) % 4 = 1 ∨ (d / 4) % 4 = 2) ∧ Squarefree (d / 4))

/-- The form `(a, b, c)` is properly equivalent to `(a', b', c')`. -/
def ProperEquiv (a b c a' b' c' : ℤ) : Prop :=
  ∃ p q r s : ℤ, p * s - q * r = 1 ∧
    a' = a * p ^ 2 + b * p * r + c * r ^ 2 ∧
    b' = 2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s ∧
    c' = a * q ^ 2 + b * q * s + c * s ^ 2

/-- The form class group of discriminant `-d` has exponent at most `2`: every primitive positive
definite form of discriminant `-d` is properly equivalent to its inverse `(a, -b, c)`. -/
def ExpLeTwo (d : ℕ) : Prop :=
  ∀ a b c : ℤ, 0 < a → b ^ 2 - 4 * a * c = -(d : ℤ) →
    (∀ k : ℤ, k ∣ a → k ∣ b → k ∣ c → IsUnit k) → ProperEquiv a b c a (-b) c

/-- Kronecker(-d, p) = 1 for a prime `p`: `p ∤ d` and `-d` is a square modulo `4p`. -/
def KronOne (d p : ℕ) : Prop :=
  ¬ p ∣ d ∧ ∃ x : ℤ, (4 * (p : ℤ)) ∣ x ^ 2 + d

theorem main :
    ∀ d : ℕ, IsFundNeg d →
      (ExpLeTwo d ↔
        ∀ p : ℕ, p.Prime → (p : ℝ) < Real.sqrt ((d : ℝ) / 4) →
          (¬ KronOne d p ∨ (KronOne d p ∧ IsSquare (4 * (p : ℤ) ^ 2 - d)))) := by
  sorry

end OMA.S_oeis_a330221
