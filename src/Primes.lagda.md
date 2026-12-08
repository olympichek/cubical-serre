# A prime above any bound

For each $n$, Euclid’s argument gives a prime divisor of ${n!+1}$ larger than $n$. The result `primeAbove` returns the prime together with proofs of primality and of the bound. Here `IsPrime` says that ${p>1}$ and that no integer strictly between $1$ and $p$ divides $p$.

```agda
module Primes where

open import Cubical.Foundations.Prelude
import Cubical.Data.Empty as ⊥
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Divisibility
open import Cubical.Data.Nat.GCD using (dec∣; isGCD)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (module Minimal; <→<ᵗ)
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (¬_; Dec×)

IsPrime : ℕ → Type₀
IsPrime p = (1 < p) × ((d : ℕ) → 1 < d → d < p → ¬ (d ∣ p))
```

If ${0<a<p}$, every common divisor of $a$ and $p$ is $1$. Indeed, a divisor of a positive number is positive and at most that number. Thus a common divisor greater than $1$ would be a divisor of $p$ strictly between $1$ and $p$. This gives the greatest common divisor in the form needed for Bézout’s identity.

```agda
coprime-below-prime : {a p : ℕ} → IsPrime p → 0 < a → a < p → isGCD a p 1
coprime-below-prime {a} {p} prime positive below =
  (∣-oneˡ a , ∣-oneˡ p) , common-divisor
  where
  common-divisor : (d : ℕ) → (d ∣ a) × (d ∣ p) → d ∣ 1
  common-divisor zero (d∣a , _) = ⊥.rec (<→≢ positive (∣-zeroˡ d∣a))
  common-divisor (suc zero) _ = ∣-oneˡ 1
  common-divisor d@(suc (suc k)) (d∣a , d∣p) =
    ⊥.rec (snd prime d (suc-≤-suc zero-<suc)
            (≤<-trans (m∣n→m≤n (λ a≡0 → <→≢ positive (sym a≡0)) d∣a) below) d∣p)
```

Every positive ${d\le n}$ divides $n!$. In the induction step, either $d$ divides the previous factorial or $d$ is the new factor itself.

```agda
private
  factorial-positive : (n : ℕ) → 0 < (n !)
  factorial-positive zero = <-suc
  factorial-positive (suc n) = <≤-trans (factorial-positive n) ≤SumLeft

  divides-factorial : (d n : ℕ) → 0 < d → d ≤ n → d ∣ (n !)
  divides-factorial d zero positive bound = ⊥.rec (¬-<-zero (<≤-trans positive bound))
  divides-factorial d (suc n) positive bound with ≤-split bound
  ... | inl smaller = ∣-trans (divides-factorial d n positive (pred-≤-pred smaller))
                              (∣-right (suc n))
  ... | inr equal = ∣-trans (∣-refl equal) (∣-left (n !))
```

To find a prime factor of ${n>1}$, take the least divisor ${p>1}$ of $n$. Divisibility is decidable, and $n$ itself supplies a divisor, so `Minimal.→Least` yields such a $p$. A proper divisor of $p$ greater than $1$ would also divide $n$, contradicting minimality.

```agda
  prime-factor : (n : ℕ) → 1 < n → Σ[ p ∈ ℕ ] (IsPrime p × (p ∣ n))
  prime-factor n large with
    Minimal.→Least (λ d → Dec× (<Dec 1 d) (dec∣ d n)) (n , large , ∣-refl refl)
  ... | p , (large-p , p∣n) , least = (p , (large-p , irreducible) , p∣n)
    where
    irreducible : (d : ℕ) → 1 < d → d < p → ¬ (d ∣ p)
    irreducible d large-d small-d d∣p =
      least d (<→<ᵗ small-d) (large-d , ∣-trans d∣p p∣n)
```

Apply this construction to ${n!+1}$, which is greater than $1$ even when ${n=0}$. If its prime factor $p$ were at most $n$, it would divide both $n!$ and ${n!+1}$, hence their difference $1$. Since ${p>1}$, the comparison must give ${n<p}$.

```agda
primeAbove : (n : ℕ) → Σ[ p ∈ ℕ ] ((n < p) × IsPrime p)
primeAbove n with prime-factor (suc (n !)) (suc-≤-suc (factorial-positive n))
... | p , prime , p∣succ with splitℕ-< n p
...   | inl above = p , above , prime
...   | inr below = ⊥.rec (<-irrefl (<≤-trans (fst prime) (m∣sn→m≤sn p∣1)))
    where
    p∣factorial = divides-factorial p n (suc-< (fst prime)) below
    p∣1 : p ∣ 1
    p∣1 = ∣x→∣x+y→∣y p∣factorial
            (subst (p ∣_) (+-comm 1 (n !)) p∣succ)
```
