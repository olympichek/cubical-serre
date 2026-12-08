# Doubling

Several degree and dimension bounds involve `doubleℕ`. Doubling is monotone, bounds its argument from above, is additive, agrees with ${m+m}$, and produces even numbers. Hence ${k\cdot 2j=2(kj)}$.

```agda
module Doubling where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.Nat using (ℕ; zero; suc; doubleℕ; _+_; _·_; +-suc; isEvenT)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; ≤-suc; suc-≤-suc; pred-≤-pred; ¬-<-zero)
open import Cubical.Data.Unit using (tt)

≤double : (m : ℕ) → m ≤ doubleℕ m
≤double zero = zero-≤
≤double (suc m) = suc-≤-suc (≤-suc (≤double m))

double-mono : (i j : ℕ) → i ≤ j → doubleℕ i ≤ doubleℕ j
double-mono zero j le = zero-≤
double-mono (suc i) zero le = ⊥.rec (¬-<-zero le)
double-mono (suc i) (suc j) le = suc-≤-suc (suc-≤-suc
  (double-mono i j (pred-≤-pred le)))

double-add : (a b : ℕ) → doubleℕ (a + b) ≡ doubleℕ a + doubleℕ b
double-add zero b = refl
double-add (suc a) b = cong (λ i → suc (suc i)) (double-add a b)

mul-double : (k j : ℕ) → k · doubleℕ j ≡ doubleℕ (k · j)
mul-double zero j = refl
mul-double (suc k) j = cong (doubleℕ j +_) (mul-double k j) ∙ sym (double-add j (k · j))

double-path : (m : ℕ) → m + m ≡ doubleℕ m
double-path zero = refl
double-path (suc m) = cong suc (+-suc m m) ∙ cong (λ k → suc (suc k)) (double-path m)

even-double : (m : ℕ) → isEvenT (doubleℕ m)
even-double zero = tt
even-double (suc m) = even-double m
```
