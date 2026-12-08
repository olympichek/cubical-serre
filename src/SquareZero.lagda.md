# Powers of a sum with a square-zero term

Let $R$ be a ring, and let ${x,y\in R}$ commute with ${x^2=0}$. If ${p\cdot 1_R=0}$, then ${(y+x)^p=y^p}$. The [graded cup powers](GradedPower.lagda.md) use this in the total cohomology ring.

```agda
module SquareZero where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.Ring using (Ring; RingStr; module RingTheory)
```

Write $n z$ for the sum of $n$ copies of $z$. Distributivity gives ${(n z)v=n(zv)}$, and $n z$ is multiplication of $z$ by the scalar ${n\cdot 1}$. These identities keep track of the coefficient of the mixed term.

```agda
module SquareZero {ℓ} (R : Ring ℓ) where
  open RingStr (snd R)
  open RingTheory R

  power : (n : ℕ) → fst R → fst R
  power zero x = 1r
  power (suc n) x = power n x · x

  multiple : (n : ℕ) → fst R → fst R
  multiple zero x = 0r
  multiple (suc n) x = x + multiple n x

  multiple-product : (n : ℕ) (u v : fst R) → multiple n u · v ≡ multiple n (u · v)
  multiple-product zero u v = 0LeftAnnihilates v
  multiple-product (suc n) u v =
    ·DistL+ u (multiple n u) v ∙ cong ((u · v) +_) (multiple-product n u v)

  multiple-scalar : (n : ℕ) (x : fst R) → multiple n x ≡ fromℕ n · x
  multiple-scalar zero x = sym (0LeftAnnihilates x)
  multiple-scalar 1 x = +IdR x ∙ sym (·IdL x)
  multiple-scalar (suc (suc n)) x =
    cong₂ _+_ (sym (·IdL x)) (multiple-scalar (suc n) x)
    ∙ sym (·DistL+ 1r (fromℕ (suc n)) x)
```

Suppose ${xy=yx}$ and ${x^2=0}$. Multiplying a term $wx$ by ${y+x}$ gives $wyx$. Consequently, when we multiply the expansion of ${(y+x)^n}$ by ${y+x}$, each existing mixed term acquires another $y$, and the pure term $y^n$ contributes one more $y^n x$. This proves

$$
(y+x)^{n+1}=y^{n+1}+(n+1)y^n x.
$$

If the exponent annihilates the unit, its mixed term vanishes by `multiple-scalar`.

```agda
  module _ (y x : fst R) (commute : x · y ≡ y · x) (square : x · x ≡ 0r) where
    private
      mixed : (w : fst R) → (w · x) · (y + x) ≡ (w · y) · x
      mixed w = sym (·Assoc w x (y + x))
        ∙ cong (w ·_) (·DistR+ x y x ∙ cong₂ _+_ commute square ∙ +IdR (y · x))
        ∙ ·Assoc w y x

    expand : (n : ℕ) → power (suc n) (y + x)
           ≡ power (suc n) y + multiple (suc n) (power n y · x)
    expand zero = ·DistR+ 1r y x ∙ cong ((1r · y) +_) (sym (+IdR (1r · x)))
    expand (suc n) =
      cong (_· (y + x)) (expand n)
      ∙ ·DistL+ _ _ (y + x)
      ∙ cong₂ _+_ (·DistR+ (power (suc n) y) y x)
          (multiple-product (suc n) (power n y · x) (y + x)
           ∙ cong (multiple (suc n)) (mixed (power n y)))
      ∙ sym (+Assoc _ _ _)

    translate : (p : ℕ) → fromℕ p ≡ 0r → power p (y + x) ≡ power p y
    translate zero char = refl
    translate (suc n) char = expand n
      ∙ cong (power (suc n) y +_)
          (multiple-scalar (suc n) _ ∙ cong (_· (power n y · x)) char
           ∙ 0LeftAnnihilates _)
      ∙ +IdR _
```
