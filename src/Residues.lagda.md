# Residue rings and prime fields

For a positive modulus ${m=n+1}$, `Fin (suc n)` represents the residue classes by the numbers ${0,\ldots,m-1}$. We equip this type with its commutative ring structure and construct an inverse for each nonzero class when $m$ is prime.

```agda
module Residues where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.CommRing.Base
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Mod
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ; <ᵗ→<; isProp<ᵗ)
open import Cubical.Data.Fin using (Fin; isSetFin; fzero)
open import Cubical.Data.Fin.Arithmetic
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.Field.Base using (Field; makeFieldFromCommRing)
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
open import Cubical.Data.Nat.GCD using (module Bézout)
open import Cubical.Data.Nat.Order using (zero-<suc)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Relation.Nullary using (¬_)
open import Primes using (IsPrime; coprime-below-prime)
```

The operation `reduce` takes the remainder modulo $m$. The bound on a remainder is a proposition, so two residues are equal as soon as their underlying natural numbers are equal. Reducing the representative of an existing residue returns that residue. Reduction also respects addition and multiplication.

```agda
reduce : (n x : ℕ) → Fin (suc n)
reduce n x = x mod suc n , <→<ᵗ (mod< n x)

private
  fin-path : {n : ℕ} {a b : Fin (suc n)} → fst a ≡ fst b → a ≡ b
  fin-path {n} = Σ≡Prop (λ t → isProp<ᵗ {t} {suc n})

reduce-section : (n : ℕ) (x : Fin (suc n)) → reduce n (fst x) ≡ x
reduce-section n (x , bound) = fin-path (<→mod≡id x (suc n) (<ᵗ→< bound))

reduce-add : (n a b : ℕ) → reduce n (a + b) ≡ reduce n a +ₘ reduce n b
reduce-add n a b = fin-path (mod+mod≡mod (suc n) a b)

reduce-mul : (n a b : ℕ) → reduce n (a · b) ≡ reduce n a ·ₘ reduce n b
reduce-mul n a b = fin-path (mod·mod≡mod (suc n) a b)
```

These identities let us prove ring laws on representatives. For example, both $x(yz)$ and $(xy)z$ are reductions of the corresponding products of natural numbers. Associativity there gives `mul-assoc` here. The multiplicative unit and distributive law follow by the same calculation, and the library supplies the additive group laws.

```agda
module _ (n : ℕ) where
  private
    M = Fin (suc n)

    mul-assoc : (x y z : M) → x ·ₘ (y ·ₘ z) ≡ (x ·ₘ y) ·ₘ z
    mul-assoc x y z =
        cong (_·ₘ (y ·ₘ z)) (sym (reduce-section n x))
      ∙ sym (reduce-mul n (fst x) (fst y · fst z))
      ∙ cong (reduce n) (·-assoc (fst x) (fst y) (fst z))
      ∙ reduce-mul n (fst x · fst y) (fst z)
      ∙ cong ((x ·ₘ y) ·ₘ_) (reduce-section n z)

    mul-unit : (x : M) → x ·ₘ reduce n 1 ≡ x
    mul-unit x =
        cong (_·ₘ reduce n 1) (sym (reduce-section n x))
      ∙ sym (reduce-mul n (fst x) 1)
      ∙ cong (reduce n) (·-identityʳ (fst x))
      ∙ reduce-section n x

    mul-add : (x y z : M) → x ·ₘ (y +ₘ z) ≡ (x ·ₘ y) +ₘ (x ·ₘ z)
    mul-add x y z =
        cong (_·ₘ (y +ₘ z)) (sym (reduce-section n x))
      ∙ sym (reduce-mul n (fst x) (fst y + fst z))
      ∙ cong (reduce n) (sym (·-distribˡ (fst x) (fst y) (fst z)))
      ∙ reduce-add n (fst x · fst y) (fst x · fst z)

  residueRing : CommRing ℓ-zero
  residueRing = makeCommRing fzero (reduce n 1) _+ₘ_ _·ₘ_ -ₘ_ (isSetFin {suc n})
    (λ x y z → sym (+ₘ-assoc x y z)) +ₘ-rUnit +ₘ-rCancel +ₘ-comm
    mul-assoc mul-unit mul-add (λ x y → cong (reduce n) (·-comm (fst x) (fst y)))
```

Now write ${p=n+1}$ and assume $p$ is prime. A nonzero residue has a representative ${0<a<p}$, so ${\gcd(a,p)=1}$. Bézout’s identity on natural numbers has two forms, ${1+tp=sa}$ and ${1+sa=tp}$. Reduction modulo $p$ gives $s$ as the inverse of $a$ in the first case and ${-s}$ in the second. The inequality ${1<p}$ also makes the residues of $0$ and $1$ distinct. [Coprimality below a prime](Primes.lagda.md)

```agda
module _ (n : ℕ) (prime : IsPrime (suc n)) where
  private
    module R = CommRingStr (residueRing n .snd)
    module T = RingTheory (CommRing→Ring (residueRing n))

    modulus-zero : (k : ℕ) → reduce n (k · suc n) ≡ R.0r
    modulus-zero k = fin-path (zero-charac-gen (suc n) k)

    mul-representative : (x : Fin (suc n)) (s : ℕ) → x ·ₘ reduce n s ≡ reduce n (s · fst x)
    mul-representative x s = R.·Comm x (reduce n s)
      ∙ cong (reduce n s ·ₘ_) (sym (reduce-section n x))
      ∙ sym (reduce-mul n s (fst x))

    inverse : (x : Fin (suc n)) → ¬ x ≡ R.0r → Σ (Fin (suc n)) (λ y → x ·ₘ y ≡ R.1r)
    inverse (zero , h) nonzero = ⊥.rec (nonzero (fin-path refl))
    inverse x@(suc a , bound) nonzero with
      Bézout.identity (coprime-below-prime prime zero-<suc (<ᵗ→< bound))
    ... | Bézout.+- s t eq = reduce n s ,
        mul-representative x s
      ∙ cong (reduce n) (sym eq)
      ∙ reduce-add n 1 (t · suc n)
      ∙ cong (R.1r +ₘ_) (modulus-zero t)
      ∙ R.+IdR R.1r
    ... | Bézout.-+ s t eq = (-ₘ reduce n s) ,
        T.-DistR· x (reduce n s)
      ∙ sym (T.implicitInverse (x ·ₘ reduce n s) R.1r
          (R.+Comm (x ·ₘ reduce n s) R.1r
          ∙ cong (R.1r +ₘ_) (mul-representative x s)
          ∙ sym (reduce-add n 1 (s · suc a))
          ∙ cong (reduce n) eq
          ∙ modulus-zero t))

  residueField : Field ℓ-zero
  residueField = makeFieldFromCommRing (residueRing n) inverse
    (λ eq → znots (cong fst eq ∙ <→mod≡id 1 (suc n) (fst prime)))
```

The canonical map from natural numbers into a ring sends $k$ to the sum of $k$ copies of its unit. Induction using `reduce-add` identifies this map with `reduce` in the residue ring. In particular, the image of the modulus is zero, the characteristic equation `residue-characteristic`.

```agda
fromℕ-reduce : (n a : ℕ) → RingTheory.fromℕ (CommRing→Ring (residueRing n)) a ≡ reduce n a
fromℕ-reduce n zero = fin-path refl
fromℕ-reduce n (suc zero) = refl
fromℕ-reduce n (suc (suc a)) =
    cong (reduce n 1 +ₘ_) (fromℕ-reduce n (suc a))
  ∙ sym (reduce-add n 1 (suc a))

residue-characteristic : (n : ℕ)
  → RingTheory.fromℕ (CommRing→Ring (residueRing n)) (suc n) ≡ fzero
residue-characteristic n = fromℕ-reduce n (suc n) ∙ fin-path (zero-charac (suc n))
```
