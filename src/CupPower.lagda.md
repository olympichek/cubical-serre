# Cup powers and classes pulled back from the 2-sphere

Let $R$ be a commutative ring with $p\cdot 1_R=0$. Given $f:X\to S^2$ and classes $y\in H^2(X;R)$ and $u\in H^2(S^2;R)$, we prove $(y+f^*u)^p=y^p$. The two ingredients are that degree-two classes commute and that $(f^*u)^2=0$.

```agda
{-# OPTIONS --lossy-unification #-}
module CupPower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
  using (ℕ; zero; suc; doubleℕ; +-comm; discreteℕ; module PlusBis)
open import Cubical.Data.Sum using (inl)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.CommRing.Base using (CommRing; CommRing→Ring; CommRing→AbGroup)
open import Cubical.Algebra.Ring using (Ring; RingStr; module RingTheory)
open import Cubical.Algebra.DirectSum.DirectSumHIT.Base
  using (base; base-neutral; base-add)
open import Cubical.Algebra.DirectSum.DirectSumHIT.Properties
  using (module DecIndec-BaseProperties)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHom; coHomGr; coHomFun; _+ₕ_; 0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (isContr-Hᵐ⁺ⁿ[Sⁿ,G])
open import Cubical.Cohomology.EilenbergMacLane.RingStructure using (H*R)

open PlusBis


```

The *n*th cup power of a degree-two class belongs to $H^{2n}(X;R)$. In the successor step the cup product has degree $2n+2$. The path `cupDegree` identifies this index with $2(n+1)$ so that `cupPower` can return a class in the stated degree.

```agda
twice : ℕ → ℕ
twice = doubleℕ

cupDegree : (n : ℕ) → twice n +' 2 ≡ twice (suc n)
cupDegree n = +'≡+ (twice n) 2 ∙ +-comm (twice n) 2

module _ {ℓ} {R : CommRing ℓ} where
  private
    G = CommRing→AbGroup R
    ring = CommRing→Ring R

  cupPower : ∀ {ℓ'} {X : Type ℓ'} (n : ℕ) → coHom 2 G X → coHom (twice n) G X
  cupPower zero x = 1ₕ {G'' = ring}
  cupPower {X = X} (suc n) x =
    subst (λ k → coHom k G X) (cupDegree n) (cupPower n x ⌣[ R ]C x)


```

Pullback acts on a representative $g:X\to K(R,n)$ by precomposition, and the cup product acts pointwise on two representatives. This gives naturality on representatives by reflexivity. Since equality of cohomology classes is a proposition, set-truncation elimination gives `cup-natural` on all classes. Induction then gives naturality of every cup power, with `substCommSlice` carrying the pullback across the change of degree.

```agda
  cup-natural : ∀ {ℓ' ℓ''} {X : Type ℓ'} {Y : Type ℓ''} (n m : ℕ) (f : X → Y)
    (x : coHom n G Y) (y : coHom m G Y)
    → coHomFun (n +' m) f (x ⌣[ R ]C y) ≡ coHomFun n f x ⌣[ R ]C coHomFun m f y
  cup-natural n m f = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ g h → refl

  cupPower-natural : ∀ {ℓ' ℓ''} {X : Type ℓ'} {Y : Type ℓ''} (n : ℕ)
    (f : X → Y) (x : coHom 2 G Y)
    → coHomFun (twice n) f (cupPower n x) ≡ cupPower n (coHomFun 2 f x)
  cupPower-natural zero f x = refl
  cupPower-natural {X = X} {Y} (suc n) f x =
    sym (substCommSlice (λ k → coHom k G Y) (λ k → coHom k G X)
          (λ k → coHomFun k f) (cupDegree n) (cupPower n x ⌣[ R ]C x))
    ∙ cong (subst (λ k → coHom k G X) (cupDegree n))
        (cup-natural (twice n) 2 f (cupPower n x) x
         ∙ cong (λ z → z ⌣[ R ]C coHomFun 2 f x) (cupPower-natural n f x))


```

## The square-zero calculation

We first calculate in an ordinary ring. Write $n z$ for the sum of $n$ copies of $z$. Distributivity gives $(n z)v=n(zv)$, and $n z$ is multiplication of $z$ by the scalar $n\cdot 1$. These identities keep track of the coefficient of the mixed term.

```agda
private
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

Suppose $xy=yx$ and $x^2=0$. Multiplying a term $wx$ by $y+x$ gives $wyx$. Consequently, when we multiply the expansion of $(y+x)^n$ by $y+x$, each existing mixed term acquires another $y$, and the pure term $y^n$ contributes one more $y^n x$. This proves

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

## Applying the calculation in cohomology

The total cohomology ring $H^{\ast}(X;R)=\bigoplus_k H^k(X;R)$ puts all degrees in one ring, so the preceding calculation applies to its elements. The inclusion `hom` of a single degree sends a cup power to the ordinary power in this ring. Constant degree-zero classes carry the scalar $p\cdot 1_R$ to $p\cdot 1_{H^{\ast}}$. For two degree-two classes, the sign in graded commutativity is $(-1)^{2\cdot2}=1$.

```agda
module _ {ℓ ℓ'} {R : CommRing ℓ} {X : Type ℓ'} where
  private
    G = CommRing→AbGroup R
    ring = CommRing→Ring R
    total = H*R ring X
    module T = RingStr (snd total)
    module B = SquareZero total

    hom : (k : ℕ) → coHom k G X → fst total
    hom = base

    hom-power : (n : ℕ) (u : coHom 2 G X)
      → hom (twice n) (cupPower {R = R} n u) ≡ B.power n (hom 2 u)
    hom-power zero u = refl
    hom-power (suc n) u =
      sym (constSubstCommSlice (λ k → coHom k G X) (fst total) hom (cupDegree n) _)
      ∙ cong (T._· (hom 2 u)) (hom-power n u)

    coefficient : fst R → fst total
    coefficient r = hom 0 ST.∣ (λ _ → r) ∣₂

    constants : (n : ℕ) → RingTheory.fromℕ total n ≡ coefficient (RingTheory.fromℕ ring n)
    constants zero = sym (base-neutral 0)
    constants 1 = refl
    constants (suc (suc n)) =
      cong (T.1r T.+_) (constants (suc n)) ∙ base-add 0 _ _

    even-commute : (x y : coHom 2 G X) → hom 2 x T.· hom 2 y ≡ hom 2 y T.· hom 2 x
    even-commute x y =
      (λ i → hom (+'-comm 2 2 (~ i)) (comm⌣Dep {G'' = R} 2 2 x y i))
      ∙ cong (hom 4) (-ₕ^[ 2 · 2 ]-even (inl tt) (y ⌣[ R ]C x))


```

Take $x=f^{\ast}u$. Naturality identifies $x^2$ with $f^{\ast}(u^2)$, and $u^2$ belongs to the trivial group $H^4(S^2;R)$. We may therefore apply `translate` to the images of $y$ and $x$ in the total ring. Both powers lie in degree $2p$, whose inclusion in the direct sum is injective. This recovers the desired equality in $H^{2p}(X;R)$.

```agda


  sphere-translation : (p : ℕ)
    → RingTheory.fromℕ ring p ≡ RingStr.0r (snd ring)
    → (f : X → S₊ 2) (y : coHom 2 G X) (u : coHom 2 G (S₊ 2))
    → cupPower {R = R} p (y +ₕ coHomFun 2 f u) ≡ cupPower {R = R} p y
  sphere-translation p char f y u = component.base-inj
    (hom-power p (y +ₕ x)
     ∙ cong (B.power p) (sym (base-add 2 y x))
     ∙ B.translate (hom 2 y) (hom 2 x) (even-commute x y) square p char-total
     ∙ sym (hom-power p y))
    where
    module component = DecIndec-BaseProperties ℕ discreteℕ
      (λ k → coHom k G X) (λ k → coHomGr k G X .snd)

    x = coHomFun {G = G} 2 f u

    square : hom 2 x T.· hom 2 x ≡ T.0r
    square = cong (hom 4)
      (sym (cup-natural {R = R} 2 2 f u u)
       ∙ cong (coHomFun {G = G} 4 f) (isContr→isProp (isContr-Hᵐ⁺ⁿ[Sⁿ,G] G 1 1) _ (0ₕ 4)))
      ∙ base-neutral 4

    char-total : RingTheory.fromℕ total p ≡ T.0r
    char-total = constants p ∙ cong coefficient char ∙ base-neutral 0
```
