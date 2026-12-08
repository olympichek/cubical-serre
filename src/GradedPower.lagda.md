# Cup powers of classes of even degree

Let $R$ be a commutative ring and $x$ a class of degree $d$ with coefficients in $R$. Its *n*th cup power lies in $H^{nd}(X;R)$. If $d$ is even, ${x^2=0}$ and ${p\cdot 1_R=0}$, then ${(y+x)^p=y^p}$ for every class $y$ of degree $d$.

```agda
{-# OPTIONS --lossy-unification #-}
module GradedPower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
  using (ℕ; zero; suc; _·_; +-comm; discreteℕ; isEvenT; module PlusBis)
open import Cubical.Data.Sum using (inl)
open import Cubical.Algebra.CommRing.Base using (CommRing; CommRing→Ring; CommRing→AbGroup)
open import Cubical.Algebra.Ring using (RingStr; module RingTheory)
open import Cubical.Algebra.DirectSum.DirectSumHIT.Base
  using (base; base-neutral; base-add)
open import Cubical.Algebra.DirectSum.DirectSumHIT.Properties
  using (module DecIndec-BaseProperties)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHom; coHomGr; coHomFun; _+ₕ_; 0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.RingStructure using (H*R)

import SquareZero

open PlusBis
```

The product ${x^n\smile x}$ has degree ${nd+d}$, written with the library's addition `+'`. The path `powerDegree` identifies this index with ${(n+1)d}$, so that `gradedPower` returns a class in the stated degree.

Pullback acts on a representative ${g:X\to K(R,n)}$ by precomposition, and the cup product acts pointwise on two representatives. This gives naturality on representatives by reflexivity. Since equality of cohomology classes is a proposition, set-truncation elimination gives `cup-natural` on all classes. Induction then gives naturality of every cup power, with `substCommSlice` carrying the pullback across the change of degree.

```agda
powerDegree : (d n : ℕ) → (n · d) +' d ≡ suc n · d
powerDegree d n = +'≡+ (n · d) d ∙ +-comm (n · d) d

module _ {ℓ} {R : CommRing ℓ} where
  private
    G = CommRing→AbGroup R
    ring = CommRing→Ring R

  gradedPower : ∀ {ℓ'} {X : Type ℓ'} (d n : ℕ) → coHom d G X → coHom (n · d) G X
  gradedPower d zero x = 1ₕ {G'' = ring}
  gradedPower {X = X} d (suc n) x =
    subst (λ k → coHom k G X) (powerDegree d n) (gradedPower d n x ⌣[ R ]C x)

  cup-natural : ∀ {ℓ' ℓ''} {X : Type ℓ'} {Y : Type ℓ''} (n m : ℕ) (f : X → Y)
    (x : coHom n G Y) (y : coHom m G Y)
    → coHomFun (n +' m) f (x ⌣[ R ]C y) ≡ coHomFun n f x ⌣[ R ]C coHomFun m f y
  cup-natural n m f = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ g h → refl

  gradedPower-natural : ∀ {ℓ' ℓ''} {X : Type ℓ'} {Y : Type ℓ''} (d n : ℕ)
    (f : X → Y) (x : coHom d G Y)
    → coHomFun (n · d) f (gradedPower d n x) ≡ gradedPower d n (coHomFun d f x)
  gradedPower-natural d zero f x = refl
  gradedPower-natural {X = X} {Y} d (suc n) f x =
    sym (substCommSlice (λ k → coHom k G Y) (λ k → coHom k G X)
          (λ k → coHomFun k f) (powerDegree d n) (gradedPower d n x ⌣[ R ]C x))
    ∙ cong (subst (λ k → coHom k G X) (powerDegree d n))
        (cup-natural (n · d) d f (gradedPower d n x) x
         ∙ cong (λ z → z ⌣[ R ]C coHomFun d f x) (gradedPower-natural d n f x))
```

Two descriptions of the same degree may differ by a path of natural numbers. Vanishing of a power is unaffected by transporting the class along such a path.

```agda
  gradedPower-cast : ∀ {ℓ'} {X : Type ℓ'} {d d' : ℕ} (e : d ≡ d') (n : ℕ) (x : coHom d G X)
    → gradedPower d n x ≡ 0ₕ (n · d)
    → gradedPower d' n (subst (λ k → coHom k G X) e x) ≡ 0ₕ (n · d')
  gradedPower-cast {X = X} {d} = J
    (λ d' e → (n : ℕ) (x : coHom d G X) → gradedPower d n x ≡ 0ₕ (n · d)
            → gradedPower d' n (subst (λ k → coHom k G X) e x) ≡ 0ₕ (n · d'))
    (λ n x zero-power → cong (gradedPower d n) (transportRefl x) ∙ zero-power)
```

## Adding a class of square zero

We now calculate in the total cohomology ring ${H^{\ast}(X;R)=\bigoplus_k H^k(X;R)}$, which puts all degrees in one ring, and apply the [square-zero calculation](SquareZero.lagda.md) there. The inclusion of degree $d$ sends a cup power to the ordinary power, and constant classes carry the scalar ${p\cdot 1_R}$. Two classes of even degree $d$ commute, since the sign in graded commutativity is ${(-1)^{d\cdot d}=1}$.

```agda
module _ {ℓ ℓ'} {R : CommRing ℓ} {X : Type ℓ'} where
  private
    G = CommRing→AbGroup R
    ring = CommRing→Ring R
    total = H*R ring X
    module T = RingStr (snd total)
    module B = SquareZero.SquareZero total

    hom : (k : ℕ) → coHom k G X → fst total
    hom = base

    hom-power : (d n : ℕ) (u : coHom d G X)
      → hom (n · d) (gradedPower {R = R} d n u) ≡ B.power n (hom d u)
    hom-power d zero u = refl
    hom-power d (suc n) u =
      sym (constSubstCommSlice (λ k → coHom k G X) (fst total) hom (powerDegree d n) _)
      ∙ cong (T._· (hom d u)) (hom-power d n u)

    coefficient : fst R → fst total
    coefficient r = hom 0 ST.∣ (λ _ → r) ∣₂

    constants : (n : ℕ) → RingTheory.fromℕ total n ≡ coefficient (RingTheory.fromℕ ring n)
    constants zero = sym (base-neutral 0)
    constants 1 = refl
    constants (suc (suc n)) =
      cong (T.1r T.+_) (constants (suc n)) ∙ base-add 0 _ _

    even-commute : (d : ℕ) → isEvenT d → (x y : coHom d G X)
      → hom d x T.· hom d y ≡ hom d y T.· hom d x
    even-commute d even x y =
      (λ i → hom (+'-comm d d (~ i)) (comm⌣Dep {G'' = R} d d x y i))
      ∙ cong (hom (d +' d)) (-ₕ^[ d · d ]-even (inl even) (y ⌣[ R ]C x))
```

The hypothesis ${x\smile x=0}$ becomes ${x^2=0}$ in the total ring. We apply `translate` there and return to degree $pd$, whose inclusion in the direct sum is injective.

```agda
  graded-translation : (d : ℕ) → isEvenT d → (p : ℕ)
    → RingTheory.fromℕ ring p ≡ RingStr.0r (snd ring)
    → (y x : coHom d G X) → x ⌣[ R ]C x ≡ 0ₕ (d +' d)
    → gradedPower {R = R} d p (y +ₕ x) ≡ gradedPower {R = R} d p y
  graded-translation d even p char y x square = component.base-inj
    (hom-power d p (y +ₕ x)
     ∙ cong (B.power p) (sym (base-add d y x))
     ∙ B.translate (hom d y) (hom d x) (even-commute d even x y) square-total p char-total
     ∙ sym (hom-power d p y))
    where
    module component = DecIndec-BaseProperties ℕ discreteℕ
      (λ k → coHom k G X) (λ k → coHomGr k G X .snd)

    square-total : hom d x T.· hom d x ≡ T.0r
    square-total = cong (hom (d +' d)) square ∙ base-neutral (d +' d)

    char-total : RingTheory.fromℕ total p ≡ T.0r
    char-total = constants p ∙ cong coefficient char ∙ base-neutral 0
```
