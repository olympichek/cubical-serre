# Detecting the twisted class by a commutator

Let $a$ be odd and let $u$ generate $H^a(S^a;R)$. The [twisted class](TwistedClass.lagda.md) $y$ on $\Omega S^{a+1}$ has degree $2a$. We evaluate it on the commutator of two copies of the suspension map $S^a\to\Omega S^{a+1}$. The commutator is trivial on both axes of $S^a\times S^a$, hence factors through the smash product $S^a\wedge S^a\simeq S^{2a}$. On $S^a\times S^a$ the class $y$ pulls back to twice the external product of the generators, which is nonzero as soon as $2\ne0$ in $R$.

```agda
{-# OPTIONS --lossy-unification #-}
module Samelson where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _→∙_)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Transport using (substComposite; subst⁻Subst)
open import Cubical.Data.Nat using (ℕ; suc; isSetℕ; isOddT; module PlusBis)
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.CommRing.Base
  using (CommRing; CommRingStr; CommRing→Ring; CommRing→AbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.HITs.SmashProduct.Base using (_⋀_)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.GradedCommTensor
  using (-ₖ^[_·_]; -ₖ^[_·_]-odd)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
  using (_⌣ₖ_; ⌣ₖ-0ₖ; 0ₖ-⌣ₖ; distrR⌣ₖ; ⌣ₖ-comm)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; _+ₕ_; 0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
  using (Hⁿ[Sⁿ,G]≅G; gen-HⁿSⁿ-raw; gen-HⁿSⁿ-raw↦1)
open import Cubical.Cohomology.EilenbergMacLane.Gysin using (module ⌣Eq)
open import Cubical.Relation.Nullary using (¬_)
open import TwistedClass using (module Twisted; minusPlus)

open PlusBis
```

## Maps out of a smash product

A map $f:A\times B\to C$ that is constant with value $c_0$ on each axis factors through $A\wedge B$. The two homotopies need not agree at the common base point of the axes. We correct the second one by the loop measuring their difference there, after which they agree and define the map on the collapsed wedge. On pairs the factored map computes to $f$.

```agda
module _ {ℓ ℓ' ℓ''} {A : Pointed ℓ} {B : Pointed ℓ'} {C : Type ℓ''}
  (f : typ A × typ B → C) (c₀ : C)
  (left : (x : typ A) → f (x , pt B) ≡ c₀)
  (right : (y : typ B) → f (pt A , y) ≡ c₀) where
  private
    right′ : (y : typ B) → f (pt A , y) ≡ c₀
    right′ y = right y ∙ (sym (right (pt B)) ∙ left (pt A))

    agree : left (pt A) ≡ right′ (pt B)
    agree = lUnit (left (pt A))
          ∙ cong (_∙ left (pt A)) (sym (rCancel (right (pt B))))
          ∙ sym (assoc (right (pt B)) (sym (right (pt B))) (left (pt A)))

  smashOut : A ⋀ B → C
  smashOut (inl tt) = c₀
  smashOut (inr e) = f e
  smashOut (push (inl x) i) = left x (~ i)
  smashOut (push (inr y) i) = right′ y (~ i)
  smashOut (push (push tt j) i) = agree j (~ i)
```

## The commutator

Write $\sigma(x)$ for the loop that follows the meridian at $x$ and returns along the base meridian. The commutator of $\sigma(x)$ and $\sigma(y)$ is the loop $\sigma(x)\sigma(y)\cdot(\sigma(y)\sigma(x))^{-1}$. Since $\sigma$ of the base point is homotopic to the constant loop, the commutator is homotopic to the constant loop whenever $x$ or $y$ is the base point.

```agda
module Commutator (R : CommRing ℓ-zero) (a' : ℕ) (a-odd : isOddT (suc a')) where
  private
    G = CommRing→AbGroup R
    ring = CommRing→Ring R
    module C = CommRingStr (snd R)
    a = suc a'
    d = a +' a
    A = S₊ a
    ∗ = ptSn a

    cup : EM G a → EM G a → EM G d
    cup s t = _⌣ₖ_ {G'' = ring} {n = a} {m = a} s t

  generator : A → EM G a
  generator = fst (gen-HⁿSⁿ-raw ring a)

  private
    u = generator

    u-pt : u ∗ ≡ 0ₖ a
    u-pt = snd (gen-HⁿSⁿ-raw ring a)

  open Twisted R a' u

  σ : A → Path (Susp A) north north
  σ x = merid x ∙ sym (merid ∗)

  commutator : A × A → Path (Susp A) north north
  commutator (x , y) = (σ x ∙ σ y) ∙ sym (σ y ∙ σ x)

  private
    σ-pt : σ ∗ ≡ refl
    σ-pt = rCancel (merid ∗)

    left-axis : (x : A) → commutator (x , ∗) ≡ refl
    left-axis x = cong (λ r → (σ x ∙ r) ∙ sym (r ∙ σ x)) σ-pt
                ∙ cong₂ (λ (p q : Path (Susp A) north north) → p ∙ sym q) (sym (rUnit (σ x))) (sym (lUnit (σ x)))
                ∙ rCancel (σ x)

    right-axis : (y : A) → commutator (∗ , y) ≡ refl
    right-axis y = cong (λ r → (r ∙ σ y) ∙ sym (σ y ∙ r)) σ-pt
                 ∙ cong₂ (λ (p q : Path (Susp A) north north) → p ∙ sym q) (sym (lUnit (σ y))) (sym (rUnit (σ y)))
                 ∙ rCancel (σ y)

  smashCommutator : S₊∙ a ⋀ S₊∙ a → Path (Susp A) north north
  smashCommutator = smashOut commutator refl left-axis right-axis
```

## Transport along the commutator

The shear at the base point is the identity, since $u$ vanishes there. Transport in the twisted family along the base meridian is therefore trivial in both directions, and transport along $\sigma(x)$ is the shear $\varphi_x$.

```agda
  private
    shear-pt : (v : Fibre) → shear ∗ v ≡ v
    shear-pt (s , t) i =
        (cong (λ z → s +[ a ]ₖ z) u-pt ∙ rUnitₖ a s) i
      , (cong (λ z → t +[ d ]ₖ cup s z) u-pt
         ∙ cong (λ z → t +[ d ]ₖ z) (⌣ₖ-0ₖ {G'' = ring} a a s) ∙ rUnitₖ d t) i

    back : (v : Fibre) → subst Twist (sym (merid ∗)) v ≡ v
    back v = cong (subst Twist (sym (merid ∗))) (sym (shear-pt v) ∙ sym (along-merid ∗ v))
           ∙ subst⁻Subst Twist (merid ∗) v

    along-σ : (x : A) (v : Fibre) → subst Twist (σ x) v ≡ shear x v
    along-σ x v = substComposite Twist (merid x) (sym (merid ∗)) v
                ∙ cong (subst Twist (sym (merid ∗))) (along-merid x v)
                ∙ back (shear x v)

    along-σσ : (x y : A) (v : Fibre) → subst Twist (σ x ∙ σ y) v ≡ shear y (shear x v)
    along-σσ x y v = substComposite Twist (σ x) (σ y) v
                   ∙ along-σ y (subst Twist (σ x) v)
                   ∙ cong (shear y) (along-σ x v)
```

Starting from $(0,0)$, the shears for $x$ and then $y$ give $(u(x)+u(y),\mspace{3mu}u(x)\smile u(y))$ up to zero terms. Starting instead from $(0,w)$ and applying the shears in the other order gives $(u(y)+u(x),\mspace{3mu}w+u(y)\smile u(x))$. The two results agree for

$$
w=u(x)\smile u(y)-u(y)\smile u(x).
$$

```agda
    difference : A → A → EM G d
    difference x y = cup (u x) (u y) -[ d ]ₖ cup (u y) (u x)

    balance : (x y : A)
      → shear x (shear y (0ₖ a , difference x y)) ≡ shear y (shear x start)
    balance x y i =
        ( cong (λ z → z +[ a ]ₖ u x) (lUnitₖ a (u y))
        ∙ commₖ a (u y) (u x)
        ∙ cong (λ z → z +[ a ]ₖ u y) (sym (lUnitₖ a (u x)))) i
      , ( cong₂ (λ s t → s +[ d ]ₖ t)
            (cong (λ z → difference x y +[ d ]ₖ z) (0ₖ-⌣ₖ {G'' = ring} a a (u y))
             ∙ rUnitₖ d (difference x y))
            (cong (λ z → cup z (u x)) (lUnitₖ a (u y)))
        ∙ minusPlus d (cup (u x) (u y)) (cup (u y) (u x))
        ∙ sym (cong₂ (λ s t → s +[ d ]ₖ t)
                 (cong (λ z → 0ₖ d +[ d ]ₖ z) (0ₖ-⌣ₖ {G'' = ring} a a (u x))
                  ∙ rUnitₖ d (0ₖ d))
                 (cong (λ z → cup z (u y)) (lUnitₖ a (u x)))
               ∙ lUnitₖ d (cup (u x) (u y)))) i
```

The commutator ends with the inverse of $\sigma(y)\sigma(x)$, and transport along an inverse path undoes the transport along the path. The balance equation therefore identifies the transport of $(0,0)$ along the commutator with $(0,w)$. Its second coordinate is the value of the twisted class.

```agda
    track-commutator : (x y : A)
      → track north (commutator (x , y)) ≡ (0ₖ a , difference x y)
    track-commutator x y =
        track-∙ (σ x ∙ σ y) (sym (σ y ∙ σ x))
      ∙ cong (subst Twist (sym (σ y ∙ σ x)))
          ( along-σσ x y start
          ∙ sym (balance x y)
          ∙ sym (along-σσ y x (0ₖ a , difference x y)))
      ∙ subst⁻Subst Twist (σ y ∙ σ x) (0ₖ a , difference x y)
```

Graded commutativity for the odd degree $a$ gives $u(y)\smile u(x)=-u(x)\smile u(y)$. The degree transport in the library statement runs along a loop in the natural numbers and is trivial. By distributivity the difference $w$ equals $(u(x)+u(x))\smile u(y)$.

```agda
    sign : EM G d → EM G d
    sign = -ₖ^[_·_] {G = G} a a {k = d}

    swap : (x y : A) → cup (u y) (u x) ≡ -[ d ]ₖ cup (u x) (u y)
    swap x y = ⌣ₖ-comm {G'' = R} a a (u y) (u x)
      ∙ (λ i → subst (EM G) (isSetℕ d d (+'-comm a a) refl i) (sign (cup (u x) (u y))))
      ∙ transportRefl {A = EM G d} (sign (cup (u x) (u y)))
      ∙ -ₖ^[_·_]-odd {G = G} a a (a-odd , a-odd) {k = d} (cup (u x) (u y))

  commutator-class : (x y : A)
    → north-class (commutator (x , y)) ≡ cup (u x +[ a ]ₖ u x) (u y)
  commutator-class x y = cong snd (track-commutator x y)
    ∙ cong (λ z → cup (u x) (u y) -[ d ]ₖ z) (swap x y)
    ∙ cong (λ z → cup (u x) (u y) +[ d ]ₖ z) (-ₖ² d (cup (u x) (u y)))
    ∙ sym (distrR⌣ₖ {G'' = ring} a a (u x) (u x) (u y))
```

## Nonvanishing

Cup product with the generator is an equivalence from $K(R,a)$ to the based maps $S^a\to K(R,2a)$. This is the pointwise form of the Thom isomorphism used for the Gysin sequence. Suppose the twisted class vanished on every commutator. Then for each $x$ the based maps $y\mapsto(u(x)+u(x))\smile u(y)$ and $y\mapsto0\smile u(y)$ would agree, so $u(x)+u(x)=0$.

```agda
  private
    open ⌣Eq R using (pre-g; g-equiv)

    thom : EM G a ≃ (S₊∙ a →∙ EM∙ G d)
    thom = pre-g a a , g-equiv a a

    abstract
      coef : coHom a G A → fst R
      coef = fst (fst (Hⁿ[Sⁿ,G]≅G G a'))

      coef-zero : coef (0ₕ a) ≡ C.0r
      coef-zero = IsGroupHom.pres1 (snd (Hⁿ[Sⁿ,G]≅G G a'))

      coef-add : (x y : coHom a G A) → coef (x +ₕ y) ≡ coef x C.+ coef y
      coef-add = IsGroupHom.pres· (snd (Hⁿ[Sⁿ,G]≅G G a'))

      coef-one : coef ∣ u ∣₂ ≡ C.1r
      coef-one = gen-HⁿSⁿ-raw↦1 ring a
```

Thus $[u]+[u]=0$ in $H^a(S^a;R)$. The isomorphism of this group with $R$ sends $[u]$ to $1$, so $1+1=0$ in $R$. Contrapositively, if $2\ne0$ in $R$ then the twisted class is not null on the commutators.

```agda
  commutator-detected : ¬ (C.1r C.+ C.1r ≡ C.0r)
    → ¬ ((λ (e : A × A) → north-class (commutator e)) ≡ (λ _ → 0ₖ d))
  commutator-detected two-nonzero null = two-nonzero
    ( sym (cong₂ C._+_ coef-one coef-one)
    ∙ sym (coef-add ∣ u ∣₂ ∣ u ∣₂)
    ∙ cong coef (cong ∣_∣₂ (funExt double-zero))
    ∙ coef-zero)
    where
    double-zero : (x : A) → u x +[ a ]ₖ u x ≡ 0ₖ a
    double-zero x = sym (retEq thom (u x +[ a ]ₖ u x))
      ∙ cong (invEq thom) (→∙Homogeneous≡ (isHomogeneousEM {G = G} d)
          (funExt λ y → sym (commutator-class x y)
                       ∙ funExt⁻ null (x , y)
                       ∙ sym (0ₖ-⌣ₖ {G'' = ring} a a (u y))))
      ∙ retEq thom (0ₖ a)
```
