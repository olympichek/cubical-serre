# A twisted class on the loop space of a suspension

Let $u:A\to K(R,a)$ be a cocycle of odd degree $a$ with $[u]^2=0$. On $\Omega\Sigma A$ the class obtained by suspending and looping $u$ has odd degree, so its powers carry no information. We construct instead a class of degree $2a$ and show that its *p*th cup power vanishes whenever $p\cdot 1_R=0$. The class is defined by transport in a family over $\Sigma A$ whose fibre is $K(R,a)\times K(R,2a)$.

```agda
{-# OPTIONS --lossy-unification #-}
module TwistedClass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat
  using (ℕ; zero; suc; discreteℕ; isEvenT; isOddT; module PlusBis)
  renaming (_+_ to _+ℕ_; _·_ to _·ℕ_)
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.CommRing.Base
  using (CommRing; CommRingStr; CommRing→Ring; CommRing→AbGroup)
open import Cubical.Algebra.Ring using (Ring; RingStr; module RingTheory)
open import Cubical.Algebra.DirectSum.DirectSumHIT.Base using (base; base-neutral)
open import Cubical.Algebra.DirectSum.DirectSumHIT.Properties
  using (module DecIndec-BaseProperties)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using (_⌣ₖ_)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHom; coHomGr; coHomFun; _+ₕ_; -ₕ_; 0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.RingStructure using (H*R)
open import CupPower using (cup-natural)
open import GradedPower using (gradedPower; gradedPower-natural; graded-translation)
open import LoopCup using (path-fibration-glue)

open PlusBis
```

## Two algebraic lemmas

In an Eilenberg–MacLane space, adding and then subtracting the same element returns the original element, in either order. These cancellations follow from associativity and the inverse laws.

```agda
module _ {G : AbGroup ℓ-zero} (k : ℕ) where
  plusMinus : (b c : EM G k) → (b +[ k ]ₖ c) -[ k ]ₖ c ≡ b
  plusMinus b c = sym (assocₖ k b c (-[ k ]ₖ c))
                ∙ cong (λ z → b +[ k ]ₖ z) (rCancelₖ k c) ∙ rUnitₖ k b

  minusPlus : (b c : EM G k) → (b -[ k ]ₖ c) +[ k ]ₖ c ≡ b
  minusPlus b c = sym (assocₖ k b (-[ k ]ₖ c) c)
                ∙ cong (λ z → b +[ k ]ₖ z) (lCancelₖ k c) ∙ rUnitₖ k b
```

In a ring, suppose $u^2=0$ and $xu=-ux$. Then $(xu)(xu)=x\mspace{2mu}(ux)\mspace{2mu}u=-x\mspace{2mu}(xu)\mspace{2mu}u=-x\mspace{2mu}x\mspace{2mu}u^2=0$.

```agda
private
  module Anti {ℓ} (S : Ring ℓ) where
    open RingStr (snd S)
    open RingTheory S

    anti-square : (x u : fst S) → u · u ≡ 0r → x · u ≡ - (u · x)
      → (x · u) · (x · u) ≡ 0r
    anti-square x u square anti =
        sym (·Assoc x u (x · u))
      ∙ cong (x ·_)
          ( ·Assoc u x u
          ∙ cong (_· u) (sym (-Idempotent (u · x)) ∙ cong -_ (sym anti))
          ∙ -DistL· (x · u) u
          ∙ cong -_ (sym (·Assoc x u u) ∙ cong (x ·_) square ∙ 0RightAnnihilates x)
          ∙ 0Selfinverse)
      ∙ 0RightAnnihilates x
```

## The twisted family

Write $a=a'+1$ and $d=2a$, and let $F=K(R,a)\times K(R,d)$. For $x:A$ the shear

$$
\varphi_x(s,t)=(s+u(x),\mspace{3mu}t+s\smile u(x))
$$

is an equivalence of $F$. Its inverse subtracts $u(x)$ from the first coordinate and then subtracts the corresponding cup product from the second.

```agda
module Twisted (R : CommRing ℓ-zero) (a' : ℕ) {A : Type₀}
  (u : A → EM (CommRing→AbGroup R) (suc a')) where
  private
    G = CommRing→AbGroup R
    ring = CommRing→Ring R
    a = suc a'
    d = a +' a

    cup : EM G a → EM G a → EM G d
    cup s t = _⌣ₖ_ {G'' = ring} {n = a} {m = a} s t

  Fibre : Type₀
  Fibre = EM G a × EM G d

  shear : A → Fibre → Fibre
  shear x (s , t) = (s +[ a ]ₖ u x) , (t +[ d ]ₖ cup s (u x))

  private
    unshear : A → Fibre → Fibre
    unshear x (s , t) = (s -[ a ]ₖ u x) , (t -[ d ]ₖ cup (s -[ a ]ₖ u x) (u x))

    shear-unshear : (x : A) (v : Fibre) → shear x (unshear x v) ≡ v
    shear-unshear x (s , t) i =
      minusPlus a s (u x) i , minusPlus d t (cup (s -[ a ]ₖ u x) (u x)) i

    unshear-shear : (x : A) (v : Fibre) → unshear x (shear x v) ≡ v
    unshear-shear x (s , t) =
        (λ i → (plusMinus a s (u x) i)
             , ((t +[ d ]ₖ cup s (u x)) -[ d ]ₖ cup (plusMinus a s (u x) i) (u x)))
      ∙ (λ i → s , plusMinus d t (cup s (u x)) i)

  shearEquiv : A → Fibre ≃ Fibre
  shearEquiv x = isoToEquiv (iso (shear x) (unshear x) (shear-unshear x) (unshear-shear x))
```

Glue two copies of $F$ over the poles of $\Sigma A$ by letting the meridian at $x$ act through $\varphi_x$. Transporting the point $(0,0)$ along a path $q$ from the north pole gives a point `track q` of the fibre at its endpoint. Transport along a composite path is the composite of the transports, and transport along the meridian at $x$ is $\varphi_x$ by univalence.

```agda
  Twist : Susp A → Type₀
  Twist north = Fibre
  Twist south = Fibre
  Twist (merid x i) = ua (shearEquiv x) i

  start : Fibre
  start = 0ₖ a , 0ₖ d

  track : (z : Susp A) → north ≡ z → Twist z
  track z q = subst Twist q start

  track-∙ : {z w : Susp A} (q : north ≡ z) (r : z ≡ w)
    → track w (q ∙ r) ≡ subst Twist r (track z q)
  track-∙ q r = substComposite Twist q r start

  along-merid : (x : A) (v : Fibre) → subst Twist (merid x) v ≡ shear x v
  along-merid x v = uaβ (shearEquiv x) v

  track-merid : (x : A) (q : north ≡ north)
    → track south (q ∙ merid x) ≡ shear x (track north q)
  track-merid x q = track-∙ q (merid x) ∙ along-merid x (track north q)
```

The first coordinate of `track` on loops is the usual class of degree $a$, which we call `linear`. The second coordinate is the new class of degree $2a$. We write `north-class` for it on loops and `south-class` for the same construction on paths from north to south. The constant loop has trivial transport, so `north-class` vanishes there.

```agda
  linear : Path (Susp A) north north → EM G a
  linear q = fst (track north q)

  north-class : Path (Susp A) north north → EM G d
  north-class q = snd (track north q)

  south-class : Path (Susp A) north south → EM G d
  south-class q = snd (track south q)

  north-class-refl : north-class refl ≡ 0ₖ d
  north-class-refl = cong snd (transportRefl start)
```

## Vanishing of the *p*th power

Let $t(x,q)=q\cdot\mathop{\mathrm{merid}}(x)$ be the transition map of the based path fibration, and write $y_N$, $y_S$ and $\ell$ for the three classes above. Reading off the second coordinate of `track-merid` gives

$$
t^{\ast}y_S=\mathop{\mathrm{pr}}\nolimits_2^{\ast}y_N+\mathop{\mathrm{pr}}\nolimits_2^{\ast}\ell\smile\mathop{\mathrm{pr}}\nolimits_1^{\ast}[u].
$$

Call the last term $z$. It is a product of two classes $X$ and $U$ of odd degree $a$ with $U^2=0$, pulled back from $[u]^2=0$. Graded commutativity gives $XU=-UX$ in the total cohomology ring, so $z^2=0$ by the ring lemma above. Both $z$ and the pullback of $y_N$ have the even degree $d$.

```agda
  module _ (a-odd : isOddT a) (d-even : isEvenT d)
    (square : ∣ u ∣₂ ⌣[ R ]C ∣ u ∣₂ ≡ 0ₕ d {G = G})
    (p : ℕ) (char : RingTheory.fromℕ ring (suc p) ≡ RingStr.0r (snd ring)) where
    private
      N = Path (Susp A) north north
      S = Path (Susp A) north south
      E = A × N

      act : E → S
      act (x , q) = q ∙ merid x

      X U : coHom a G E
      X = coHomFun {G = G} a snd ∣ linear ∣₂
      U = coHomFun {G = G} a fst ∣ u ∣₂

      z : coHom d G E
      z = X ⌣[ R ]C U

      total = H*R ring E
      module T = RingStr (snd total)
      module component = DecIndec-BaseProperties ℕ discreteℕ
        (λ k → coHom k G E) (λ k → coHomGr k G E .snd)

      U-square : base a U T.· base a U ≡ T.0r
      U-square = cong (base d)
          (sym (cup-natural {R = R} a a fst ∣ u ∣₂ ∣ u ∣₂)
           ∙ cong (coHomFun {G = G} d fst) square)
        ∙ base-neutral d

      anticommute : base a X T.· base a U ≡ T.- (base a U T.· base a X)
      anticommute =
          (λ i → base (+'-comm a a (~ i)) (comm⌣Dep {G'' = R} a a X U i))
        ∙ cong (base d) (-ₕ^[ a · a ]-odd (a-odd , a-odd) (U ⌣[ R ]C X))

      z-square : z ⌣[ R ]C z ≡ 0ₕ (d +' d) {G = G}
      z-square = component.base-inj
        (Anti.anti-square total (base a X) (base a U) U-square anticommute
         ∙ sym (base-neutral (d +' d)))

      add-meridian : coHomFun {G = G} d act ∣ south-class ∣₂
                   ≡ coHomFun {G = G} d snd ∣ north-class ∣₂ +ₕ z
      add-meridian = cong ∣_∣₂ (funExt λ e → cong snd (track-merid (fst e) (snd e)))
```

The [translation lemma](GradedPower.lagda.md) now gives $(\mathop{\mathrm{pr}}\nolimits_2^{\ast}y_N+z)^p=(\mathop{\mathrm{pr}}\nolimits_2^{\ast}y_N)^p$. By naturality the *p*th powers of $y_N$ and $y_S$ therefore agree over the equator. The [gluing lemma for the path fibration](LoopCup.lagda.md) shows that such a class of positive degree is zero.

```agda
    twisted-power-zero : gradedPower {R = R} d (suc p) ∣ north-class ∣₂
                       ≡ 0ₕ (suc p ·ℕ d) {G = G}
    twisted-power-zero = path-fibration-glue {A = A} {H = G} (suc (a' +ℕ a') +ℕ p ·ℕ d)
      (gradedPower {R = R} d (suc p) ∣ north-class ∣₂)
      (gradedPower {R = R} d (suc p) ∣ south-class ∣₂)
      ( gradedPower-natural {R = R} d (suc p) snd ∣ north-class ∣₂
      ∙ sym (graded-translation {R = R} d d-even (suc p) char
               (coHomFun {G = G} d snd ∣ north-class ∣₂) z z-square)
      ∙ cong (gradedPower {R = R} d (suc p)) (sym add-meridian)
      ∙ sym (gradedPower-natural {R = R} d (suc p) act ∣ south-class ∣₂))
```
