# Gluing over the path fibration

To show that a class on the loop space of a suspension vanishes, we glue it to a class on the paths from the north pole to the south pole. The glued class lives on the contractible space of paths starting at the north pole, so it is zero. This is how the [odd](OddSphere.lagda.md) and [even](EvenSphere.lagda.md) sphere arguments show that the *p*th power of a loop class vanishes.

```agda
{-# OPTIONS --lossy-unification #-}
module LoopCup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Ring using (module RingTheory)
open import Cubical.HITs.Susp.Base
open import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit
```

## Gluing over a suspension

For a path $m:z\to w$, transport in the family of paths out of $b$ sends $q:b\to z$ to $q\mathbin{\cdot}m:b\to w$. Thus an equality $f(q)=g(q\mathbin{\cdot}m)$ for each $q$ gives the dependent path needed to glue $f$ to $g$ along $m$. Path induction reduces this to the right unit law for concatenation.

```agda
private
  module _ {X T : Type₀} {b z : X} where
    glue-path : {w : X} (m : z ≡ w) (f : b ≡ z → T) (g : b ≡ w → T)
      → ((q : b ≡ z) → f q ≡ g (q ∙ m))
      → PathP (λ i → b ≡ m i → T) f g
    glue-path = J (λ w m → (f : b ≡ z → T) (g : b ≡ w → T)
                         → ((q : b ≡ z) → f q ≡ g (q ∙ m))
                         → PathP (λ i → b ≡ m i → T) f g)
                  (λ f g h → funExt λ q → h q ∙ cong g (sym (rUnit q)))
```

Take the base to be a suspension. Its north fibre $N$ consists of loops at the north pole, and its south fibre $S$ of paths from north to south. Along the meridian at $a:A$, the transition map is $t(a,q)=q\mathbin{\cdot}\mathop{\mathrm{merid}}(a)$. To glue classes $x$ on $N$ and $y$ on $S$, the required equality on $A\times N$ is $\mathop{\mathrm{pr}}\nolimits_2^{\ast}x=t^{\ast}y$.

On cocycle representatives this equality gives a mere homotopy. The conclusion $x=0$ is a proposition, so we may use the homotopy to define `section` by suspension elimination. Shortening each path contracts the total space to the constant path at north. It follows that $x$ factors in cohomology through a point, whose positive-degree cohomology is zero.

```agda
module _ {A : Type₀} {H : AbGroup ℓ-zero} (k : ℕ) where
  private
    N = Path (Susp A) north north
    S = Path (Susp A) north south

    act : A × N → S
    act (a , q) = q ∙ merid a


  path-fibration-glue : (x : coHom (suc k) H N) (y : coHom (suc k) H S)
    → coHomFun {G = H} (suc k) snd x ≡ coHomFun {G = H} (suc k) act y
    → x ≡ 0ₕ (suc k) {G = H}
  path-fibration-glue = ST.elim2
    (λ x y → isSetΠ λ _ → isProp→isSet (squash₂ _ _))
    λ f g eq → PT.rec (squash₂ _ _) (glue f g) (Iso.fun PathIdTrunc₀Iso eq)
    where
    glue : (f : N → EM H (suc k)) (g : S → EM H (suc k))
      → (λ aq → f (snd aq)) ≡ (λ aq → g (act aq))
      → ∣ f ∣₂ ≡ 0ₕ (suc k) {G = H}
    glue f g eq = cong ∣_∣₂ (funExt λ q i → section (q (~ i)) (λ j → q (~ i ∧ j)))
                ∙ cong (coHomFun {G = H} (suc k) (λ (_ : N) → tt)) constant-zero
      where
      section : (z : Susp A) → north ≡ z → EM H (suc k)
      section north = f
      section south = g
      section (merid a i) = glue-path (merid a) f g (λ q → funExt⁻ eq (a , q)) i

      constant-zero : ∣ (λ (_ : Unit) → f refl) ∣₂ ≡ 0ₕ (suc k) {G = H}
      constant-zero = isContr→isProp (isContr-Hⁿ⁺¹[Unit,G] {G = H} k) _ _
```
