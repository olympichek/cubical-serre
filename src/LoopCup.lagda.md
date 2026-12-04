# Cup powers on the loop space of the 3-sphere

A cocycle $u:S^2\to K(R,2)$ gives a degree-two class on $\Omega S^3$ by suspending $u$ and then looping the resulting map. We show that its *p*th cup power vanishes whenever $p>0$ and $p\cdot1_R=0$. The proof glues two fibre classes to a class on the contractible space of paths starting at the north pole of $S^3$.

```agda
{-# OPTIONS --lossy-unification #-}
module LoopCup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.CommRing.Base using (CommRing; CommRingStr; CommRing→Ring; CommRing→AbGroup)
open import Cubical.Algebra.Ring using (module RingTheory)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp.Properties using (toSusp)
open import Cubical.HITs.Susp.Base
open import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit
open import CupPower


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

Take the base to be a suspension. Its north fibre $N$ consists of loops at the north pole, and its south fibre $S$ of paths from north to south. Along the meridian at $a:A$, the transition map is $t(a,q)=q\mathbin{\cdot}\mathop{\mathrm{merid}}(a)$. To glue classes $x$ on $N$ and $y$ on $S$, the required equality on $A\times N$ is $\mathop{\mathrm{pr}}\nolimits_2^*x=t^*y$.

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

## The class on the loop space

Regard $S^3$ as the suspension of $S^2$. The equivalence $K(G,2)\simeq\Omega K(G,3)$ turns each value $u(a)$ into a loop. Sending both poles to zero and the meridian at $a$ to this loop defines `suspend-cocycle`. Its action on a loop at north, followed by the inverse equivalence, is `loop-cocycle`. Concatenation, path reversal, and the constant path become addition, negation, and zero in $K(G,2)$.

```agda
module _ {G : AbGroup ℓ-zero} (u : S₊ 2 → EM G 2) where
  suspend-cocycle : S₊ 3 → EM G 3
  suspend-cocycle = suspFun↑ (0ₖ {G = G} 3) (λ a → EM→ΩEM+1 {G = G} 2 (u a))

  loop-cocycle : Path (S₊ 3) north north → EM G 2
  loop-cocycle q = ΩEM+1→EM {G = G} 2 (cong suspend-cocycle q)

  loop-cocycle-∙ : (q r : Path (S₊ 3) north north)
    → loop-cocycle (q ∙ r) ≡ loop-cocycle q +[ 2 ]ₖ loop-cocycle r
  loop-cocycle-∙ q r = cong (ΩEM+1→EM {G = G} 2) (cong-∙ suspend-cocycle q r)
                     ∙ ΩEM+1→EM-hom {G = G} 2 (cong suspend-cocycle q) (cong suspend-cocycle r)

  loop-cocycle-sym : (q : Path (S₊ 3) north north)
    → loop-cocycle (sym q) ≡ -[ 2 ]ₖ loop-cocycle q
  loop-cocycle-sym q = ΩEM+1→EM-sym {G = G} 2 (cong suspend-cocycle q)

  loop-cocycle-refl : loop-cocycle refl ≡ 0ₖ {G = G} 2
  loop-cocycle-refl = ΩEM+1→EM-refl {G = G} 2


```

The suspension map $S^2\to\Omega S^3$ traverses the meridian at $a$ and returns along the basepoint meridian. If $u$ takes the basepoint to zero, the return path contributes a constant loop. Applying `loop-cocycle` therefore recovers $u(a)$.

```agda
  loop-cocycle-meridian : u (ptSn 2) ≡ 0ₖ {G = G} 2
    → (a : S₊ 2) → loop-cocycle (toSusp (S₊∙ 2) a) ≡ u a
  loop-cocycle-meridian based a =
      cong (ΩEM+1→EM {G = G} 2)
        (cong-∙ suspend-cocycle (merid a) (sym (merid (ptSn 2)))
         ∙ cong (λ z → EM→ΩEM+1 {G = G} 2 (u a) ∙ sym z)
                (cong (EM→ΩEM+1 {G = G} 2) based ∙ EM→ΩEM+1-0ₖ {G = G} 2)
         ∙ sym (rUnit _))
    ∙ Iso.ret (Iso-EM-ΩEM+1 {G = G} 2) (u a)


```

Write $c_N$ for the loop cocycle and $c_S$ for the same construction on paths from north to south. Appending a meridian gives the identity

$$
t^{\ast}[c_S]=\mathop{\mathrm{pr}}\nolimits_2^{\ast}[c_N]+\mathop{\mathrm{pr}}\nolimits_1^{\ast}[u].
$$

Suppose a cohomology operation $\Phi$ has positive output degree, commutes with pullback, and satisfies $\Phi(x+f^*[u])=\Phi(x)$ for every $f:X\to S^2$. Applying it to this identity gives the gluing condition for $\Phi[c_N]$ and $\Phi[c_S]$. The lemma `path-fibration-glue` now gives $\Phi[c_N]=0$.

```agda
  module _ {H : AbGroup ℓ-zero} (k : ℕ)
    (Φ : {X : Type₀} → coHom 2 G X → coHom (suc k) H X)
    (pullback : {X Y : Type₀} (f : X → Y) (x : coHom 2 G Y)
      → coHomFun {G = H} (suc k) f (Φ x) ≡ Φ (coHomFun {G = G} 2 f x))
    (translate : {X : Type₀} (f : X → S₊ 2) (x : coHom 2 G X)
      → Φ (x +[ 2 ]ₕ coHomFun {G = G} 2 f ∣ u ∣₂) ≡ Φ x)
    where
    loop-operation-zero : Φ ∣ loop-cocycle ∣₂ ≡ 0ₕ (suc k) {G = H}
    loop-operation-zero = path-fibration-glue {A = S₊ 2} {H = H} k
      (Φ ∣ loop-cocycle ∣₂) (Φ ∣ south-cocycle ∣₂)
      (pullback snd ∣ loop-cocycle ∣₂
       ∙ sym (translate fst (coHomFun {G = G} 2 snd ∣ loop-cocycle ∣₂))
       ∙ cong Φ (sym add-meridian)
       ∙ sym (pullback act ∣ south-cocycle ∣₂))
      where
      south-cocycle : Path (S₊ 3) north south → EM G 2
      south-cocycle q = ΩEM+1→EM {G = G} 2 (cong suspend-cocycle q)

      act : S₊ 2 × Path (S₊ 3) north north → Path (S₊ 3) north south
      act (a , q) = q ∙ merid a

      add-meridian : coHomFun {G = G} 2 act ∣ south-cocycle ∣₂
                   ≡ coHomFun {G = G} 2 snd ∣ loop-cocycle ∣₂ +[ 2 ]ₕ coHomFun {G = G} 2 fst ∣ u ∣₂
      add-meridian = cong ∣_∣₂ (funExt λ (a , q) →
          cong (ΩEM+1→EM {G = G} 2) (cong-∙ suspend-cocycle q (merid a))
        ∙ ΩEM+1→EM-hom {G = G} 2 (cong suspend-cocycle q) (EM→ΩEM+1 {G = G} 2 (u a))
        ∙ cong (λ x → loop-cocycle q +[ 2 ]ₖ x) (Iso.ret (Iso-EM-ΩEM+1 {G = G} 2) (u a)))


```

For $p>0$, take $\Phi(x)=x^p$. Its output degree $2p$ is positive. In the Agda signature the exponent is written as `suc p` to record this. Naturality and invariance under addition of a class pulled back from $S^2$ are exactly the [cup-power lemmas](CupPower.lagda.md).

```agda
module _ (R : CommRing ℓ-zero) where
  private
    G = CommRing→AbGroup R

  loop-cup-power-zero : (p : ℕ)
    → RingTheory.fromℕ (CommRing→Ring R) (suc p) ≡ CommRingStr.0r (snd R)
    → (u : S₊ 2 → EM G 2)
    → cupPower {R = R} (suc p) ∣ loop-cocycle {G = G} u ∣₂ ≡ 0ₕ (twice (suc p))
  loop-cup-power-zero p char u = loop-operation-zero {G = G} u {H = G} (suc (twice p))
    (cupPower {R = R} (suc p)) (cupPower-natural {R = R} (suc p))
    (λ f y → sphere-translation {R = R} (suc p) char f y ∣ u ∣₂)
```
