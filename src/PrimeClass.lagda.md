# A nonzero homotopy class in degree $2p$

Fix a prime $p$. We will produce a nonidentity class in $\pi_{2p}(S^2)$ by studying the last cell of $\mathbb{CP}^p$. Its attaching sphere is $S^{2p-1}$, so a map from that sphere to $\Omega S^3$ represents a class in precisely the required degree on $S^3$.

```agda
{-# OPTIONS --lossy-unification #-}
module PrimeClass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Algebra.CommRing.Base using (CommRing→AbGroup)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; 0ₕ)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Fin using (fzero)
open import Cubical.Data.Nat using (ℕ; suc; _+_; doubleℕ)
open import Cubical.Data.Nat.Order using (<-suc; ≤-refl)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.HITs.S2.Base using (S²∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π; 1π)
open import Cubical.Relation.Nullary using (¬_)
open import Primes using (IsPrime)
open import Residues using (residueRing; residueField; residue-characteristic)
open import Projective using (CP; include)
open import Extension using (LoopsS³; bottomSphere)
open import Obstruction using (attaching-class)
open import Hopf using (Hopf-nonzero)
open import CupPower using (cupPower; cupPower-natural)
open import ProjectiveCup using (module ProjectivePowers)
open import LoopCup using (loop-cocycle; loop-cup-power-zero)
import BottomClass
open import Stages using (stage)

```

Write $p=r+2$ and $n=p-1$. The [projective-stage induction](Stages.lagda.md) gives the mere existence of a map $g:\mathbb{CP}^n\to\Omega S^3$ detected by its restriction to the bottom sphere. The coefficient ring `R` is $\mathbb F_p$, and `u` represents the degree-two loop class with those coefficients. Each such $g$ will yield a nonzero homotopy class. Since the conclusion is also propositionally truncated, `PT.map` suffices to pass from the existence of $g$ to the existence of the class.

```agda
prime-class : (r : ℕ) → IsPrime (2 + r)
  → PT.∥ Σ[ x ∈ π (4 + doubleℕ r) S²∙ ] ¬ (x ≡ 1π (4 + doubleℕ r) {A = S²∙}) ∥₁
prime-class r prime = PT.map nonzero (stage n prime r <-suc)
  where
  n = suc r
  R = residueRing n
  G = CommRing→AbGroup R
  module B = BottomClass.BottomClass n
  module P = ProjectivePowers n (residueField n prime)
  u = loop-cocycle {G = G} B.generator

```

Restrict $g$ to the attaching sphere of $\mathbb{CP}^p$. If the resulting based class were trivial, a nullhomotopy would extend $g$ to a map $h:\mathbb{CP}^p\to\Omega S^3$. The [attaching-class construction](Obstruction.lagda.md) therefore asks us to rule out every such $h$. The [Hopf fibration](Hopf.lagda.md) then carries the nonidentity class from $S^3$ to $S^2$.

```agda
  nonzero : (Σ[ g ∈ (CP n → LoopsS³) ] ¬ (B.value (g ∘ bottomSphere r) ≡ fzero))
    → Σ[ x ∈ π (4 + doubleℕ r) S²∙ ] ¬ (x ≡ 1π (4 + doubleℕ r) {A = S²∙})
  nonzero (g , detected) = Hopf-nonzero (suc (doubleℕ r))
    (attaching-class n g obstruction)
    where
    obstruction : (h : CP (suc n) → LoopsS³) → ((x : CP n) → h (include n x) ≡ g x) → ⊥
    obstruction h restrict = P.powerNonzero class class-nonzero (suc n) ≤-refl power-zero
      where
      class : coHom 2 G (CP (suc n))
      class = ∣ u ∘ h ∣₂

```

Consider the pullback $x=h^{\ast}[u]\in H^2(\mathbb{CP}^p;\mathbb F_p)$. If $x=0$, its restriction to the bottom sphere is zero. But $h$ restricts to $g$ on the preceding stage, so this restriction has the nonzero coefficient recorded by `detected`. It follows that $x\ne0$, and the [projective cup-power calculation](ProjectiveCup.lagda.md) gives $x^p\ne0$.

```agda
      class-nonzero : ¬ class ≡ 0ₕ 2 {G = G}
      class-nonzero trivial = detected (B.valueZero (g ∘ bottomSphere r)
        (cong ∣_∣₂ (funExt (λ z → cong u (sym (restrict (bottomSphere r z)))))
         ∙ cong (coHomFun {G = G} 2 (bottomSphere (suc r))) trivial))

```

Naturality gives a second calculation of the same power. The [loop-space calculation](LoopCup.lagda.md) gives $[u]^p=0$, so $x^p=h^{\ast}([u]^p)=0$. These are the two conclusions combined by `obstruction`.

```agda
      power-zero : cupPower {R = R} (suc n) class ≡ 0ₕ (doubleℕ (suc n)) {G = G}
      power-zero = sym (cupPower-natural {R = R} (suc n) h ∣ u ∣₂)
        ∙ cong (coHomFun {G = G} (doubleℕ (suc n)) h)
            (loop-cup-power-zero R n (residue-characteristic n) B.generator)
```
