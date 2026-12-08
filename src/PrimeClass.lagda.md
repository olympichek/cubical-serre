# A nonzero homotopy class in degree $2p$

Fix a prime $p$. We will produce a nonidentity class in $\pi_{2p}(S^2)$ by studying the last cell of $\mathbb{CP}^p$. Its attaching sphere is $S^{2p-1}$, so a map from that sphere to $\Omega S^3$ represents a class in precisely the required degree on $S^3$.

```agda
{-# OPTIONS --lossy-unification #-}
module PrimeClass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; doubleℕ; +-zero; ·-identityʳ)
open import Cubical.Data.Nat.Order using (_≤_; <-suc; ≤-refl)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.HITs.S2.Base using (S²∙)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π; 1π)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Relation.Nullary using (¬_)
open import Primes using (IsPrime)
open import Projective using (CP; include)
open import Obstruction using (attaching-class)
open import Hopf using (Hopf-nonzero)
open import OddSphere using (oddLoopClass)
open import Spheres using (module ClassStages)
open import Tower using (height; includes)
```

Write $p=r+2$ and $n=p-1$. The [loop class](OddSphere.lagda.md) on $\Omega S^3$ has degree $2$, so the top cell in the [projective stages](Spheres.lagda.md) is the bottom sphere $\mathbb{CP}^1$. Below the prime, the stages give the mere existence of a map $g:\mathbb{CP}^n\to\Omega S^3$ detected by its restriction to that sphere. The stage of index $m$ lives on $\mathbb{CP}^{m+0+1}$, so we take $m=r$. Each such $g$ will yield a nonzero homotopy class. Since the conclusion is also propositionally truncated, `PT.map` suffices to pass from the existence of $g$ to the existence of the class.

```agda
prime-class : (r : ℕ) → IsPrime (2 + r)
  → PT.∥ Σ[ x ∈ π (4 + doubleℕ r) S²∙ ] ¬ (x ≡ 1π (4 + doubleℕ r) {A = S²∙}) ∥₁
prime-class r prime = PT.map nonzero (C.stagesBelow r <-suc)
  where
  n = suc r
  module C = ClassStages 1 0 n prime (oddLoopClass 0 n prime)
  L = typ (Ω (S₊∙ 3))
  i = height 0 r
```

Restrict $g$ to the attaching sphere of $\mathbb{CP}^p$. If the resulting based class were trivial, a nullhomotopy would extend $g$ to a map $h:\mathbb{CP}^p\to\Omega S^3$. The [attaching-class construction](Obstruction.lagda.md) therefore asks us to rule out every such $h$. Such an $h$ restricts to the same map on $\mathbb{CP}^1$ as $g$, so it would be a stage of index $n$ on $\mathbb{CP}^p$. Since $p\cdot1\le p$, the stages exclude it. The [Hopf fibration](Hopf.lagda.md) then carries the nonidentity class from $S^3$ to $S^2$. Its degree is $2i+2$ with $i=r+0+1$, which equals $2p$.

```agda
  nonzero : C.Stage r → Σ[ x ∈ π (4 + doubleℕ r) S²∙ ] ¬ (x ≡ 1π (4 + doubleℕ r) {A = S²∙})
  nonzero (g , f , restrict , detected) =
    subst (λ d → Σ[ x ∈ π d S²∙ ] ¬ (x ≡ 1π d {A = S²∙}))
      (cong (λ t → 4 + doubleℕ t) (+-zero r))
      (Hopf-nonzero (suc (doubleℕ (r + 0))) (attaching-class (S₊∙ 3) i g obstruction))
    where
    bound : suc n · 1 ≤ suc (n + 0)
    bound = subst2 _≤_ (sym (·-identityʳ (suc n))) (cong suc (sym (+-zero n))) ≤-refl

    obstruction : (h : CP (suc i) → L) → ((x : CP i) → h (include i x) ≡ g x) → ⊥
    obstruction h ext = C.noStage n bound
      (h , f , funExt (λ x → ext (includes 0 r x) ∙ funExt⁻ restrict x) , detected)
```
