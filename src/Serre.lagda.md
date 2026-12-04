# Serre nonvanishing for the 2-sphere

For every bound $N$, some homotopy group $\pi_k(S^2)$ with $k>N$ contains a class distinct from the identity. We obtain such a degree by choosing a prime $p>N$ and exhibiting nonvanishing in degree $2p$. As a consequence, $S^2$ has no finite h-level.

```agda
module Serre where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Empty as ⊥ using (isProp⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc; doubleℕ; _+_; +-zero)
open import Cubical.Data.Nat.Order
  using (_<_; _≤_; <-weaken; <≤-trans; zero-≤; ≤-suc; suc-≤-suc; ¬-<-zero; <-irrefl)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; ∃-syntax)
open import Cubical.HITs.S2.Base using (S²; S²∙)
open import Cubical.HITs.SetTruncation using (isContr→isContrSetTrunc)
open import Cubical.Homotopy.Group.Base using (π; 1π; hLevΩ+)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
open import Primes using (primeAbove)
open import PrimeClass using (prime-class)
```

In the statement below, `1π` is the identity class. The outer existential is propositionally truncated. For each bound we prove the existence of a degree and a nonidentity class together.

```agda
SerreNonvanishing : Type₀
SerreNonvanishing =
  (N : ℕ) → ∃[ k ∈ ℕ ] ((N < k) × (Σ[ x ∈ π k S²∙ ] ¬ (x ≡ 1π k {A = S²∙})))
```

## Nonvanishing in degree $2p$

Fix a prime $p$ and start with the suspension map $S^2\to\Omega S^3$. We seek a map $g:\mathbb{CP}^{p-1}\to\Omega S^3$ whose restriction to the bottom $S^2$ still has nonzero degree modulo $p$. At the step attaching the $2m$-cell, the projective power map $\psi_q$ acts by degree $q$ on the bottom sphere and by $q^m$ on the attaching sphere. Thus the pointwise product

$$
g^{q^m}\cdot(g\circ\psi_q)^{-1}
$$

is null on the attaching sphere and extends over the cell. Its bottom degree is the old degree multiplied by $q^m-q$. For $2\le m<p$, the polynomial $X^m-X$ has at most $m$ roots in $\mathbb F_p$, so we can choose $q$ with this factor nonzero. [Degrees of the power maps](JoinDegree.lagda.md) · [Extension over one cell](Extension.lagda.md) · [Induction through the stages](Stages.lagda.md)

The next attaching map gives a composite $S^{2p-1}\to\mathbb{CP}^{p-1}\to\Omega S^3$. A nullhomotopy would extend $g$ to $h:\mathbb{CP}^p\to\Omega S^3$. Let $u\in H^2(\Omega S^3;\mathbb F_p)$ be the class used to measure the bottom degree. The restriction of $h^*u$ to the bottom sphere is nonzero. The Gysin sequence of the tautological circle bundle then gives $(h^*u)^p\ne0$. [The bottom coefficient](BottomClass.lagda.md) · [Cup powers on projective space](ProjectiveCup.lagda.md)

On $\Omega S^3$, the *p*th power of $u$ vanishes. The transition between the two hemispheres of the based path fibration adds a class from $S^2$ to the loop class. That added class has square zero, and the remaining mixed term in the *p*th power has coefficient $p$. The powers therefore agree over the equator and glue to a positive-degree class on the contractible based path space. Naturality would give $(h^{\ast}u)^p=h^{\ast}(u^p)=0$, a contradiction. The composite therefore represents a nonidentity class in $\pi_{2p}(S^3)$, and the Hopf fibration carries it to $\pi_{2p}(S^2)$. [Vanishing on the loop space](LoopCup.lagda.md) · [The nonzero class](PrimeClass.lagda.md)

For example, take $p=3$. Extending from $\mathbb{CP}^1$ to $\mathbb{CP}^2$ with $q=2$ multiplies the bottom degree by $2^2-2=2$, still nonzero modulo $3$. The next attaching sphere is $S^5$, so the obstruction to extending over $\mathbb{CP}^3$ gives a nonidentity class in $\pi_6(S^2)$. Serre's classical calculation further identifies the $p$-primary component of $\pi_{2p}(S^3)$ with $\mathbb Z/p$. [Serre, Chapter IV, Proposition 7](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Classes.pdf#page=27)

Finally, `primeAbove` supplies $p>N$. Every prime has the form $2+r$, and `prime-class` gives a witness in degree $2p$. Since $N<p\le 2p$, this degree satisfies the required strict bound. [Primes above a bound](Primes.lagda.md)

```agda
serreNonvanishing : SerreNonvanishing
serreNonvanishing N with primeAbove N
... | zero , above , prime = ⊥.rec (¬-<-zero above)
... | suc zero , above , prime = ⊥.rec (<-irrefl (fst prime))
... | p@(suc (suc r)) , above , prime =
  PT.map (λ witness → doubleℕ p , <≤-trans above (≤double p) , witness)
         (prime-class r prime)
  where
  ≤double : (n : ℕ) → n ≤ doubleℕ n
  ≤double zero = zero-≤
  ≤double (suc n) = suc-≤-suc (≤-suc (≤double n))
```

## No finite truncation level

Suppose $S^2$ has h-level $n$. For every $k\ge n$ it also has h-level $k$, so its $k$-fold loop space is contractible by `hLevΩ+`. Set-truncating that space gives a contractible $\pi_k(S^2)$. But `serreNonvanishing n` supplies a degree $k>n$ with a class distinct from the identity. Since the conclusion is the empty proposition, we can use the merely existing witness in the proof.

```agda
S²-has-no-finite-h-level : (n : HLevel) → ¬ isOfHLevel n S²
S²-has-no-finite-h-level n level-n =
  PT.rec isProp⊥ (λ (k , n<k , x , nonzero) →
    nonzero (isContr→isProp (contractible-π k (<-weaken n<k)) x (1π k {A = S²∙})))
    (serreNonvanishing n)
  where
  contractible-π : (k : ℕ) → n ≤ k → isContr (π k S²∙)
  contractible-π k (gap , gap+n≡k) =
    isContr→isContrSetTrunc (hLevΩ+ {A = S²∙} 0 k level-k+0)
    where
    level-k+0 : isOfHLevel (k + 0) S²
    level-k+0 = subst (λ j → isOfHLevel j S²)
                      (gap+n≡k ∙ sym (+-zero k)) (isOfHLevelPlus gap level-n)

S²-not-truncated : (n : HLevel) → ¬ isOfHLevel n S²
S²-not-truncated = S²-has-no-finite-h-level
```
