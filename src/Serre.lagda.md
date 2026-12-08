# Serre nonvanishing for spheres

Let ${N\ge2}$ and let $p$ be a prime, odd if $N$ is even. Then one of finitely many explicit homotopy groups $\pi_k(S^N)$, all in degrees from $2p$ up to a multiple of $p$, contains a class distinct from the identity, and we compute which. Letting $p$ grow shows that the homotopy groups of $S^N$ do not vanish above any bound, so $S^N$ has no finite h-level. For $S^3$ the only candidate degree is $2p$, and the Hopf fibration carries the class to $\pi_{2p}(S^2)$.

```agda
{-# OPTIONS --lossy-unification #-}
module Serre where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (Pointed; typ)
open import Cubical.Data.Empty as ⊥ using (isProp⊥)
open import Cubical.Data.Nat
  using (ℕ; zero; suc; predℕ; doubleℕ; _+_; _·_; +-zero; 0≡m·0)
open import Cubical.Data.Nat.Order
  using (_<_; _≤_; <-weaken; ≤<-trans; <≤-trans; ≤-trans; ≤0→≡0;
         ≤SumLeft; ≤SumRight; ¬-<-zero; <-irrefl)
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.HITs.S2.Base using (S²∙)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.SetTruncation using (isContr→isContrSetTrunc)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.Homotopy.Group.Base using (π; 1π; hLevΩ+)
open import Cubical.Relation.Nullary using (¬_)
open import Doubling using (≤double)
open import EvenSphere using (evenLoopClass)
open import FiniteSearch using (search)
open import Hopf using (Hopf-nonzero)
open import LoopClass using (LoopClass)
open import OddSphere using (oddLoopClass)
open import Primes using (IsPrime; primeAbove)
open import SphereGroups using (sphereGroup)
open import Spheres using (loopClass-contradiction)
```

The sphere $S^N$ is `S₊ (2 + N)`. A homotopy group is nonvanishing if it merely contains a class distinct from the identity `1π`.

```agda
Nonvanishing : ℕ → Pointed ℓ-zero → Type₀
Nonvanishing k A = ∥ Σ[ x ∈ π k A ] ¬ (x ≡ 1π k {A = A}) ∥₁
```

## Nonvanishing in degrees determined by a prime

Fix a prime $p$. The argument needs a class $b$ of even degree ${2(j+1)}$ on $\Omega S^N$ with coefficients in $\mathbb F_p$, such that ${b^p=0}$ and such that $b$ is nonzero on some map ${S^{2(j+1)}\to\Omega S^N}$. For odd ${N=2i+3}$ we take ${j=i}$, so $b$ has degree ${N-1}$. The class comes from the fundamental class of $S^{N-1}$, its *p*th power vanishes by gluing over the path fibration, and it is nonzero on the suspension map. For even ${N=2i+2}$ that class has odd degree, and we take ${j=2i}$, so $b$ has degree ${2(N-1)}$. Transport in a family over $S^N$ with fibre ${K(\mathbb F_p,N-1)\times K(\mathbb F_p,2N-2)}$, twisted by the cup product, defines a class of this degree. Appending a meridian changes it by a class of square zero, so its *p*th power vanishes again. On the commutator of two suspension maps, a map ${S^{N-1}\wedge S^{N-1}\to\Omega S^N}$, it restricts to twice a generator, which is nonzero when $p$ is odd. [The loop class](LoopClass.lagda.md) · [Odd spheres](OddSphere.lagda.md) · [The twisted class](TwistedClass.lagda.md) · [The commutator](Samelson.lagda.md) · [Even spheres](EvenSphere.lagda.md)

Collapsing $\mathbb{CP}^j$ inside $\mathbb{CP}^{j+1}$ leaves the top cell $S^{2(j+1)}$, so the detecting map gives a map ${\mathbb{CP}^{j+1}\to\Omega S^N}$. We extend it over the higher cells, keeping the map on $S^{2(j+1)}$ through which its restriction to $\mathbb{CP}^{j+1}$ factors. At the cell of dimension ${2i+2}$ the power map $\psi_q$ has degree $q^{i+1}$ on the attaching sphere and $q^{j+1}$ on $S^{2(j+1)}$, so the extension multiplies the value of $b$ by ${q^{i+1}-q^{j+1}}$. Some $q$ keeps this nonzero modulo $p$ as long as ${i-j<p-1}$. [The top cell](ProjectiveCell.lagda.md) · [Values on a sphere](SphereValue.lagda.md) · [The stages](Tower.lagda.md)

Past that range we need the attaching maps themselves to be null. Up to $\mathbb{CP}^{p(j+1)}$ their classes lie in the groups $\pi_k(S^N)$ with ${k=2(p+j+r)}$ and ${0\le r\le(p-1)j}$. If all of these groups were trivial, we would reach a map ${h:\mathbb{CP}^{p(j+1)}\to\Omega S^N}$. The collapse is injective on $H^{2(j+1)}$, so ${h^{\ast}b\ne0}$, and the Gysin sequence gives ${(h^{\ast}b)^p\ne0}$. This contradicts ${b^p=0}$. [Injectivity of the collapse](TopCell.lagda.md) · [Cup powers of even degree](GradedPower.lagda.md) · [Higher powers on projective space](ProjectivePower.lagda.md) · [Projective stages from a loop class](Spheres.lagda.md)

Each group $\pi_k(S^N)$ with ${k\ge1}$ is [trivial or nontrivial](SphereGroups.lagda.md), by the Serre finiteness theorem. Since the candidate groups are not all trivial, a [search through them](FiniteSearch.lagda.md) finds an index $r$ whose group is nonvanishing. The index itself is computed, and only the class is propositionally truncated.

```agda
classNonvanishing : (N j n : ℕ) → IsPrime (suc n) → LoopClass N j n
  → Σ[ r ∈ ℕ ] (r ≤ n · j) × Nonvanishing (doubleℕ (suc n + j + r)) (S₊∙ (2 + N))
classNonvanishing N j n prime class =
  search {P = λ r → isContr (π (doubleℕ (suc n + j + r)) (S₊∙ (2 + N)))}
         {Q = λ r → Nonvanishing (doubleℕ (suc n + j + r)) (S₊∙ (2 + N))}
    (n · j) (λ r _ → sphereGroup N (suc (doubleℕ (n + j + r))))
    (loopClass-contradiction N j n prime class)
```

For an odd sphere $S^{2i+3}$ every prime works, and the candidate degrees are ${2(p+i+r)}$ with ${r\le(p-1)i}$.

```agda
OddSphereNonvanishing : Type₀
OddSphereNonvanishing = (i p : ℕ) → IsPrime p
  → Σ[ r ∈ ℕ ] (r ≤ predℕ p · i) × Nonvanishing (doubleℕ (p + i + r)) (S₊∙ (3 + doubleℕ i))

oddSphereNonvanishing : OddSphereNonvanishing
oddSphereNonvanishing i zero prime = ⊥.rec (¬-<-zero (<-weaken (fst prime)))
oddSphereNonvanishing i (suc n) prime =
  classNonvanishing (suc (doubleℕ i)) i n prime (oddLoopClass i n prime)
```

For an even sphere $S^{2i+2}$ the prime must be odd, and the candidate degrees are ${2(p+2i+r)}$ with ${r\le 2(p-1)i}$.

```agda
EvenSphereNonvanishing : Type₀
EvenSphereNonvanishing = (i p : ℕ) → IsPrime p → 2 < p
  → Σ[ r ∈ ℕ ] (r ≤ predℕ p · doubleℕ i)
      × Nonvanishing (doubleℕ (p + doubleℕ i + r)) (S₊∙ (2 + doubleℕ i))

evenSphereNonvanishing : EvenSphereNonvanishing
evenSphereNonvanishing i zero prime odd = ⊥.rec (¬-<-zero odd)
evenSphereNonvanishing i (suc n) prime odd =
  classNonvanishing (doubleℕ i) (doubleℕ i) n prime (evenLoopClass i n odd)
```

## Nonvanishing above every bound

Every natural number is $2i$ or ${2i+1}$, so $S^{2+N}$ is an even or an odd sphere.

```agda
private
  parity : (N : ℕ) → (Σ[ i ∈ ℕ ] N ≡ doubleℕ i) ⊎ (Σ[ i ∈ ℕ ] N ≡ suc (doubleℕ i))
  parity zero = inl (zero , refl)
  parity (suc N) with parity N
  ... | inl (i , p) = inr (i , cong suc p)
  ... | inr (i , p) = inl (suc i , cong suc p)
```

Given a bound $B$, `primeAbove` supplies a prime ${p>B+2}$, which is odd. Every candidate degree is at least ${2p>B}$.

```agda
SphereNonvanishing : Type₀
SphereNonvanishing = (N B : ℕ) → Σ[ k ∈ ℕ ] (B < k) × Nonvanishing k (S₊∙ (2 + N))

sphereNonvanishing : SphereNonvanishing
sphereNonvanishing N B with primeAbove (2 + B)
... | p , above , prime = byParity (parity N)
  where
  Above : ℕ → Type₀
  Above t = Σ[ k ∈ ℕ ] (B < k) × Nonvanishing k (S₊∙ (2 + t))

  high : (j r : ℕ) → B < doubleℕ (p + j + r)
  high j r = <≤-trans (≤<-trans (≤SumRight {k = 2}) above)
    (≤-trans (≤-trans (≤SumLeft {k = j}) (≤SumLeft {k = r})) (≤double (p + j + r)))

  byParity : (Σ[ i ∈ ℕ ] N ≡ doubleℕ i) ⊎ (Σ[ i ∈ ℕ ] N ≡ suc (doubleℕ i)) → Above N
  byParity (inl (i , q)) = subst Above (sym q)
    (let (r , _ , nonzero) = evenSphereNonvanishing i p prime (≤<-trans (≤SumLeft {k = B}) above)
     in doubleℕ (p + doubleℕ i + r) , high (doubleℕ i) r , nonzero)
  byParity (inr (i , q)) = subst Above (sym q)
    (let (r , _ , nonzero) = oddSphereNonvanishing i p prime
     in doubleℕ (p + i + r) , high i r , nonzero)
```

## No finite h-level

If a pointed type has h-level $n$, then for every ${k\ge n}$ it also has h-level $k$, so its $k$-fold loop space is contractible by `hLevΩ+`. Set-truncating that space gives a contractible $\pi_k$.

```agda
contractible-π : ∀ {ℓ} (A : Pointed ℓ) {n : HLevel} → isOfHLevel n (typ A)
  → (k : ℕ) → n ≤ k → isContr (π k A)
contractible-π A level-n k (gap , gap+n≡k) =
  isContr→isContrSetTrunc (hLevΩ+ {A = A} 0 k
    (subst (λ t → isOfHLevel t (typ A)) (gap+n≡k ∙ sym (+-zero k)) (isOfHLevelPlus gap level-n)))
```

Suppose $S^N$ has h-level $h$. Then `sphereNonvanishing N h` supplies a degree ${k>h}$ with a class distinct from the identity, although $\pi_k(S^N)$ is contractible. Since the conclusion is the empty proposition, we can use the merely existing class in the proof.

```agda
Sⁿ-not-truncated : (N : ℕ) (h : HLevel) → ¬ isOfHLevel h (S₊ (2 + N))
Sⁿ-not-truncated N h level-h =
  let (k , h<k , nonzero) = sphereNonvanishing N h
  in PT.rec isProp⊥ (λ (x , ne) →
       ne (isContr→isProp (contractible-π (S₊∙ (2 + N)) level-h k (<-weaken h<k)) _ _)) nonzero
```

## Nonvanishing in degree $2p$ for $S^2$

For $S^3$ we have ${i=0}$, so the only candidate is ${r=0}$ and the degree is $2p$. The [Hopf fibration](Hopf.lagda.md) identifies $\pi_{2p}(S^3)$ with $\pi_{2p}(S^2)$, which carries the class to the 2-sphere. This works for every prime, including ${p=2}$, which the even-sphere theorem for $S^2$ itself excludes.

For example, take ${p=3}$. Extending from $\mathbb{CP}^1$ to $\mathbb{CP}^2$ with ${q=2}$ multiplies the bottom degree by ${2^2-2=2}$, still nonzero modulo $3$. The next attaching sphere is $S^5$, so the obstruction to extending over $\mathbb{CP}^3$ is a nonidentity class in $\pi_6(S^3)$, and hence in $\pi_6(S^2)$. Serre's classical calculation further identifies the $p$-primary component of $\pi_{2p}(S^3)$ with $\mathbb Z/p$. [Serre, Chapter IV, Proposition 7](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Classes.pdf#page=27)

```agda
PrimeNonvanishing : Type₀
PrimeNonvanishing = (p : ℕ) → IsPrime p → Nonvanishing (doubleℕ p) S²∙

primeNonvanishing : PrimeNonvanishing
primeNonvanishing zero prime = ⊥.rec (¬-<-zero (<-weaken (fst prime)))
primeNonvanishing (suc zero) prime = ⊥.rec (<-irrefl (fst prime))
primeNonvanishing p@(suc (suc s)) prime =
  let (r , r≤ , nonzero) = oddSphereNonvanishing 0 p prime
      r≡0 = ≤0→≡0 (subst (r ≤_) (sym (0≡m·0 (suc s))) r≤)
      degree = cong (λ t → doubleℕ (p + 0 + t)) r≡0 ∙ cong doubleℕ (+-zero (p + 0) ∙ +-zero p)
  in PT.map (Hopf-nonzero (suc (doubleℕ s)))
       (subst (λ k → Nonvanishing k (S₊∙ 3)) degree nonzero)
```
