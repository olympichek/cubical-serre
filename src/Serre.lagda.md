# Serre nonvanishing for spheres

Let $N\ge2$. For every bound $B$, some homotopy group $\pi_k(S^N)$ with $k>B$ contains a class distinct from the identity, and we compute such a degree $k$. For $S^2$ we also show that $\pi_{2p}(S^2)$ is nontrivial for every prime $p$. As consequences, the homotopy groups of $S^N$ do not vanish above any bound, and $S^N$ has no finite h-level.

```agda
{-# OPTIONS --lossy-unification #-}
module Serre where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (Pointed; typ; ua∙)
open import Cubical.Data.Empty as ⊥ using (⊥; isProp⊥)
open import Cubical.Data.Nat
  using (ℕ; zero; suc; doubleℕ; _+_; _·_; +-zero; ·-identityʳ)
open import Cubical.Data.Nat.Order
  using (_<_; _≤_; <-weaken; ≤<-trans; ≤-trans; ≤-refl; <-suc;
         pred-≤-pred; ≤SumLeft; ≤SumRight; ¬-<-zero; <-irrefl)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; ∃-syntax)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.HITs.S2.Base using (S²; S²∙)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (S²≃SuspS¹)
open import Cubical.HITs.SetTruncation using (isContr→isContrSetTrunc)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.Homotopy.Group.Base using (π; 1π; hLevΩ+)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Relation.Nullary using (¬_)
open import EvenSphere using (evenLoopClass)
open import FiniteSearch using (search)
open import Hopf using (Hopf-nonzero)
open import LoopClass using (LoopClass)
open import Obstruction using (attaching-class)
open import OddSphere using (oddLoopClass)
open import Primes using (IsPrime; primeAbove)
open import Projective using (CP; include)
open import SphereGroups using (sphereGroup)
open import Spheres using (module ClassStages; loopClass-contradiction; upperBound)
open import Tower using (height; includes)
```

In the statements below, `1π` is the identity class and the sphere $S^N$ is `S₊ (2 + N)`.

## Nonvanishing for every sphere

```agda
SphereNonvanishing : Type₀
SphereNonvanishing = (N B : ℕ)
  → ∃[ k ∈ ℕ ] ((B < k) × (Σ[ x ∈ π k (S₊∙ (2 + N)) ] ¬ (x ≡ 1π k {A = S₊∙ (2 + N)})))
```

Given $B$, choose a prime $p>B+2$. We first show that $\pi_k(S^N)$ cannot be trivial for all $k$ with $B<k\le U$, where $U$ is an explicit bound depending on $p$ and $N$.

The argument needs a class $b$ of even degree $2j$ on $\Omega S^N$ with coefficients in $\mathbb F_p$, such that $b^p=0$ and such that $b$ is nonzero on some map $S^{2j}\to\Omega S^N$. For odd $N$ we take $2j=N-1$. The class comes from the fundamental class of $S^{N-1}$, its *p*th power vanishes by gluing over the path fibration, and it is nonzero on the suspension map. For even $N$ that class has odd degree, and we take $2j=2(N-1)$ instead. Transport in a family over $S^N$ with fibre $K(\mathbb F_p,N-1)\times K(\mathbb F_p,2N-2)$, twisted by the cup product, defines a class of this degree. Appending a meridian changes it by a class of square zero, so its *p*th power vanishes again. On the commutator of two suspension maps, a map $S^{N-1}\wedge S^{N-1}\to\Omega S^N$, it restricts to twice a generator, which is nonzero when $p$ is odd. [The loop class](LoopClass.lagda.md) · [Odd spheres](OddSphere.lagda.md) · [The twisted class](TwistedClass.lagda.md) · [The commutator](Samelson.lagda.md) · [Even spheres](EvenSphere.lagda.md)

Collapsing $\mathbb{CP}^{j-1}$ inside $\mathbb{CP}^j$ leaves the top cell $S^{2j}$, so the detecting map gives a map $\mathbb{CP}^j\to\Omega S^N$. We extend it over the higher cells, keeping the map on $S^{2j}$ through which its restriction to $\mathbb{CP}^j$ factors. At the cell of dimension $2i+2$ the power map $\psi_q$ has degree $q^{i+1}$ on the attaching sphere and $q^j$ on $S^{2j}$, so the extension multiplies the value of $b$ by $q^{i+1}-q^j$. Some $q$ keeps this nonzero modulo $p$ as long as $i+1-j<p-1$. Beyond that range the attaching spheres have dimension greater than $B$. If the groups $\pi_k(S^N)$ with $B<k\le U$ are trivial, the attaching maps are null and the map extends without change. [The top cell](ProjectiveCell.lagda.md) · [Values on a sphere](SphereValue.lagda.md) · [The stages](Tower.lagda.md)

In this way we reach a map $h:\mathbb{CP}^{pj}\to\Omega S^N$, using only cells whose attaching maps lie in degrees at most $U$. The collapse is injective on $H^{2j}$, so $h^{\ast}b\ne0$, and the Gysin sequence gives $(h^{\ast}b)^p\ne0$. This contradicts $b^p=0$. [Injectivity of the collapse](TopCell.lagda.md) · [Cup powers of even degree](GradedPower.lagda.md) · [Higher powers on projective space](ProjectivePower.lagda.md) · [Projective stages from a loop class](Spheres.lagda.md)

Every natural number is $2i$ or $2i+1$. Accordingly $S^{2+N}$ is the even-dimensional sphere $S^{2i+2}$ or the odd-dimensional sphere $S^{2i+3}$, and we have a loop class in each case.

```agda
private
  parity : (N : ℕ) → (Σ[ i ∈ ℕ ] N ≡ doubleℕ i) ⊎ (Σ[ i ∈ ℕ ] N ≡ suc (doubleℕ i))
  parity zero = inl (zero , refl)
  parity (suc N) with parity N
  ... | inl (i , p) = inr (i , cong suc p)
  ... | inr (i , p) = inl (suc i , cong suc p)
```

Each group $\pi_k(S^N)$ with $k\ge1$ is [trivial or nontrivial](SphereGroups.lagda.md), by the Serre finiteness theorem. Since they cannot all be trivial for $B<k\le U$, a [search through this range](FiniteSearch.lagda.md) finds a degree $k$ whose group merely contains a class distinct from the identity. The degree itself is computed and not truncated. The prime $p$ is odd, as the even case requires, and $B\le p-1$. Transporting along the description of $N$ puts the sphere in the form required by the loop class.

```agda
sphereNonvanishingDegree : (N B : ℕ)
  → Σ[ k ∈ ℕ ] (B < k) × ∥ Σ[ x ∈ π k (S₊∙ (2 + N)) ] ¬ (x ≡ 1π k {A = S₊∙ (2 + N)}) ∥₁
sphereNonvanishingDegree N B with primeAbove (2 + B)
... | zero , above , prime = ⊥.rec (¬-<-zero above)
... | suc n , above , prime = byParity (parity N)
  where
  Nonvanishing : ℕ → Type₀
  Nonvanishing t = Σ[ k ∈ ℕ ] (B < k)
    × ∥ Σ[ x ∈ π k (S₊∙ (2 + t)) ] ¬ (x ≡ 1π k {A = S₊∙ (2 + t)}) ∥₁

  small : B ≤ n
  small = ≤-trans (≤SumRight {k = 2}) (pred-≤-pred above)

  fromClass : (t j : ℕ) → LoopClass t j n → Nonvanishing t
  fromClass t j class =
    let (k , B<k , _ , nonzero) =
          search {P = λ k → isContr (π k Y)}
                 {Q = λ k → ∥ Σ[ x ∈ π k Y ] ¬ (x ≡ 1π k {A = Y}) ∥₁}
            B (upperBound j n) choice (loopClass-contradiction t j n prime class B small)
    in k , B<k , nonzero
    where
    Y = S₊∙ (2 + t)

    choice : (k : ℕ) → B < k → k ≤ upperBound j n
      → isContr (π k Y) ⊎ ∥ Σ[ x ∈ π k Y ] ¬ (x ≡ 1π k {A = Y}) ∥₁
    choice zero B<0 _ = ⊥.rec (¬-<-zero B<0)
    choice (suc k) _ _ = sphereGroup t k

  byParity : (Σ[ i ∈ ℕ ] N ≡ doubleℕ i) ⊎ (Σ[ i ∈ ℕ ] N ≡ suc (doubleℕ i)) → Nonvanishing N
  byParity (inl (i , p)) = subst Nonvanishing (sym p) (fromClass (doubleℕ i) (doubleℕ i)
    (evenLoopClass i n (≤<-trans (≤SumLeft {k = B}) above)))
  byParity (inr (i , p)) = subst Nonvanishing (sym p)
    (fromClass (suc (doubleℕ i)) i (oddLoopClass i n prime))

sphereNonvanishing : SphereNonvanishing
sphereNonvanishing N B =
  let (k , B<k , nonzero) = sphereNonvanishingDegree N B
  in PT.map (λ x → k , B<k , x) nonzero
```

## Nonvanishing for the 2-sphere

The library's 2-sphere `S²` is a higher inductive type with a base point and a 2-cell. It is equivalent to the suspension of the circle, which is `S₊ 2`, by an equivalence that takes the base point to the north pole. The resulting path of pointed types transports nonvanishing from `S₊ 2` to `S²`.

```agda
SerreNonvanishing : Type₀
SerreNonvanishing =
  (N : ℕ) → ∃[ k ∈ ℕ ] ((N < k) × (Σ[ x ∈ π k S²∙ ] ¬ (x ≡ 1π k {A = S²∙})))

serreNonvanishing : SerreNonvanishing
serreNonvanishing = subst
  (λ A → (N : ℕ) → ∃[ k ∈ ℕ ] ((N < k) × (Σ[ x ∈ π k A ] ¬ (x ≡ 1π k {A = A}))))
  (sym (ua∙ S²≃SuspS¹ refl)) (sphereNonvanishing 0)
```

## Nonvanishing in degree $2p$

The degree found above depends on a search. For $S^2$ we also name the degree: $\pi_{2p}(S^2)$ is nontrivial for every prime $p$.

```agda
PrimeNonvanishing : Type₀
PrimeNonvanishing = (p : ℕ) → IsPrime p
  → ∥ Σ[ x ∈ π (doubleℕ p) S²∙ ] ¬ (x ≡ 1π (doubleℕ p) {A = S²∙}) ∥₁
```

Fix a prime $p$ and start with the suspension map $S^2\to\Omega S^3$. We seek a map $g:\mathbb{CP}^{p-1}\to\Omega S^3$ whose restriction to the bottom $S^2$ still has nonzero degree modulo $p$. At the step attaching the $2m$-cell, the projective power map $\psi_q$ acts by degree $q$ on the bottom sphere and by $q^m$ on the attaching sphere. Thus the pointwise product

$$
g^{q^m}\cdot(g\circ\psi_q)^{-1}
$$

is null on the attaching sphere and extends over the cell. Its bottom degree is the old degree multiplied by $q^m-q$. For $2\le m<p$, the polynomial $X^m-X$ has at most $m$ roots in $\mathbb F_p$, so we can choose $q$ with this factor nonzero. [Degrees of the power maps](JoinDegree.lagda.md) · [Extension over one cell](Extension.lagda.md) · [Induction through the stages](Tower.lagda.md)

The next attaching map gives a composite $S^{2p-1}\to\mathbb{CP}^{p-1}\to\Omega S^3$. A nullhomotopy would extend $g$ to $h:\mathbb{CP}^p\to\Omega S^3$. Let $u\in H^2(\Omega S^3;\mathbb F_p)$ be the class used to measure the bottom degree. The restriction of $h^{\ast}u$ to the bottom sphere is nonzero. The Gysin sequence of the tautological circle bundle then gives $(h^{\ast}u)^p\ne0$. [Values on a sphere](SphereValue.lagda.md) · [Cup powers on projective space](ProjectivePower.lagda.md)

On $\Omega S^3$, the *p*th power of $u$ vanishes. The transition between the two hemispheres of the based path fibration adds a class from $S^2$ to the loop class. That added class has square zero, and the remaining mixed term in the *p*th power has coefficient $p$. The powers therefore agree over the equator and glue to a positive-degree class on the contractible based path space. Naturality would give $(h^{\ast}u)^p=h^{\ast}(u^p)=0$, a contradiction. The composite therefore represents a nonidentity class in $\pi_{2p}(S^3)$, and the Hopf fibration carries it to $\pi_{2p}(S^2)$. [Vanishing on the loop space](OddSphere.lagda.md) · [The attaching class](Obstruction.lagda.md) · [The Hopf fibration](Hopf.lagda.md)

For example, take $p=3$. Extending from $\mathbb{CP}^1$ to $\mathbb{CP}^2$ with $q=2$ multiplies the bottom degree by $2^2-2=2$, still nonzero modulo $3$. The next attaching sphere is $S^5$, so the obstruction to extending over $\mathbb{CP}^3$ gives a nonidentity class in $\pi_6(S^2)$. Serre's classical calculation further identifies the $p$-primary component of $\pi_{2p}(S^3)$ with $\mathbb Z/p$. [Serre, Chapter IV, Proposition 7](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Classes.pdf#page=27)

Formally this is the case $N=3$, $j=0$ of the argument for all spheres, using only the stages below the prime. Write $p=r+2$ and $n=p-1$. The stage of index $r$ is a map on $\mathbb{CP}^{r+0+1}=\mathbb{CP}^{p-1}$. An extension $h$ over the next cell restricts to the same map on $\mathbb{CP}^1$, so it would be a stage of index $n$, which [the stages exclude](Spheres.lagda.md) since $p\cdot1\le p$. The attaching class lies in degree $2(r+0+1)+2$, which equals $2p$. Since the conclusion is propositionally truncated, `PT.map` passes from the existence of a stage to the existence of the class.

```agda
primeNonvanishing : PrimeNonvanishing
primeNonvanishing zero prime = ⊥.rec (¬-<-zero (<-weaken (fst prime)))
primeNonvanishing (suc zero) prime = ⊥.rec (<-irrefl (fst prime))
primeNonvanishing (suc (suc r)) prime = PT.map nonzero (C.stagesBelow r <-suc)
  where
  n = suc r
  module C = ClassStages 1 0 n prime (oddLoopClass 0 n prime)
  L = typ (Ω (S₊∙ 3))
  i = height 0 r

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

## Unbounded homotopy groups

The positive statement implies the negative one: a class distinct from the identity in some $\pi_k(S^N)$ with $k>B$ shows that these groups are not all trivial.

```agda
SphereGroupsUnbounded : Type₀
SphereGroupsUnbounded =
  (N B : ℕ) → ¬ ((k : ℕ) → B < k → isContr (π k (S₊∙ (2 + N))))

sphereGroupsUnbounded : SphereGroupsUnbounded
sphereGroupsUnbounded N B vanish =
  let (k , B<k , nonzero) = sphereNonvanishingDegree N B
  in PT.rec isProp⊥ (λ (x , ne) → ne (isContr→isProp (vanish k B<k) _ _)) nonzero
```

## No finite truncation level

If a pointed type has h-level $n$, then for every $k\ge n$ it also has h-level $k$, so its $k$-fold loop space is contractible by `hLevΩ+`. Set-truncating that space gives a contractible $\pi_k$.

```agda
contractible-π : ∀ {ℓ} (A : Pointed ℓ) {n : HLevel} → isOfHLevel n (typ A)
  → (k : ℕ) → n ≤ k → isContr (π k A)
contractible-π A level-n k (gap , gap+n≡k) =
  isContr→isContrSetTrunc (hLevΩ+ {A = A} 0 k
    (subst (λ t → isOfHLevel t (typ A)) (gap+n≡k ∙ sym (+-zero k)) (isOfHLevelPlus gap level-n)))
```

Suppose $S^2$ has h-level $n$. Then `serreNonvanishing n` supplies a degree $k>n$ with a class distinct from the identity, although $\pi_k(S^2)$ is contractible. Since the conclusion is the empty proposition, we can use the merely existing witness in the proof.

```agda
S²-not-truncated : (n : HLevel) → ¬ isOfHLevel n S²
S²-not-truncated n level-n =
  PT.rec isProp⊥ (λ (k , n<k , x , nonzero) →
    nonzero (isContr→isProp (contractible-π S²∙ level-n k (<-weaken n<k)) x (1π k {A = S²∙})))
    (serreNonvanishing n)
```

Suppose $S^N$ has h-level $h$. Then $\pi_k(S^N)$ is contractible for every $k\ge h$, which `sphereGroupsUnbounded` refutes with $B=h$.

```agda
Sⁿ-not-truncated : (N : ℕ) (h : HLevel) → ¬ isOfHLevel h (S₊ (2 + N))
Sⁿ-not-truncated N h level-h =
  sphereGroupsUnbounded N h (λ k h<k → contractible-π (S₊∙ (2 + N)) level-h k (<-weaken h<k))
```
