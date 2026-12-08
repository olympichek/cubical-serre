# Spheres of dimension at least two

Let $N\ge2$. We show that there is no bound $B$ such that $\pi_k(S^N)$ is trivial for every $k>B$. In particular $S^N$ has no finite h-level. The proof assumes such a bound and only then chooses a prime $p$ above it. A [loop class](LoopClass.lagda.md) on $\Omega S^N$ with coefficients in $\mathbb F_p$ then leads to a contradiction on a large projective space.

```agda
{-# OPTIONS --lossy-unification #-}
module Spheres where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Pointed using (typ; _→∙_)
open import Cubical.Algebra.CommRing.Base using (CommRing→AbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso)
open import Cubical.Data.Empty as ⊥ using (⊥; isProp⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; doubleℕ; +-comm; +-zero)
open import Cubical.Data.Nat.Order
  using (_<_; _≤_; ≤-refl; ≤-suc; ≤-trans; ≤<-trans; ≤SumLeft; ≤SumRight; pred-≤-pred;
         suc-≤-suc; zero-≤; ¬-<-zero; <-weaken)
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.HITs.SetTruncation using (∣_∣₂; PathIdTrunc₀Iso; isContr→isContrSetTrunc)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Susp.Base using (north)
open import Cubical.HITs.Truncation using (propTruncTrunc1Iso)
open import Cubical.Homotopy.Group.Base using (π; 1π; π'Gr≅πGr; GrIso-πΩ-π; hLevΩ+)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; 0ₕ)
open import Cubical.Relation.Nullary using (¬_)
open import EvenSphere using (evenLoopClass)
open import GradedPower using (gradedPower; gradedPower-natural)
open import JoinDegree using (fiberPowerDegree)
open import LoopClass using (LoopClass)
open import OddSphere using (oddLoopClass)
open import Primes using (IsPrime; primeAbove)
open import Projective using (CP; HopfFiber; sphereFiberIso)
open import ProjectivePower using (module GradedProjectivePowers)
open import Residues using (residueRing; residueField)
open import SphereValue using (module Value)
open import TopCell using (topCell-injective)
open import Tower using (height; includes; collapse; cellIso; module Stages)

private
  ≤double : (m : ℕ) → m ≤ doubleℕ m
  ≤double zero = zero-≤
  ≤double (suc m) = suc-≤-suc (≤-suc (≤double m))
```

## The contradiction from a loop class

Fix $N\ge2$, a prime $p=n+1$ and a loop class of degree $D=2j+2$ on $\Omega S^N$. Suppose that $\pi_k(S^N)$ is trivial for all $k>B$, where $B\le n$. The sphere is simply connected, so every loop is merely constant. This is the connectivity hypothesis of the [value function](SphereValue.lagda.md) and of the [stages](Tower.lagda.md).

```agda
module _ (N j n : ℕ) (prime : IsPrime (suc n)) (class : LoopClass N j n)
  (B : ℕ) (small : B ≤ n)
  (vanish : (k : ℕ) → B < k → isContr (π k (S₊∙ (2 + N)))) where
  private
    Y = S₊∙ (2 + N)
    L = typ (Ω Y)
    R = residueRing n
    G = CommRing→AbGroup R
    D = doubleℕ (suc j)

    b = fst class
    b-refl = fst (snd class)
    power-zero = fst (snd (snd class))
    f₀ = fst (snd (snd (snd class)))
    detected = snd (snd (snd (snd class)))

    connected : (p : L) → ∥ p ≡ refl ∥₁
    connected p = Iso.inv propTruncTrunc1Iso
      (isConnectedPath 1 (isConnectedPath 2 simply _ _) p refl .fst)
      where
      simply : isConnected 3 (S₊ (2 + N))
      simply = isConnectedSubtr 3 N
        (subst (λ k → isConnected k (S₊ (2 + N))) (+-comm 3 N) (sphereConnected (2 + N)))

    module V = Value n Y connected (suc (doubleℕ j)) b b-refl
```

Consider the cell attached along $S^{2i+1}$ with $i=j+1+m$ and $p\le m+2$, and a map $\varphi$ from this sphere to $L$. Let $c$ be its value at the base point. As for the [attaching class](Obstruction.lagda.md), the pointed map $z\mapsto\varphi(z)\cdot c^{-1}$ represents an element of $\pi_{2i+2}(S^N)$. Here $B\le n\le m+1<2i+2$, so this group is trivial by hypothesis and the pointed map is merely constant. Multiplying by $c$ shows that $\varphi$ is merely constant. This is the hypothesis the stages need above the prime.

```agda
    constant : (m : ℕ) → suc n ≤ suc (suc m) → (φ : HopfFiber (height j m) → L)
      → ∥ Σ[ c ∈ L ] ((u : HopfFiber (height j m)) → c ≡ φ u) ∥₁
    constant m above φ =
      PT.map (λ null → c , filler null) (Iso.fun PathIdTrunc₀Iso pointed-trivial)
      where
      i = height j m
      d = doubleℕ i
      sphere = sphereFiberIso i

      ψ : S₊ (suc d) → L
      ψ z = φ (Iso.inv sphere z)

      c = ψ (ptSn (suc d))

      normalized : S₊∙ (suc d) →∙ Ω Y
      normalized = (λ z → ψ z ∙ sym c) , rCancel c

      e = compGroupIso (π'Gr≅πGr d (Ω Y)) (GrIso-πΩ-π {A = Y} d)

      high : B < suc (suc d)
      high = suc-≤-suc (≤-trans small (≤-trans (pred-≤-pred above)
        (suc-≤-suc (≤-trans (≤SumLeft {k = j}) (≤-trans (≤double (m + j))
          (≤-suc (≤-suc ≤-refl)))))))

      pointed-trivial = isoFunInjective (e .fst) ∣ normalized ∣₂ _
        (isContr→isProp (vanish (suc (suc d)) high) _ (1π (suc (suc d)) {A = Y})
         ∙ sym (IsGroupHom.pres1 (e .snd)))

      filler : normalized ≡ ((λ _ → refl) , refl) → (u : HopfFiber i) → c ≡ φ u
      filler null u =
          lUnit c
        ∙ cong (_∙ c) (sym (funExt⁻ (cong fst null) (Iso.fun sphere u)))
        ∙ sym (assoc _ _ c)
        ∙ cong (ψ (Iso.fun sphere u) ∙_) (lCancel c)
        ∙ sym (rUnit _)
        ∙ cong φ (Iso.ret sphere u)

    module T = Stages Y connected j n prime fiberPowerDegree V.value V.valuePower constant
```

The stages now reach every projective space. Take the stage of index $M=p(j+1)$, a map $g$ on $\mathbb{CP}^{M+j+1}$ whose restriction to $\mathbb{CP}^{j+1}$ is $f$ after the collapse, where $f$ has nonzero value. Let $z=g^{\ast}[b]$. If $z$ were zero, so would be its restriction $[b\circ f\circ\mathrm{collapse}]$. The [collapse is injective](TopCell.lagda.md) on cohomology in degree $D$, so $[b\circ f]$ would vanish, contrary to the value of $f$.

```agda
    M = suc n · suc j

    module P = GradedProjectivePowers (M + j) (residueField n prime)

    final : T.Stage M → ⊥
    final (g , f , restrict , nonzero) =
      P.powerNonzero (suc j) z z-nonzero (suc n) (≤-suc (≤SumLeft {k = j})) z-power
      where
      z : coHom D G (CP (height j M))
      z = ∣ b ∘ g ∣₂

      z-nonzero : ¬ (z ≡ 0ₕ D {G = G})
      z-nonzero trivial = nonzero (V.valueZero f on-sphere)
        where
        restricted : ∣ b ∘ f ∘ collapse j ∣₂ ≡ 0ₕ D {G = G}
        restricted = cong ∣_∣₂ (cong (b ∘_) (sym restrict))
                   ∙ cong (coHomFun {G = G} D (includes j M)) trivial

        on-cell : ∣ b ∘ f ∘ Iso.fun (cellIso j) ∣₂ ≡ 0ₕ D {G = G}
        on-cell = topCell-injective j G (b ∘ f ∘ Iso.fun (cellIso j)) restricted

        on-sphere : ∣ b ∘ f ∣₂ ≡ 0ₕ D {G = G}
        on-sphere = cong ∣_∣₂ (funExt λ y → cong (b ∘ f) (sym (Iso.sec (cellIso j) y)))
                  ∙ cong (coHomFun {G = G} D (Iso.inv (cellIso j))) on-cell
```

A nonzero class of degree $2(j+1)$ on $\mathbb{CP}^{M+j+1}$ has nonzero *p*th cup power, because $p(j+1)\le M+j+1$. But $z^p=g^{\ast}([b]^p)$ by naturality, and $[b]^p=0$. [Cup powers on projective space](ProjectivePower.lagda.md)

```agda
      z-power : gradedPower {R = R} D (suc n) z ≡ 0ₕ (suc n · D) {G = G}
      z-power = sym (gradedPower-natural {R = R} D (suc n) g ∣ b ∣₂)
              ∙ cong (coHomFun {G = G} (suc n · D) g) power-zero

  loopClass-contradiction : ⊥
  loopClass-contradiction =
    PT.rec isProp⊥ final (T.stage f₀ (V.valueDetects f₀ detected) M)
```

## All spheres

Every natural number is $2i$ or $2i+1$. Accordingly $S^{2+N}$ is the even-dimensional sphere $S^{2i+2}$ or the odd-dimensional sphere $S^{2i+3}$, and we have a loop class in each case. [Even spheres](EvenSphere.lagda.md) · [Odd spheres](OddSphere.lagda.md)

```agda
private
  parity : (N : ℕ) → (Σ[ i ∈ ℕ ] N ≡ doubleℕ i) ⊎ (Σ[ i ∈ ℕ ] N ≡ suc (doubleℕ i))
  parity zero = inl (zero , refl)
  parity (suc N) with parity N
  ... | inl (i , p) = inr (i , cong suc p)
  ... | inr (i , p) = inl (suc i , cong suc p)
```

Given a bound $B$, `primeAbove` supplies a prime $p>B+2$. Then $p$ is odd, as the even case requires, and $B\le p-1$. Transporting the hypothesis along the description of $N$ puts the sphere in the form required by the loop class.

```agda
groups-unbounded : (N B : ℕ) → ¬ ((k : ℕ) → B < k → isContr (π k (S₊∙ (2 + N))))
groups-unbounded N B vanish with primeAbove (2 + B)
... | zero , above , prime = ¬-<-zero above
... | suc n , above , prime with parity N
...   | inl (i , p) = loopClass-contradiction (doubleℕ i) (doubleℕ i) n prime
          (evenLoopClass i n (≤<-trans (≤SumLeft {k = B}) above))
          B small (subst (λ t → (k : ℕ) → B < k → isContr (π k (S₊∙ (2 + t)))) p vanish)
  where
  small : B ≤ n
  small = ≤-trans (≤SumRight {k = 2}) (pred-≤-pred above)
...   | inr (i , p) = loopClass-contradiction (suc (doubleℕ i)) i n prime
          (oddLoopClass i n prime)
          B small (subst (λ t → (k : ℕ) → B < k → isContr (π k (S₊∙ (2 + t)))) p vanish)
  where
  small : B ≤ n
  small = ≤-trans (≤SumRight {k = 2}) (pred-≤-pred above)
```

## No finite truncation level

Suppose $S^N$ has h-level $h$. For every $k\ge h$ it also has h-level $k$, so its $k$-fold loop space is contractible by `hLevΩ+`, and so is $\pi_k(S^N)$. This contradicts the preceding theorem with $B=h$.

```agda
sphere-not-truncated : (N : ℕ) (h : HLevel) → ¬ isOfHLevel h (S₊ (2 + N))
sphere-not-truncated N h level-h =
  groups-unbounded N h (λ k h<k → contractible-π k (<-weaken h<k))
  where
  contractible-π : (k : ℕ) → h ≤ k → isContr (π k (S₊∙ (2 + N)))
  contractible-π k (gap , gap+h≡k) =
    isContr→isContrSetTrunc (hLevΩ+ {A = S₊∙ (2 + N)} 0 k level-k+0)
    where
    level-k+0 : isOfHLevel (k + 0) (S₊ (2 + N))
    level-k+0 = subst (λ t → isOfHLevel t (S₊ (2 + N)))
                      (gap+h≡k ∙ sym (+-zero k)) (isOfHLevelPlus gap level-h)
```
