# Projective stages from a loop class

Fix a prime $p$ and a [loop class](LoopClass.lagda.md) of even degree on $\Omega S^N$ with coefficients in $\mathbb F_p$. We extend its detecting map over projective spaces, using the [stages](Tower.lagda.md), and show that no stage reaches far enough. If the homotopy groups of $S^N$ in finitely many explicit degrees all vanished, the stages would pass the prime and reach a projective space on which this is impossible. [The main module](Serre.lagda.md) turns this into nonvanishing in one of those degrees.

```agda
{-# OPTIONS --lossy-unification #-}
module Spheres where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Algebra.CommRing.Base using (CommRing→AbGroup)
open import Cubical.Data.Empty as ⊥ using (⊥; isProp⊥)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; doubleℕ; +-comm; +-assoc; ·-suc)
open import Cubical.Data.Nat.Order
  using (_<_; _≤_; ≤-refl; ≤-+-cancelʳ; pred-≤-pred)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Truncation using (propTruncTrunc1Iso)
open import Cubical.Homotopy.Group.Base using (π)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; 0ₕ)
open import Cubical.Relation.Nullary using (¬_)
open import GradedPower using (gradedPower; gradedPower-natural)
open import JoinDegree using (fiberPowerDegree)
open import LoopClass using (LoopClass)
open import Primes using (IsPrime)
open import Projective using (CP; HopfFiber)
open import ProjectivePower using (module GradedProjectivePowers)
open import Residues using (residueRing; residueField)
open import SphereValue using (module Value)
open import TopCell using (topCell-injective)
open import Obstruction using (sphereClass-trivial)
open import Tower using (height; includes; collapse; cellIso; module Stages)
```

Fix ${N\ge2}$, a prime ${p=n+1}$ and a loop class $b$ of degree ${D=2j+2}$ on $\Omega S^N$, detected by a map ${f_0:S^D\to\Omega S^N}$. The sphere is simply connected, so every loop is merely constant. This is the connectivity hypothesis of the [value function](SphereValue.lagda.md) and of the stages.

```agda
module ClassStages (N j n : ℕ) (prime : IsPrime (suc n)) (class : LoopClass N j n) where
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
    module T = Stages Y connected j n prime fiberPowerDegree V.value V.valuePower

  open T public using (Stage)

  stages : (M : ℕ)
    → ((m : ℕ) → m < M → suc n ≤ suc (suc m) → (φ : HopfFiber (height j m) → L)
       → ∥ Σ[ c ∈ L ] ((u : HopfFiber (height j m)) → c ≡ φ u) ∥₁)
    → ∥ Stage M ∥₁
  stages = T.stage f₀ (V.valueDetects f₀ detected)
```

Take a stage of index $M$ with ${p(j+1)\le M+j+1}$, a map $g$ on $\mathbb{CP}^{M+j+1}$ whose restriction to $\mathbb{CP}^{j+1}$ is $f$ after the collapse, where $f$ has nonzero value. Let ${z=g^{\ast}[b]}$. If $z$ were zero, so would be its restriction ${[b\circ f\circ\mathrm{collapse}]}$. The [collapse is injective](TopCell.lagda.md) on cohomology in degree $D$, so ${[b\circ f]}$ would vanish, contrary to the value of $f$.

```agda
  noStage : (M : ℕ) → suc n · suc j ≤ suc (M + j) → Stage M → ⊥
  noStage M bound (g , f , restrict , nonzero) =
    P.powerNonzero (suc j) z z-nonzero (suc n) bound z-power
    where
    module P = GradedProjectivePowers (M + j) (residueField n prime)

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

A nonzero class of degree ${2(j+1)}$ on $\mathbb{CP}^{M+j+1}$ has nonzero *p*th cup power, because ${p(j+1)\le M+j+1}$. But ${z^p=g^{\ast}([b]^p)}$ by naturality, and ${[b]^p=0}$. [Cup powers on projective space](ProjectivePower.lagda.md)

```agda
    z-power : gradedPower {R = R} D (suc n) z ≡ 0ₕ (suc n · D) {G = G}
    z-power = sym (gradedPower-natural {R = R} D (suc n) g ∣ b ∣₂)
            ∙ cong (coHomFun {G = G} (suc n · D) g) power-zero
```

## Candidate degrees

Let ${M=(p-1)(j+1)}$. Then ${p(j+1)=M+j+1}$, so the stage of index $M$ is already excluded. It uses only the attaching spheres of the stages ${m<M}$ with ${p\le m+2}$. Write ${m+1=(p-1)+r}$. The sphere of stage $m$ has dimension ${2(m+j+1)+1}$, so its maps to $\Omega S^N$ represent elements of $\pi_k(S^N)$ with

$$
k=2(m+j+2)=2(p+j+r),\qquad 0\le r\le (p-1)j.
$$

Suppose that each of these groups is trivial. A map $\varphi$ from the attaching sphere of such a stage to $\Omega S^N$ has its [class](Obstruction.lagda.md) in one of them, so $\varphi$ is merely constant. The stages therefore reach index $M$, which gives a contradiction. For ${j=0}$ the only candidate degree is $2p$.

```agda
loopClass-contradiction : (N j n : ℕ) (prime : IsPrime (suc n)) (class : LoopClass N j n)
  → ((r : ℕ) → r ≤ n · j → isContr (π (doubleℕ (suc n + j + r)) (S₊∙ (2 + N)))) → ⊥
loopClass-contradiction N j n prime class vanish =
  PT.rec isProp⊥ (C.noStage M bound) (C.stages M constant)
  where
  module C = ClassStages N j n prime class
  Y = S₊∙ (2 + N)
  M = n · suc j

  bound : suc n · suc j ≤ suc (M + j)
  bound = subst (_≤ suc (M + j)) (cong suc (+-comm M j)) ≤-refl

  constant : (m : ℕ) → m < M → suc n ≤ suc (suc m) → (φ : HopfFiber (height j m) → typ (Ω Y))
    → ∥ Σ[ c ∈ typ (Ω Y) ] ((u : HopfFiber (height j m)) → c ≡ φ u) ∥₁
  constant m m<M above φ = sphereClass-trivial Y (height j m) φ
    (isContr→isProp (subst (λ k → isContr (π k Y)) degree (vanish r small)) _ _)
    where
    r = fst (pred-≤-pred above)
    r+n = snd (pred-≤-pred above)

    degree : doubleℕ (suc n + j + r) ≡ suc (suc (doubleℕ (height j m)))
    degree = cong (doubleℕ ∘ suc) (+-comm (n + j) r ∙ +-assoc r n j ∙ cong (_+ j) r+n)

    small : r ≤ n · j
    small = ≤-+-cancelʳ (subst2 _≤_ (sym r+n) (·-suc n j ∙ +-comm n (n · j)) m<M)
```
