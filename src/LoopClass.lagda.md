# Loop classes on a sphere

The argument for a general sphere uses three pieces of data on its loop space. In `LoopClass N j n` the sphere is $S^{N+2}$, the class has degree ${d=2(j+1)}$, and the coefficients are $\mathbb Z/p$ with ${p=n+1}$.

```agda
{-# OPTIONS --lossy-unification #-}
module LoopClass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Algebra.CommRing.Base using (CommRing→AbGroup)
open import Cubical.Data.Nat using (ℕ; suc; doubleℕ; _+_; _·_)
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ)
open import Cubical.Relation.Nullary using (¬_)
open import GradedPower using (gradedPower)
open import Residues using (residueRing)
```

A loop class consists of a cocycle ${b:\Omega S^N\to K(\mathbb Z/p,d)}$ that vanishes on the constant loop, a proof that the *p*th cup power of its class is zero, and a map ${S^d\to\Omega S^N}$ on which the class is nonzero.

```agda
module _ (N j n : ℕ) where
  private
    R = residueRing n
    G = CommRing→AbGroup R
    d = doubleℕ (suc j)
    L = typ (Ω (S₊∙ (2 + N)))

  LoopClass : Type
  LoopClass =
    Σ[ cocycle ∈ (L → EM G d) ]
      (cocycle refl ≡ 0ₖ {G = G} d)
    × (gradedPower {R = R} d (suc n) ∣ cocycle ∣₂ ≡ 0ₕ (suc n · d) {G = G})
    × (Σ[ detector ∈ (S₊ d → L) ] ¬ (∣ cocycle ∘ detector ∣₂ ≡ 0ₕ d {G = G}))
```
