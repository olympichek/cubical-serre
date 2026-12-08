# Homotopy groups of spheres are trivial or nontrivial

Let ${N\ge2}$ and ${k\ge1}$. We decide whether $\pi_k(S^N)$ is trivial or merely contains a class distinct from the identity. The fundamental group of $S^N$ is trivial. For ${k\ge2}$ the library proves the [Serre finiteness theorem](https://github.com/agda/cubical/blob/master/Cubical/Homotopy/SerreFiniteness/Theorem.agda): the group $\pi_k(S^N)$ is finitely presented. Its underlying set is the type `π k` used here and its zero is `1π k`, so the [dichotomy for finitely presented groups](GroupDichotomy.lagda.md) applies as stated.

```agda
module SphereGroups where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Sum using (_⊎_; inl)
open import Cubical.Data.Unit using (isContrUnit*)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π; 1π)
open import Cubical.Homotopy.GroupsOfSpheres using (πSphere; π₁S²⁺)
open import Cubical.Homotopy.SerreFiniteness.Theorem using (isFPπSphere)
open import Cubical.Relation.Nullary using (¬_)
open import GroupDichotomy using (trivialOrNontrivial)

sphereGroup : (N k : ℕ)
  → isContr (π (suc k) (S₊∙ (2 + N)))
  ⊎ ∥ Σ[ x ∈ π (suc k) (S₊∙ (2 + N)) ] ¬ (x ≡ 1π (suc k) {A = S₊∙ (2 + N)}) ∥₁
sphereGroup N zero = inl (subst isContr (sym (π₁S²⁺ N)) isContrUnit*)
sphereGroup N (suc k) =
  trivialOrNontrivial (πSphere (2 + k) (2 + N)) (isFPπSphere (2 + k) (2 + N))
```
