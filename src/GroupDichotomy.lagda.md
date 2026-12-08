# Trivial or nontrivial finitely presented groups

Call an abelian group nontrivial if it merely contains an element distinct from zero. For a finitely presented abelian group we decide, without excluded middle, whether it is contractible or nontrivial. The two alternatives exclude each other, so their disjoint sum is a proposition. The library's [induction principle](https://github.com/agda/cubical/blob/master/Cubical/Algebra/AbGroup/FinitePresentation/Classification.agda) for finitely presented groups therefore reduces the claim to cyclic groups and to products.

```agda
module GroupDichotomy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Algebra.AbGroup.Base using (AbGroup₀; AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.DirectProduct using (AbDirProd)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤAbGroup/_)
open import Cubical.Algebra.AbGroup.FinitePresentation using (isFinitelyPresented)
open import Cubical.Algebra.AbGroup.FinitePresentation.Classification using (indFP)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Fin.Properties using (isContrFin1)
open import Cubical.Data.Int using (pos; injPos)
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sum.Properties using (isProp⊎)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; ∣_∣₁; squash₁)
open import Cubical.Relation.Nullary using (¬_)

Nontrivial : AbGroup₀ → Type₀
Nontrivial A = ∥ Σ[ x ∈ fst A ] ¬ (x ≡ AbGroupStr.0g (snd A)) ∥₁

TrivialOrNontrivial : AbGroup₀ → Type₀
TrivialOrNontrivial A = isContr (fst A) ⊎ Nontrivial A
```

In a contractible group every element equals zero, so the two alternatives exclude each other.

```agda
isPropTrivialOrNontrivial : (A : AbGroup₀) → isProp (TrivialOrNontrivial A)
isPropTrivialOrNontrivial A = isProp⊎ isPropIsContr squash₁
  (λ c → PT.rec isProp⊥ (λ (x , ne) → ne (isContr→isProp c _ _)))
```

The library writes $\mathbb Z/0$ for $\mathbb Z$. There ${1\ne0}$. The group $\mathbb Z/1$ is contractible, and in ${\mathbb Z/(n+2)}$ the residue of $1$ is not zero.

```agda
cyclic : (n : ℕ) → TrivialOrNontrivial (ℤAbGroup/ n)
cyclic zero = inr ∣ pos 1 , (λ p → snotz (injPos p)) ∣₁
cyclic (suc zero) = inl isContrFin1
cyclic (suc (suc n)) = inr ∣ (1 , tt) , (λ p → snotz (cong fst p)) ∣₁
```

A product of contractible groups is contractible. If one factor has an element distinct from zero, pair it with zero in the other factor.

```agda
product : (H K : AbGroup₀)
  → TrivialOrNontrivial H → TrivialOrNontrivial K → TrivialOrNontrivial (AbDirProd H K)
product H K (inl cH) (inl cK) = inl (isContrΣ cH (λ _ → cK))
product H K (inr nH) _ = inr (PT.map
  (λ (x , ne) → (x , AbGroupStr.0g (snd K)) , (λ p → ne (cong fst p))) nH)
product H K (inl _) (inr nK) = inr (PT.map
  (λ (y , ne) → (AbGroupStr.0g (snd H) , y) , (λ p → ne (cong snd p))) nK)

trivialOrNontrivial : (A : AbGroup₀) → isFinitelyPresented A → TrivialOrNontrivial A
trivialOrNontrivial = indFP TrivialOrNontrivial isPropTrivialOrNontrivial cyclic product
```
