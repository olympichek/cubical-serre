# The loop class of an even-dimensional sphere

Let $a=2i+1$ and consider the sphere $S^{a+1}=\Sigma S^a$ of even dimension. Its loop space carries the [twisted class](TwistedClass.lagda.md) of degree $2a$ built from the generator of $H^a(S^a;\mathbb Z/p)$. The *p*th cup power of this class vanishes, and for an odd prime $p$ the class is detected by the [commutator map](Samelson.lagda.md) $S^{2a}\to\Omega S^{a+1}$. Together these facts form the [loop class](LoopClass.lagda.md) used in the argument for a general sphere.

```agda
{-# OPTIONS --lossy-unification #-}
module EvenSphere where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Transport using (subst⁻Subst; substSubst⁻)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.CommRing.Base using (CommRing→Ring; CommRing→AbGroup)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Fin using (fzero)
open import Cubical.Data.Nat
  using (ℕ; zero; suc; _+_; _·_; doubleℕ; +-suc; snotz; isEvenT; module PlusBis)
open import Cubical.Data.Nat.Mod using (<→mod≡id)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inr)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SetTruncation using (∣_∣₂; PathIdTrunc₀Iso)
open import Cubical.HITs.SmashProduct.Base using (_⋀_)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso)
open import Cubical.HITs.Susp.Base using (Susp; north)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ; subst-EM-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (isContr-Hᵐ⁺ⁿ[Sⁿ,G])
open import Cubical.Relation.Nullary using (¬_)
open import GradedPower using (gradedPower; gradedPower-cast)
open import LoopClass using (LoopClass)
open import Residues using (residueRing; reduce; reduce-add; residue-characteristic)
open import Samelson using (module Commutator)
open import TwistedClass using (module Twisted)

open PlusBis
```

## Degree bookkeeping

The twisted class has degree $a+a$ in the library's indexing of cup products, while the general argument indexes the class by $2a$ computed with `doubleℕ`. The two agree by an induction, and doubles are even. Transporting a cocycle along such an equality of degrees transports its cohomology class.

```agda
private
  double-path : (m : ℕ) → m + m ≡ doubleℕ m
  double-path zero = refl
  double-path (suc m) = cong suc (+-suc m m) ∙ cong (λ k → suc (suc k)) (double-path m)

  even-double : (m : ℕ) → isEvenT (doubleℕ m)
  even-double zero = tt
  even-double (suc m) = even-double m

  even-sum : (m : ℕ) → isEvenT (m + m)
  even-sum m = subst isEvenT (sym (double-path m)) (even-double m)

  cast-class : ∀ {ℓ} {G : AbGroup ℓ-zero} {X : Type ℓ} {k k' : ℕ} (e : k ≡ k')
    (f : X → EM G k)
    → subst (λ m → coHom m G X) e ∣ f ∣₂ ≡ ∣ (λ x → subst (EM G) e (f x)) ∣₂
  cast-class {G = G} {X} {k} = J
    (λ k' e → (f : X → EM G k)
            → subst (λ m → coHom m G X) e ∣ f ∣₂ ≡ ∣ (λ x → subst (EM G) e (f x)) ∣₂)
    (λ f → transportRefl ∣ f ∣₂ ∙ cong ∣_∣₂ (funExt λ x → sym (transportRefl (f x))))
```

## The class and its *p*th power

Fix $i$ and a modulus $p=n+1$. The cocycle is the twisted class for the generator $u$ of $H^a(S^a;\mathbb Z/p)$, transported to degree $2a$. It vanishes on the constant loop. The square of $[u]$ lies in $H^{2a}(S^a)$, which is trivial, and $a$ is odd. These are the hypotheses under which the *p*th power of the twisted class is zero.

```agda
module _ (i n : ℕ) (odd-prime : 2 < suc n) where
  private
    R = residueRing n
    G = CommRing→AbGroup R
    a' = doubleℕ i
    a = suc a'
    d = a +' a
    d' = doubleℕ a
    A = S₊ a
    L = Path (Susp A) north north

    open Commutator R a' (even-double i)
    open Twisted R a' generator

    e : d ≡ d'
    e = cong (λ m → suc (suc m)) (double-path a')

    square : ∣ generator ∣₂ ⌣[ R ]C ∣ generator ∣₂ ≡ 0ₕ d {G = G}
    square = isContr→isProp
      (subst (λ m → isContr (coHom m G A)) (cong suc (+-suc a' a'))
             (isContr-Hᵐ⁺ⁿ[Sⁿ,G] G a' a')) _ _

    cocycle : L → EM G d'
    cocycle q = subst (EM G) e (north-class q)

    cocycle-refl : cocycle refl ≡ 0ₖ {G = G} d'
    cocycle-refl = cong (subst (EM G) e) north-class-refl ∙ subst-EM-0ₖ e

    power-zero : gradedPower {R = R} d' (suc n) ∣ cocycle ∣₂ ≡ 0ₕ (suc n · d') {G = G}
    power-zero =
        cong (gradedPower {R = R} d' (suc n)) (sym (cast-class e north-class))
      ∙ gradedPower-cast {R = R} e (suc n) ∣ north-class ∣₂
          (twisted-power-zero (even-double i) (even-sum a') square n
            (residue-characteristic n))
```

## The detecting map

The commutator factors through $S^a\wedge S^a$. We precompose with the equivalence $S^{2a}\simeq S^a\wedge S^a$, again adjusting the index of the sphere. Every point of the smash product is in the image of this equivalence. If the cocycle were null on the detecting sphere, it would therefore be null on the smash product, and in particular on every commutator.

```agda
    smash : Type
    smash = S₊∙ a ⋀ S₊∙ a

    index : d' ≡ a + a
    index = sym (double-path a)

    sphere = SphereSmashIso a a

    θ : S₊ d' → smash
    θ s = Iso.inv sphere (subst S₊ index s)

    θ⁻¹ : smash → S₊ d'
    θ⁻¹ t = subst S₊ (sym index) (Iso.fun sphere t)

    θ-section : (t : smash) → θ (θ⁻¹ t) ≡ t
    θ-section t = cong (Iso.inv sphere) (substSubst⁻ S₊ index (Iso.fun sphere t))
                ∙ Iso.ret sphere t

    detector : S₊ d' → L
    detector s = smashCommutator (θ s)

    null-on-smash : (cocycle ∘ detector ≡ λ _ → 0ₖ {G = G} d')
      → (t : smash) → north-class (smashCommutator t) ≡ 0ₖ {G = G} d
    null-on-smash null t =
        sym (subst⁻Subst (EM G) e (north-class (smashCommutator t)))
      ∙ cong (subst (EM G) (sym e))
          ( cong (λ t' → cocycle (smashCommutator t')) (sym (θ-section t))
          ∙ funExt⁻ null (θ⁻¹ t))
      ∙ subst-EM-0ₖ (sym e)
```

The residue of $2$ modulo $p>2$ is nonzero, since $2$ is its own remainder. The [commutator calculation](Samelson.lagda.md) then shows that the cocycle is not null on the commutators. A vanishing class on the detecting sphere would give a mere null-homotopy, and the conclusion is the empty proposition.

```agda
    two-nonzero : ¬ (reduce n 2 ≡ fzero)
    two-nonzero eq = snotz (sym (<→mod≡id 2 (suc n) odd-prime) ∙ cong fst eq)

    detected : ¬ (∣ cocycle ∘ detector ∣₂ ≡ 0ₕ d' {G = G})
    detected zero-class = PT.rec isProp⊥
      (λ null → commutator-detected
        (λ eq → two-nonzero (reduce-add n 1 1 ∙ eq))
        (funExt λ pair → null-on-smash null (inr pair)))
      (Iso.fun PathIdTrunc₀Iso zero-class)

  evenLoopClass : LoopClass (doubleℕ i) (doubleℕ i) n
  evenLoopClass = cocycle , cocycle-refl , power-zero , detector , detected
```
