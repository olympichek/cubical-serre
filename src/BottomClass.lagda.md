# Evaluating the loop class on the bottom sphere

For a map $f : S^2 \to \Omega S^3$ we measure its effect on degree-two cohomology. Fix a commutative coefficient ring $R$, and let $G$ be its additive group. The fundamental class of $S^2$ corresponds to $1\in R$ under $H^2(S^2;G)\cong G$. We choose its based representative `generator` with values in $K(G,2)$.

```agda
{-# OPTIONS --lossy-unification #-}

module BottomClass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Algebra.CommRing.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Fin.Arithmetic using (_·ₘ_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp.Properties using (toSusp)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ; _+ₕ_)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
  using (Hⁿ[Sⁿ,G]≅G; gen-HⁿSⁿ-raw; gen-HⁿSⁿ-raw↦1)
open import Extension using (LoopsS³; loopPower)
open import LoopCup using (loop-cocycle; loop-cocycle-∙; loop-cocycle-refl;
                                 loop-cocycle-meridian)
open import Residues using (residueRing; reduce; fromℕ-reduce)

private module SphereEvaluation (R : CommRing ℓ-zero) where
  private
    module C = CommRingStr (snd R)
    G = CommRing→AbGroup R
    e = Hⁿ[Sⁿ,G]≅G G 1

  generator : S₊ 2 → EM G 2
  generator = fst (gen-HⁿSⁿ-raw (CommRing→Ring R) 2)

  generator-based : generator (ptSn 2) ≡ 0ₖ {G = G} 2
  generator-based = refl

```

The coefficient map `coef` evaluates a cohomology class under this isomorphism. It sends the zero class to $0$, sums to sums, and the class of our chosen generator to $1$. These three equations let us calculate with coefficients without unfolding the construction of the sphere cohomology isomorphism.

```agda
  private
    abstract
      coef : coHom 2 G (S₊ 2) → fst R
      coef = fst (fst e)

      coef-zero : coef (0ₕ 2) ≡ C.0r
      coef-zero = IsGroupHom.pres1 (snd e)

      coef-add : (x y : coHom 2 G (S₊ 2)) → coef (x +ₕ y) ≡ coef x C.+ coef y
      coef-add = IsGroupHom.pres· (snd e)

      evaluates-to-one : coef ∣ generator ∣₂ ≡ C.1r
      evaluates-to-one = gen-HⁿSⁿ-raw↦1 (CommRing→Ring R) 2

```

Looping the suspension of `generator` gives a cocycle $u : \Omega S^3 \to K(G,2)$. We define the value of $f$ by evaluating the class of $u\circ f$ on $S^2$. For the suspension map $S^2\to\Omega S^3$, the meridian computation identifies this composite with `generator`, giving value $1$. Conversely, if $u\circ f$ represents zero, its value is $0$. [The loop cocycle and its meridian computation](LoopCup.lagda.md)

```agda
  value : (S₊ 2 → LoopsS³) → fst R
  value f = coef ∣ loop-cocycle {G = G} generator ∘ f ∣₂

  initial : value (toSusp (S₊∙ 2)) ≡ C.1r
  initial = cong (λ h → coef ∣ h ∣₂)
              (funExt (loop-cocycle-meridian {G = G} generator generator-based))
          ∙ evaluates-to-one

  valueZero : (f : S₊ 2 → LoopsS³)
            → ∣ loop-cocycle {G = G} generator ∘ f ∣₂ ≡ 0ₕ 2 {G = G} → value f ≡ C.0r
  valueZero f p = cong coef p ∙ coef-zero

```

Taking the *k*th power of $f$ means concatenating the loop $f(z)$ with itself $k$ times at each $z$. The constant loop maps to zero under $u$, and loop concatenation maps to addition. Each successor step therefore adds one copy of the value of $f$. Distributivity in $R$ identifies the resulting sum with $k\mspace{3mu}\mathrm{value}(f)$.

```agda
  valuePower′ : (k : ℕ) (f : S₊ 2 → LoopsS³)
             → value (loopPower k ∘ f) ≡ RingTheory.fromℕ (CommRing→Ring R) k C.· value f
  valuePower′ zero f = valueZero (loopPower 0 ∘ f)
      (cong ∣_∣₂ (funExt (λ _ → loop-cocycle-refl {G = G} generator)))
    ∙ sym (RingTheory.0LeftAnnihilates (CommRing→Ring R) (value f))
  valuePower′ (suc k) f =
      cong (λ h → coef ∣ h ∣₂)
        (funExt λ x → loop-cocycle-∙ {G = G} generator (f x) (loopPower k (f x)))
    ∙ coef-add ∣ loop-cocycle {G = G} generator ∘ f ∣₂
               ∣ loop-cocycle {G = G} generator ∘ loopPower k ∘ f ∣₂
    ∙ cong₂ C._+_ (sym (C.·IdL (value f))) (valuePower′ k f)
    ∙ sym (C.·DistL+ C.1r (RingTheory.fromℕ (CommRing→Ring R) k) (value f))
    ∙ cong (C._· value f) (fromSuc k)
    where
    fromSuc : (k : ℕ) → C.1r C.+ RingTheory.fromℕ (CommRing→Ring R) k
                      ≡ RingTheory.fromℕ (CommRing→Ring R) (suc k)
    fromSuc zero = C.+IdR C.1r
    fromSuc (suc _) = refl

```

For coefficients in $\mathbb Z/(n+1)$, the natural-number scalar $k$ is represented by its residue `reduce n k`. The specialized formula expresses the new value using modular multiplication. [Reduction to residues](Residues.lagda.md)

```agda
module BottomClass (n : ℕ) where
  open SphereEvaluation (residueRing n) public
    using (generator; generator-based; value; valueZero; initial)

  valuePower : (k : ℕ) (f : S₊ 2 → LoopsS³)
             → value (loopPower k ∘ f) ≡ reduce n k ·ₘ value f
  valuePower k f = SphereEvaluation.valuePower′ (residueRing n) k f
                 ∙ cong (_·ₘ value f) (fromℕ-reduce n k)
```
