# Maps from finite projective spaces with nonzero bottom class

Fix a prime $p$. For each $1\le j<p$, we prove that there merely exists a map $g:\mathbb{CP}^j\to\Omega S^3$ whose restriction to the bottom $S^2$ has nonzero value in $\mathbb F_p$. Here the value is obtained by pulling the degree-two loop class back to $S^2$ and evaluating it under $H^2(S^2;\mathbb F_p)\cong\mathbb F_p$. In particular, we can reach $\mathbb{CP}^{p-1}$ with a class still detected on the projective line.

```agda
module Stages where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.CommRing using (CommRingStr; module Units)
open import Cubical.Algebra.Field using (FieldStr)
open import Cubical.Data.Fin using (Fin; fzero)
open import Cubical.Data.Fin.Arithmetic using (_+ₘ_; _·ₘ_)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_)
open import Cubical.Data.Nat.Order using (_<_; L≤^suc; suc-<; suc-≤-suc; zero-<suc)
open import Cubical.Data.Sigma using (Σ-syntax)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Properties using (toSusp)
open import Cubical.Relation.Nullary using (¬_)
import BottomClass
open import Extension using (LoopsS³; loopPower; bottomSphere; extendProjectiveStage; sphereDegree)
open import JoinDegree using (fiberPowerDegree)
open import PolynomialRoots using (powerWitness)
open import Primes using (IsPrime)
open import Projective using (CP; lineIso; fiberPower; sphereFiberIso)
open import Residues using (residueRing; residueField; reduce; reduce-add)

private
  module Induction (n : ℕ) (prime : IsPrime (suc n))
    (topDegree : (s q : ℕ) → sphereDegree (sphereFiberIso s) (fiberPower s q) ≡ pos (q ^ suc s))
    (value : (S₊ 2 → LoopsS³) → Fin (suc n))
    (initial : value (toSusp (S₊∙ 2)) ≡ reduce n 1)
    (valuePower : (k : ℕ) (f : S₊ 2 → LoopsS³)
                → value (loopPower k ∘ f) ≡ reduce n k ·ₘ value f)
    where
    private
      module R = CommRingStr (snd (residueRing n))
      module F = FieldStr (snd (residueField n prime))

      Stage : ℕ → Type
      Stage m = Σ[ g ∈ (CP (suc m) → LoopsS³) ] ¬ (value (g ∘ bottomSphere m) ≡ fzero)

```

The indices in `Stage m` are $p=n+1$ and $j=m+1$. The first stage is $\mathbb{CP}^1\simeq S^2$. Compose this identification with the map $S^2\to\Omega S^3$ adjoint to the identity of $S^3$. Restricting along the bottom sphere cancels the identification with its inverse, so `initial` computes the value as $1\in\mathbb F_p$.

```agda
      first : Stage zero
      first = toSusp (S₊∙ 2) ∘ Iso.fun lineIso , λ eq → F.0≢1 (sym eq ∙ unit-value)
        where
        unit-value : value (toSusp (S₊∙ 2) ∘ Iso.fun lineIso ∘ bottomSphere zero) ≡ R.1r
        unit-value = cong value (funExt λ x → cong (toSusp (S₊∙ 2)) (Iso.sec lineIso x))
                   ∙ initial

```

For the step from $\mathbb{CP}^{d-1}$ to $\mathbb{CP}^d$, we have $d=m+2<p$. The attaching sphere is a join of $d$ circles, so the projective power map for $q$ acts there by degree $q^d$ and on the bottom sphere by degree $q$. The [projective extension](Extension.lagda.md) therefore raises the previous bottom map to the power $k=q^d-q$. In the code, `gap` supplies a natural number $k$ with $k+q=q^d$.

We choose $q$ so that this exponent survives reduction modulo $p$. The monic polynomial $X^d-X$ has at most $d$ roots in $\mathbb F_p$. Since $d<p$, `powerWitness` supplies $q$ with distinct residues $q^d$ and $q$. If $k$ reduced to zero, reducing the equality $k+q=q^d$ would identify those residues. [The finite-field root argument](PolynomialRoots.lagda.md)

```agda
      next : (m : ℕ) → suc (suc m) < suc n → Stage m → PT.∥ Stage (suc m) ∥₁
      next m below (g , detected) = PT.map keep (extendProjectiveStage m q k g degree)
        where
        d = suc (suc m)
        q-choice = powerWitness n prime d (suc-≤-suc zero-<suc) below
        q = fst q-choice
        gap = L≤^suc q (suc m)
        k = fst gap
        degree = topDegree (suc m) q ∙ cong pos (sym (snd gap))

        nonzero-factor : ¬ (reduce n k ≡ fzero)
        nonzero-factor zero-k = snd q-choice
          (sym (R.+IdL (reduce n q)) ∙ cong (_+ₘ reduce n q) (sym zero-k)
           ∙ sym (reduce-add n k q) ∙ cong (reduce n) (snd gap))

```

Let $x$ be the value of the previous bottom map. The restriction formula and `valuePower` give the new bottom value as $\bar{k}x$. The induction hypothesis says $x\ne0$, so $x$ is a unit. Multiplying by its inverse would turn $\bar{k}x=0$ into $\bar{k}=0$, contrary to `nonzero-factor`. This proves that each extension supplied by the preceding step has the required nonzero restriction.

```agda
        keep : Σ[ h ∈ (CP (suc (suc m)) → LoopsS³) ]
                 (h ∘ bottomSphere (suc m) ≡ loopPower k ∘ g ∘ bottomSphere m)
             → Stage (suc m)
        keep (h , restrict) = h , λ zero-value → nonzero-factor
          (Units.UnitsAreNotZeroDivisors (residueRing n) x ⦃ F.hasInverse x detected ⦄
            (reduce n k) (sym (valuePower k (g ∘ bottomSphere m))
                         ∙ sym (cong value restrict) ∙ zero-value))
          where x = value (g ∘ bottomSphere m)

```

The induction concludes in a propositional truncation. At each step we can use the merely existing map from the previous stage because the conclusion is again a mere existence statement. The public `stage` instantiates the induction with the [degree of the map on the attaching sphere](JoinDegree.lagda.md) and the [evaluation of the bottom class](BottomClass.lagda.md).

```agda
    stage : (m : ℕ) → suc m < suc n → PT.∥ Stage m ∥₁
    stage zero _ = PT.∣ first ∣₁
    stage (suc m) below = PT.rec PT.squash₁ (next m below) (stage m (suc-< below))

module _ (n : ℕ) (prime : IsPrime (suc n)) where
  private module B = BottomClass.BottomClass n

  stage : (m : ℕ) → suc m < suc n
    → PT.∥ Σ[ g ∈ (CP (suc m) → LoopsS³) ] ¬ (B.value (g ∘ bottomSphere m) ≡ fzero) ∥₁
  stage = Induction.stage n prime fiberPowerDegree B.value B.initial B.valuePower
```
