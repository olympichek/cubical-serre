# The homotopy class of an attaching map

Suppose $g : \mathbb{CP}^n \to \Omega S^3$ admits no extension to $\mathbb{CP}^{n+1}$. The latter space is obtained by attaching a $(2n+2)$-cell. Composing its attaching map $S^{2n+1} \to \mathbb{CP}^n$ with $g$ gives the boundary we use to exhibit a nonidentity element of $\pi_{2n+2}(S^3)$. [The projective cell attachment](Projective.lagda.md)

```agda
module Obstruction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso)
open import Cubical.Data.Empty as ⊥ using (⊥; isProp⊥)
open import Cubical.Data.Nat using (ℕ; suc; doubleℕ)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.SetTruncation using (∣_∣₂; PathIdTrunc₀Iso)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π; 1π; π'Gr≅πGr; GrIso-πΩ-π)
open import Cubical.Relation.Nullary using (¬_)
open import Projective using (CP; HopfFiber; sphereFiberIso; attach; include; extend)

```

Let $b : S^{2n+1}\to\Omega S^3$ be this composite and set $c=b(\ast)$ at the sphere's base point. The function $z\mapsto b(z)\cdot c^{-1}$ sends that point to $c\cdot c^{-1}$, canonically equal to the constant loop. It thus defines a pointed map even though $g$ has no base-point condition. Taking its homotopy class and using $\pi_{2n+1}(\Omega S^3)\cong\pi_{2n+2}(S^3)$ gives the element in `attaching-class`.

```agda
attaching-class : (n : ℕ) (g : CP n → fst (Ω (S₊∙ 3)))
  → ((h : CP (suc n) → fst (Ω (S₊∙ 3))) → ((x : CP n) → h (include n x) ≡ g x) → ⊥)
  → Σ[ x ∈ π (suc (suc (doubleℕ n))) (S₊∙ 3) ]
      ¬ (x ≡ 1π (suc (suc (doubleℕ n))) {A = S₊∙ 3})
attaching-class n g obstruction = Iso.fun (fst e) ∣ normalized ∣₂ , nonzero
  where
  d = doubleℕ n
  L = Ω (S₊∙ 3)
  sphere = sphereFiberIso n

  boundary : S₊ (suc d) → fst L
  boundary z = g (attach n (Iso.inv sphere z))

  c = boundary (ptSn (suc d))

  normalized : S₊∙ (suc d) →∙ L
  normalized = (λ z → boundary z ∙ sym c) , rCancel c

  e = compGroupIso (π'Gr≅πGr d L) (GrIso-πΩ-π {A = S₊∙ 3} d)

```

Suppose the element is the identity. The group isomorphism reflects equality and preserves the identity, so the set-truncated class of `normalized` equals that of the constant pointed map. By `PathIdTrunc₀Iso`, there merely exists an equality between those pointed maps. Our goal is the empty proposition, so we may use such an equality inside the contradiction.

```agda
  nonzero : ¬ (Iso.fun (fst e) ∣ normalized ∣₂ ≡ 1π (suc (suc d)) {A = S₊∙ 3})
  nonzero trivial = PT.rec isProp⊥ conclude (Iso.fun PathIdTrunc₀Iso pointed-trivial)
    where
    pointed-trivial = isoFunInjective (e .fst) ∣ normalized ∣₂ _
      (trivial ∙ sym (IsGroupHom.pres1 (e .snd)))

```

At each $z$ the equality gives $b(z)\cdot c^{-1}=1$. Multiplying on the right by $c$ gives $b(z)=c$. The reversed equality, transported to the model `HopfFiber n` of the attaching sphere, is exactly the filler that `extend` requires. The resulting map agrees with $g$ on the old stage by computation, contradicting the hypothesis.

```agda
    conclude : normalized ≡ ((λ _ → refl) , refl) → ⊥
    conclude null = obstruction (extend n g c filler) (λ _ → refl)
      where
      filler : (u : HopfFiber n) → c ≡ g (attach n u)
      filler u =
          lUnit c
        ∙ cong (_∙ c) (sym (funExt⁻ (cong fst null) (Iso.fun sphere u)))
        ∙ sym (assoc _ _ c)
        ∙ cong (boundary (Iso.fun sphere u) ∙_) (lCancel c)
        ∙ sym (rUnit _)
        ∙ cong (λ z → g (attach n z)) (Iso.ret sphere u)
```
