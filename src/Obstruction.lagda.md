# The homotopy class of an attaching map

Let $Y$ be a pointed type. A map $b:S^{2n+1}\to\Omega Y$ represents an element of $\pi_{2n+2}(Y)$, and that element is the identity only if $b$ is merely constant. Suppose $g : \mathbb{CP}^n \to \Omega Y$ admits no extension to $\mathbb{CP}^{n+1}$. The latter space is obtained by attaching a $(2n+2)$-cell. Composing its attaching map $S^{2n+1} \to \mathbb{CP}^n$ with $g$ therefore gives a nonidentity element of $\pi_{2n+2}(Y)$. [The projective cell attachment](Projective.lagda.md)

```agda
module Obstruction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (Pointed; typ; _→∙_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso)
open import Cubical.Data.Empty as ⊥ using (⊥; isProp⊥)
open import Cubical.Data.Nat using (ℕ; suc; doubleℕ)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.SetTruncation using (∣_∣₂; PathIdTrunc₀Iso)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π; 1π; π'Gr≅πGr; GrIso-πΩ-π)
open import Cubical.Relation.Nullary using (¬_)
open import Projective using (CP; HopfFiber; sphereFiberIso; attach; include; extend)

```

Set $c=b(\ast)$ at the sphere's base point. The function $z\mapsto b(z)\cdot c^{-1}$ sends that point to $c\cdot c^{-1}$, canonically equal to the constant loop. It thus defines a pointed map even though $b$ has no base-point condition. Taking its homotopy class and using $\pi_{2n+1}(\Omega Y)\cong\pi_{2n+2}(Y)$ gives `sphereClass`.

```agda
module _ {ℓ} (Y : Pointed ℓ) (n : ℕ) (b : HopfFiber n → typ (Ω Y)) where
  private
    d = doubleℕ n
    L = Ω Y
    sphere = sphereFiberIso n

    boundary : S₊ (suc d) → typ L
    boundary z = b (Iso.inv sphere z)

    c = boundary (ptSn (suc d))

    normalized : S₊∙ (suc d) →∙ L
    normalized = (λ z → boundary z ∙ sym c) , rCancel c

    e = compGroupIso (π'Gr≅πGr d L) (GrIso-πΩ-π {A = Y} d)

  sphereClass : π (suc (suc d)) Y
  sphereClass = Iso.fun (fst e) ∣ normalized ∣₂
```

Suppose the class is the identity. The group isomorphism reflects equality and preserves the identity, so the set-truncated class of `normalized` equals that of the constant pointed map. By `PathIdTrunc₀Iso`, there merely exists an equality between those pointed maps. At each $z$ it gives $b(z)\cdot c^{-1}=1$, and multiplying on the right by $c$ gives $b(z)=c$. Transported to the model `HopfFiber n` of the sphere, the reversed equality says that $b$ is merely constant.

```agda
  sphereClass-trivial : sphereClass ≡ 1π (suc (suc d)) {A = Y}
    → ∥ Σ[ c ∈ typ L ] ((u : HopfFiber n) → c ≡ b u) ∥₁
  sphereClass-trivial trivial = PT.map (λ null → c , filler null)
    (Iso.fun PathIdTrunc₀Iso pointed-trivial)
    where
    pointed-trivial = isoFunInjective (e .fst) ∣ normalized ∣₂ _
      (trivial ∙ sym (IsGroupHom.pres1 (e .snd)))

    filler : normalized ≡ ((λ _ → refl) , refl) → (u : HopfFiber n) → c ≡ b u
    filler null u =
        lUnit c
      ∙ cong (_∙ c) (sym (funExt⁻ (cong fst null) (Iso.fun sphere u)))
      ∙ sym (assoc _ _ c)
      ∙ cong (boundary (Iso.fun sphere u) ∙_) (lCancel c)
      ∙ sym (rUnit _)
      ∙ cong b (Iso.ret sphere u)
```

For the attaching map, a constant composite with $g$ is exactly the filler that `extend` requires. The resulting map agrees with $g$ on the old stage by computation. So if $g$ has no extension, the class of the attaching map is not the identity.

```agda
attaching-class : ∀ {ℓ} (Y : Pointed ℓ) (n : ℕ) (g : CP n → typ (Ω Y))
  → ((h : CP (suc n) → typ (Ω Y)) → ((x : CP n) → h (include n x) ≡ g x) → ⊥)
  → Σ[ x ∈ π (suc (suc (doubleℕ n))) Y ] ¬ (x ≡ 1π (suc (suc (doubleℕ n))) {A = Y})
attaching-class Y n g obstruction = sphereClass Y n b , λ trivial →
  PT.rec isProp⊥ (λ (c , filler) → obstruction (extend n g c filler) (λ _ → refl))
    (sphereClass-trivial Y n b trivial)
  where
  b = g ∘ attach n
```
