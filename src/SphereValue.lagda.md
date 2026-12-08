# Evaluating a loop class on a sphere

Let $b:\Omega Y\to K(G,m+1)$ be a cocycle that vanishes on the constant loop, and let $f:S^{m+1}\to\Omega Y$. We show that the class of $b\circ f^k$ is $k$ times the class of $b\circ f$, where $f^k$ is the pointwise $k$-fold power. No additivity of $b$ is assumed. With coefficients in $\mathbb Z/(n+1)$ this gives the value function used in the induction over the projective stages.

```agda
{-# OPTIONS --lossy-unification #-}
module SphereValue where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Pointed using (Pointed; typ; _→∙_; _∘∙_; idfun∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.CommRing.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Fin using (Fin; fzero)
open import Cubical.Data.Fin.Arithmetic using (_·ₘ_)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (∙Π; ∙Π∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (EM→ΩEM+1; ΩEM+1→EM; Iso-EM-ΩEM+1; EM→ΩEM+1-0ₖ; ΩEM+1→EM-refl; ΩEM+1→EM-hom;
         isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ; _+ₕ_)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sⁿ,G]≅G)
open import Cubical.Relation.Nullary using (¬_)
open import Extension using (loopPower; loopSphereSum; sphereMultiple; multipleAction)
open import Residues using (residueRing; reduce; fromℕ-reduce)
```

## Pinch sums in an Eilenberg–MacLane space

The pinch sum of two pointed maps $\alpha,\beta:S^{m+1}\to K(G,m+1)$ is their pointwise sum. To see this, pass through the equivalence $K(G,m+1)\simeq\Omega K(G,m+2)$. For loop-valued maps the pinch sum is the pointwise concatenation by `loopSphereSum`, and the inverse equivalence carries concatenation to addition. [Pinch sums of loop-valued maps](Extension.lagda.md)

```agda
private
  module _ (G : AbGroup ℓ-zero) (m : ℕ) where
    private
      K = EM∙ G (suc m)
      L = Ω (EM∙ G (suc (suc m)))

      toLoop : K →∙ L
      toLoop = EM→ΩEM+1 {G = G} (suc m) , EM→ΩEM+1-0ₖ {G = G} (suc m)

      fromLoop : L →∙ K
      fromLoop = ΩEM+1→EM {G = G} (suc m) , ΩEM+1→EM-refl {G = G} (suc m)

      roundTrip : (α : S₊∙ (suc m) →∙ K) → fromLoop ∘∙ (toLoop ∘∙ α) ≡ α
      roundTrip α = →∙Homogeneous≡ (isHomogeneousEM {G = G} (suc m))
        (funExt λ x → Iso.ret (Iso-EM-ΩEM+1 {G = G} (suc m)) (fst α x))

    pinchSum : (α β : S₊∙ (suc m) →∙ K)
      → fst (∙Π {n = suc m} α β) ≡ λ x → fst α x +ₖ fst β x
    pinchSum α β =
        cong fst (cong₂ (∙Π {n = suc m}) (sym (roundTrip α)) (sym (roundTrip β)))
      ∙ cong fst (sym (∙Π∘∙ m (toLoop ∘∙ α) (toLoop ∘∙ β) fromLoop))
      ∙ cong (ΩEM+1→EM {G = G} (suc m) ∘_) (loopSphereSum m (toLoop ∘∙ α) (toLoop ∘∙ β))
      ∙ funExt (λ x →
          ΩEM+1→EM-hom {G = G} (suc m) (fst (toLoop ∘∙ α) x) (fst (toLoop ∘∙ β) x)
        ∙ cong₂ _+ₖ_ (Iso.ret (Iso-EM-ΩEM+1 {G = G} (suc m)) (fst α x))
                     (Iso.ret (Iso-EM-ΩEM+1 {G = G} (suc m)) (fst β x)))
```

The $k$-fold pinch sum of the identity of $S^{m+1}$ was used to represent the map of degree $k$. Precomposing a pointed $v:S^{m+1}\to K(G,m+1)$ with it gives the pointwise $k$-fold sum of $v$, by induction on $k$ and naturality of the pinch sum.

```agda
    multipleₖ : ℕ → EM G (suc m) → EM G (suc m)
    multipleₖ zero y = 0ₖ {G = G} (suc m)
    multipleₖ (suc k) y = y +ₖ multipleₖ k y

    multipleSum : (k : ℕ) (v : S₊∙ (suc m) →∙ K)
      → fst v ∘ fst (sphereMultiple m k) ≡ λ x → multipleₖ k (fst v x)
    multipleSum zero v = funExt λ _ → snd v
    multipleSum (suc k) v =
        cong fst (∙Π∘∙ m (idfun∙ _) (sphereMultiple m k) v)
      ∙ pinchSum (v ∘∙ idfun∙ _) (v ∘∙ sphereMultiple m k)
      ∙ funExt (λ x → cong (fst v x +ₖ_) (funExt⁻ (multipleSum k v) x))

    multipleₕ : ℕ → coHom (suc m) G (S₊ (suc m)) → coHom (suc m) G (S₊ (suc m))
    multipleₕ zero x = 0ₕ (suc m) {G = G}
    multipleₕ (suc k) x = x +ₕ multipleₕ k x

    multipleClass : (k : ℕ) (g : S₊ (suc m) → EM G (suc m))
      → ∣ (λ x → multipleₖ k (g x)) ∣₂ ≡ multipleₕ k ∣ g ∣₂
    multipleClass zero g = refl
    multipleClass (suc k) g = cong (∣ g ∣₂ +ₕ_) (multipleClass k g)
```

## Powers of a loop-valued map

Suppose every loop in $Y$ is merely equal to the constant loop. Then $f$ merely sends the base point of the sphere to the constant loop, which makes $f$ and $b\circ f$ pointed. The pointwise power $f^k$ is $f$ precomposed with the $k$-fold pinch sum of the identity, so the preceding calculation applies to $v=b\circ f$. The conclusion is an equality in a set, so the merely existing pointing may be used.

```agda
module _ {ℓ} (Y : Pointed ℓ) (connected : (p : typ (Ω Y)) → ∥ p ≡ refl ∥₁)
  (G : AbGroup ℓ-zero) (m : ℕ)
  (b : typ (Ω Y) → EM G (suc m)) (b-refl : b refl ≡ 0ₖ {G = G} (suc m)) where

  classMultiple : ℕ → coHom (suc m) G (S₊ (suc m)) → coHom (suc m) G (S₊ (suc m))
  classMultiple = multipleₕ G m

  classPower : (k : ℕ) (f : S₊ (suc m) → typ (Ω Y))
    → ∣ b ∘ loopPower k ∘ f ∣₂ ≡ classMultiple k ∣ b ∘ f ∣₂
  classPower k f = PT.rec (squash₂ _ _) pointed (connected (f (ptSn (suc m))))
    where
    pointed : f (ptSn (suc m)) ≡ refl → ∣ b ∘ loopPower k ∘ f ∣₂ ≡ classMultiple k ∣ b ∘ f ∣₂
    pointed p =
        cong ∣_∣₂ (cong (b ∘_) (sym (multipleAction m k {Y = Y} (f , p)))
                  ∙ multipleSum G m k (b ∘ f , cong b p ∙ b-refl))
      ∙ multipleClass G m k (b ∘ f)
```

## Values in a residue ring

Take $G$ to be the additive group of $\mathbb Z/(n+1)$. The isomorphism $H^{m+1}(S^{m+1};G)\cong G$ assigns to $f$ the value of $b\circ f$. It is a group isomorphism, so it vanishes only on the zero class and takes a $k$-fold sum to $k$ times the value. As in the [degree-two case](BottomClass.lagda.md), the scalar $k$ is represented by its residue.

```agda
module Value (n : ℕ) {ℓ} (Y : Pointed ℓ) (connected : (p : typ (Ω Y)) → ∥ p ≡ refl ∥₁)
  (m : ℕ)
  (b : typ (Ω Y) → EM (CommRing→AbGroup (residueRing n)) (suc m))
  (b-refl : b refl ≡ 0ₖ {G = CommRing→AbGroup (residueRing n)} (suc m)) where
  private
    R = residueRing n
    module C = CommRingStr (snd R)
    G = CommRing→AbGroup R
    e = Hⁿ[Sⁿ,G]≅G G m
    H = coHom (suc m) G (S₊ (suc m))

    abstract
      coef : H → fst R
      coef = fst (fst e)

      coef-zero : coef (0ₕ (suc m) {G = G}) ≡ C.0r
      coef-zero = IsGroupHom.pres1 (snd e)

      coef-add : (x y : H) → coef (x +ₕ y) ≡ coef x C.+ coef y
      coef-add = IsGroupHom.pres· (snd e)

      coef-injective : (x : H) → coef x ≡ C.0r → x ≡ 0ₕ (suc m) {G = G}
      coef-injective x p = isoFunInjective (equivToIso (fst e)) x (0ₕ (suc m) {G = G})
        (p ∙ sym (IsGroupHom.pres1 (snd e)))

    coef-multiple : (k : ℕ) (x : H)
      → coef (classMultiple Y connected G m b b-refl k x)
      ≡ RingTheory.fromℕ (CommRing→Ring R) k C.· coef x
    coef-multiple zero x =
      coef-zero ∙ sym (RingTheory.0LeftAnnihilates (CommRing→Ring R) (coef x))
    coef-multiple (suc k) x =
        coef-add x (classMultiple Y connected G m b b-refl k x)
      ∙ cong₂ C._+_ (sym (C.·IdL (coef x))) (coef-multiple k x)
      ∙ sym (C.·DistL+ C.1r (RingTheory.fromℕ (CommRing→Ring R) k) (coef x))
      ∙ cong (C._· coef x) (fromSuc k)
      where
      fromSuc : (k : ℕ) → C.1r C.+ RingTheory.fromℕ (CommRing→Ring R) k
                        ≡ RingTheory.fromℕ (CommRing→Ring R) (suc k)
      fromSuc zero = C.+IdR C.1r
      fromSuc (suc _) = refl

  value : (S₊ (suc m) → typ (Ω Y)) → Fin (suc n)
  value f = coef ∣ b ∘ f ∣₂

  valueDetects : (f : S₊ (suc m) → typ (Ω Y))
    → ¬ (∣ b ∘ f ∣₂ ≡ 0ₕ (suc m) {G = G}) → ¬ (value f ≡ fzero)
  valueDetects f nonzero p = nonzero (coef-injective ∣ b ∘ f ∣₂ p)

  valueZero : (f : S₊ (suc m) → typ (Ω Y))
    → ∣ b ∘ f ∣₂ ≡ 0ₕ (suc m) {G = G} → value f ≡ fzero
  valueZero f p = cong coef p ∙ coef-zero

  valuePower : (k : ℕ) (f : S₊ (suc m) → typ (Ω Y))
    → value (loopPower k ∘ f) ≡ reduce n k ·ₘ value f
  valuePower k f =
      cong coef (classPower Y connected G m b b-refl k f)
    ∙ coef-multiple k ∣ b ∘ f ∣₂
    ∙ cong (_·ₘ value f) (fromℕ-reduce n k)
```
