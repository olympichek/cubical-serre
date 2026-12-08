# Cohomology of the top cell

The collapse map ${c:\mathbb{CP}^{k+1}\to\Sigma S^{2k+1}}$ sends the old stage $\mathbb{CP}^k$ to a point. We show that $c^{\ast}$ is injective on $H^{2k+2}$ for every coefficient group $G$. Thus a class that is nonzero on the sphere $S^{2k+2}$ stays nonzero on $\mathbb{CP}^{k+1}$. The proof rests on the vanishing of $H^d(\mathbb{CP}^k;G)$ for ${d>2k}$. [The collapse map](ProjectiveCell.lagda.md)

```agda
{-# OPTIONS --lossy-unification #-}
module TopCell where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Data.Nat using (ℕ; zero; suc; doubleℕ; _+_; +-comm)
open import Cubical.Data.Nat.Order
  using (_<_; ≤-refl; <-weaken; pred-≤-pred; ¬-<-zero; <→≢)
open import Cubical.Data.Unit using (isContrUnit*)
import Cubical.HITs.Join as Join
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; squash₁)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂; PathIdTrunc₀Iso)
open import Cubical.HITs.Sn.Base using (S₊; ptSn)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
open import Cubical.HITs.Truncation using (propTruncTrunc1Iso)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (isConnectedEM; Iso-EM-ΩEM+1; EM→ΩEM+1; ΩEM+1→EM; EM→ΩEM+1-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sᵐ,G]Full)
open import Projective
open import ProjectiveCell using (CP-elim; topCell)
```

## Paths in an Eilenberg–MacLane space

Three elementary facts about paths are used below. A dependent path over $p$ in the family of paths ending at $z$ amounts to a factorization ${\alpha=p\cdot\beta}$. If ${p^{-1}\cdot q}$ is constant, then ${q=p}$. Finally, ${K(G,d+1)}$ is connected, so any two of its points are merely equal.

```agda
private
  toCell : ∀ {ℓ} {A : Type ℓ} {x y z : A} (p : x ≡ y) (α : x ≡ z) (β : y ≡ z)
    → p ∙ β ≡ α → PathP (λ i → p i ≡ z) α β
  toCell {x = x} {z = z} p α = J
    (λ y p → (β : y ≡ z) → p ∙ β ≡ α → PathP (λ i → p i ≡ z) α β)
    (λ β h → sym h ∙ sym (lUnit β)) p

  cancel-left : ∀ {ℓ} {A : Type ℓ} {a b : A} (p q : a ≡ b) → sym p ∙ q ≡ refl → q ≡ p
  cancel-left p q h =
      lUnit q
    ∙ cong (_∙ q) (sym (rCancel p))
    ∙ sym (assoc p (sym p) q)
    ∙ cong (p ∙_) h
    ∙ sym (rUnit p)

  module Lemmas (G : AbGroup ℓ-zero) where
    merelyPath : (d : ℕ) (a b : EM G (suc d)) → ∥ a ≡ b ∥₁
    merelyPath d a b = Iso.inv propTruncTrunc1Iso
      (isConnectedPath 1
        (isConnectedSubtr 2 d
          (subst (λ m → isConnected m (EM G (suc d))) (+-comm 2 d)
            (isConnectedEM {G' = G} (suc d))))
        a b .fst)
```

A loop $r$ at the base point of ${K(G,d+1)}$ corresponds to a point of ${K(G,d)}$. If that point is the base point, then $r$ is the constant loop.

```agda
    trivial-loop : (d : ℕ) (r : 0ₖ {G = G} (suc d) ≡ 0ₖ (suc d))
      → ΩEM+1→EM {G = G} d r ≡ 0ₖ d → r ≡ refl
    trivial-loop d r h =
        sym (Iso.sec (Iso-EM-ΩEM+1 {G = G} d) r)
      ∙ cong (EM→ΩEM+1 {G = G} d) h
      ∙ EM→ΩEM+1-0ₖ {G = G} d
```

## Maps from a sphere into a path space

Let ${d>m+1}$. A map from $S^{m+1}$ to loops at the base point of ${K(G,d+1)}$ gives a class in $H^d(S^{m+1};G)$, and this group is trivial. The map is therefore merely homotopic to the constant map at the constant loop. Since ${K(G,d+1)}$ is connected and the conclusion is a proposition, the same holds for loops at any point $a$.

```agda
    sphere-vanish : (m d : ℕ) → suc m < d → isContr (coHom d G (S₊ (suc m)))
    sphere-vanish m d bound =
      isOfHLevelRetractFromIso 0 (equivToIso (zeroGroup .fst)) isContrUnit*
      where
      zeroGroup = Hⁿ[Sᵐ,G]Full G d m .snd
        ((λ p → ¬-<-zero (subst (suc m <_) p bound)) , (λ p → <→≢ bound (sym p)))

    loops-trivial : (m d : ℕ) → suc m < d → (a : EM G (suc d)) (ψ : S₊ (suc m) → a ≡ a)
      → ∥ ((x : S₊ (suc m)) → ψ x ≡ refl) ∥₁
    loops-trivial m d bound a = PT.rec (isPropΠ λ _ → squash₁)
      (J (λ a _ → (ψ : S₊ (suc m) → a ≡ a) → ∥ ((x : S₊ (suc m)) → ψ x ≡ refl) ∥₁) based)
      (merelyPath d (0ₖ (suc d)) a)
      where
      based : (ψ : S₊ (suc m) → 0ₖ {G = G} (suc d) ≡ 0ₖ (suc d))
        → ∥ ((x : S₊ (suc m)) → ψ x ≡ refl) ∥₁
      based ψ = PT.map (λ h x → trivial-loop d (ψ x) (funExt⁻ h x))
        (Iso.fun PathIdTrunc₀Iso
          (isContr→isProp (sphere-vanish m d bound)
            ∣ ΩEM+1→EM {G = G} d ∘ ψ ∣₂ (0ₕ d {G = G})))
```

Now let ${X\simeq S^{m+1}}$ and let $\varphi$ be a family of paths from $a$ to $b$ indexed by $X$. Fix $u_0:X$. The loops ${\varphi(u_0)^{-1}\cdot\varphi(u)}$ at $b$ are merely constant by the preceding lemma, so $\varphi$ merely takes the single value $\varphi(u_0)$.

```agda
    sphere-paths-const : {X : Type} (m d : ℕ) → suc m < d → (e : Iso X (S₊ (suc m)))
      {a b : EM G (suc d)} (φ : X → a ≡ b) (u₀ : X)
      → ∥ ((u : X) → φ u ≡ φ u₀) ∥₁
    sphere-paths-const m d bound e {b = b} φ u₀ = PT.map
      (λ h u → cong φ (sym (Iso.ret e u))
             ∙ cancel-left (φ u₀) (φ (Iso.inv e (Iso.fun e u))) (h (Iso.fun e u)))
      (loops-trivial m d bound _ ψ')
      where
      ψ' : S₊ (suc m) → b ≡ b
      ψ' x = sym (φ u₀) ∙ φ (Iso.inv e x)
```

## Vanishing above the dimension

We prove that every map ${f:\mathbb{CP}^k\to K(G,d)}$ with ${d>2k}$ is merely null. The stage $\mathbb{CP}^0$ is the contractible space of based paths, and its image lies in a connected space. For the inductive step, the restriction of $f$ to $\mathbb{CP}^k$ is merely null. Composing a nullhomotopy with the images of the join segments gives a family $\theta$ of paths from the value $c$ at the centre of the new cell to the base point, indexed by the attaching sphere $S^{2k+1}$. Since ${d>2k+2}$, this family is merely constant. A constant family is exactly what the [induction principle for the new cell](ProjectiveCell.lagda.md) needs to extend the nullhomotopy.

```agda
module _ (G : AbGroup ℓ-zero) where
  open Lemmas G

  vanish : (k d : ℕ) → doubleℕ k < suc d → (f : CP k → EM G (suc d))
    → ∥ ((x : CP k) → f x ≡ 0ₖ (suc d)) ∥₁
  vanish zero d _ f = PT.map
    (λ q x → cong f (isContr→isProp (isContrSingl origin) x (origin , refl)) ∙ q)
    (merelyPath d (f (origin , refl)) (0ₖ (suc d)))
  vanish (suc k) d bound f = PT.rec squash₁ step
    (vanish k d (<-weaken (<-weaken bound)) (f ∘ include k))
    where
    u₀ : HopfFiber k
    u₀ = Iso.inv (sphereFiberIso k) (ptSn (suc (doubleℕ k)))

    step : ((x : CP k) → f (include k x) ≡ 0ₖ (suc d))
      → ∥ ((x : CP (suc k)) → f x ≡ 0ₖ (suc d)) ∥₁
    step H = PT.map
      (λ const → CP-elim k (λ x → f x ≡ 0ₖ (suc d)) (θ u₀) H
        (λ u → toCell (segment u) (θ u₀) (H (attach k u)) (const u)))
      (sphere-paths-const (doubleℕ k) d (pred-≤-pred bound) (sphereFiberIso k) θ u₀)
      where
      segment : (u : HopfFiber k) → f (origin , Join.inl refl) ≡ f (origin , Join.inr u)
      segment u i = f (origin , Join.push refl u i)

      θ : HopfFiber k → f (origin , Join.inl refl) ≡ 0ₖ (suc d)
      θ u = segment u ∙ H (attach k u)
```

## Injectivity of the collapse

Let ${w:\Sigma S^{2k+1}\to K(G,2k+2)}$ and suppose ${w\circ c}$ is null by a homotopy $H$. At the centre of the cell $H$ gives a path $\ell_0$ from $w(\mathrm{north})$ to the base point. On the old stage it gives a family $\lambda$ of paths from $w(\mathrm{south})$ to the base point, indexed by $\mathbb{CP}^k$. This family corresponds to a class in $H^{2k+1}(\mathbb{CP}^k;G)$, which vanishes. Thus $\lambda$ merely takes a single value $p_0$.

Along the join segment of $u$, the homotopy $H$ is a dependent path from $\ell_0$ to $\lambda$ over the image of the meridian at $u$. Replacing $\lambda$ by $p_0$, these dependent paths assemble with $\ell_0$ and $p_0$ into a nullhomotopy of $w$ on the whole suspension.

```agda
topCell-injective : (k : ℕ) (G : AbGroup ℓ-zero)
  (w : Susp (HopfFiber k) → EM G (2 + doubleℕ k))
  → ∣ w ∘ topCell k ∣₂ ≡ 0ₕ (2 + doubleℕ k) {G = G}
  → ∣ w ∣₂ ≡ 0ₕ (2 + doubleℕ k) {G = G}
topCell-injective k G w trivial =
  PT.rec (squash₂ _ _) main (Iso.fun PathIdTrunc₀Iso trivial)
  where
  d = suc (doubleℕ k)

  main : (w ∘ topCell k ≡ (λ _ → 0ₖ {G = G} (suc d))) → ∣ w ∣₂ ≡ 0ₕ (suc d) {G = G}
  main eq = PT.rec (squash₂ _ _)
    (λ h → cong ∣_∣₂ (funExt (null (λ x → cancel-left p₀ (lam x)
                                            (Lemmas.trivial-loop G d (sym p₀ ∙ lam x) (h x))))))
    (vanish G k (doubleℕ k) ≤-refl (λ x → ΩEM+1→EM {G = G} d (sym p₀ ∙ lam x)))
    where
    H : (x : CP (suc k)) → w (topCell k x) ≡ 0ₖ {G = G} (suc d)
    H = funExt⁻ eq

    ℓ₀ : w north ≡ 0ₖ {G = G} (suc d)
    ℓ₀ = H (origin , Join.inl refl)

    lam : CP k → w south ≡ 0ₖ {G = G} (suc d)
    lam x = H (include k x)

    p₀ : w south ≡ 0ₖ {G = G} (suc d)
    p₀ = lam (attach k (Iso.inv (sphereFiberIso k) (ptSn (suc (doubleℕ k)))))

    module _ (const : (x : CP k) → lam x ≡ p₀) where
      square : (v : HopfFiber k)
        → PathP (λ i → w (merid v i) ≡ 0ₖ {G = G} (suc d)) ℓ₀ p₀
      square v = subst (λ v' → PathP (λ i → w (merid v' i) ≡ 0ₖ {G = G} (suc d)) ℓ₀ p₀)
        (transportRefl v)
        (subst (PathP (λ i → w (merid (subst (ProjectiveFiber k) refl v) i)
                             ≡ 0ₖ {G = G} (suc d)) ℓ₀)
          (const (attach k v))
          (λ i → H (origin , Join.push refl v i)))

      null : (s : Susp (HopfFiber k)) → w s ≡ 0ₖ {G = G} (suc d)
      null north = ℓ₀
      null south = p₀
      null (merid v i) = square v i
```
