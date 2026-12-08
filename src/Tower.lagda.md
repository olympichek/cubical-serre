# Maps from projective spaces detected on a higher cell

Let $Y$ be a pointed type whose loops are all merely constant, and write $L=\Omega Y$. Fix $j\ge0$ and put $D=2j+2$. A map $f:S^D\to L$ gives a map on $\mathbb{CP}^{j+1}$ by collapsing $\mathbb{CP}^j$. We extend it over the higher cells, keeping track of the map $f$ through which its restriction to $\mathbb{CP}^{j+1}$ factors. For $j=0$ the top cell is the bottom sphere $\mathbb{CP}^1\simeq S^2$.

```agda
module Tower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed using (Pointed; typ)
open import Cubical.Algebra.CommRing using (CommRingStr; CommRing→Ring; module Units)
open import Cubical.Algebra.Field using (FieldStr)
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
open import Cubical.Data.Fin using (Fin; fzero)
open import Cubical.Data.Fin.Arithmetic using (_+ₘ_; _·ₘ_)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Nat
  using (ℕ; zero; suc; _+_; _·_; _^_; doubleℕ; ·-assoc; ·-distribʳ; +-zero)
open import Cubical.Data.Nat.Order
  using (_<_; _≤_; L≤^suc; splitℕ-<; suc-≤-suc; zero-<suc; ≤-refl; ≤-suc; ≤-trans)
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; ∣_∣₁)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Sn.Degree using (degree; degreeSusp)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid; suspFun)
open import Cubical.HITs.Susp.Properties using (congSuspIso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Relation.Nullary using (¬_)
open import Extension
  using (loopPower; loopPowerAdd; sphereDegree; loopDegreeAction; cellExtension)
open import JoinDegree using (fiberPowerDegree)
open import PolynomialRoots using (powerWitness)
open import Primes using (IsPrime)
open import Projective
open import ProjectiveCell using (topCell; topCell-power)
open import Residues using (residueRing; residueField; reduce; reduce-add; reduce-mul)

private
  ^-+ : (q a b : ℕ) → q ^ (a + b) ≡ q ^ a · q ^ b
  ^-+ q zero b = sym (+-zero (q ^ b))
  ^-+ q (suc a) b = cong (q ·_) (^-+ q a b) ∙ ·-assoc q (q ^ a) (q ^ b)
```

## The top cell of $\mathbb{CP}^{j+1}$

The stages above $\mathbb{CP}^{j+1}$ are indexed by $m\ge0$, with `height m` equal to $j+1+m$. The iterated inclusion `includes` commutes with every power map. The [collapse map](ProjectiveCell.lagda.md) identifies the quotient of $\mathbb{CP}^{j+1}$ by $\mathbb{CP}^j$ with $S^D$, the suspension of the attaching sphere $S^{2j+1}$. Under it $\psi_q$ becomes the suspension of its action on that sphere, a map of degree $q^{j+1}$. [The degree on an attaching sphere](JoinDegree.lagda.md)

```agda
module _ (j : ℕ) where
  height : ℕ → ℕ
  height m = suc (m + j)

  includes : (m : ℕ) → CP (suc j) → CP (height m)
  includes zero x = x
  includes (suc m) x = include (height m) (includes m x)

  includes-power : (m q : ℕ) (x : CP (suc j))
    → power (height m) q (includes m x) ≡ includes m (power (suc j) q x)
  includes-power zero q x = refl
  includes-power (suc m) q x = cong (include (height m)) (includes-power m q x)

  cellIso : Iso (Susp (HopfFiber j)) (S₊ (doubleℕ (suc j)))
  cellIso = congSuspIso (sphereFiberIso j)

  collapse : CP (suc j) → S₊ (doubleℕ (suc j))
  collapse = Iso.fun cellIso ∘ topCell j

  cellPower : ℕ → S₊ (doubleℕ (suc j)) → S₊ (doubleℕ (suc j))
  cellPower q =
    suspFun (Iso.fun (sphereFiberIso j) ∘ fiberPower j q ∘ Iso.inv (sphereFiberIso j))

  collapse-power : (q : ℕ) (x : CP (suc j))
    → collapse (power (suc j) q x) ≡ cellPower q (collapse x)
  collapse-power q x = cong (Iso.fun cellIso) (topCell-power j q x) ∙ natural (topCell j x)
    where
    e = sphereFiberIso j
    natural : (z : Susp (HopfFiber j))
      → suspFun (Iso.fun e) (suspFun (fiberPower j q) z)
      ≡ cellPower q (suspFun (Iso.fun e) z)
    natural north = refl
    natural south = refl
    natural (merid u i) k = merid (Iso.fun e (fiberPower j q (Iso.ret e u (~ k)))) i

  cellPowerDegree : (q : ℕ) → degree (doubleℕ (suc j)) (cellPower q) ≡ pos (q ^ suc j)
  cellPowerDegree q = sym (degreeSusp (suc (doubleℕ j)) _) ∙ fiberPowerDegree j q
```

## The stages

Fix a prime $p=n+1$ and a value function on maps $S^D\to L$ that multiplies by $k$ under the pointwise $k$-fold power. A stage over $\mathbb{CP}^{j+1+m}$ consists of a map $g$ into $L$ and a map $f:S^D\to L$ of nonzero value such that $g$ restricted to $\mathbb{CP}^{j+1}$ is $f$ after the collapse. The degree of $\psi_q$ on each attaching sphere enters as the hypothesis `topDegree`, so that Agda does not unfold the definition of degree.

```agda
module Stages {ℓ} (Y : Pointed ℓ) (connected : (p : typ (Ω Y)) → ∥ p ≡ refl ∥₁)
  (j n : ℕ) (prime : IsPrime (suc n))
  (topDegree : (s q : ℕ) → sphereDegree (sphereFiberIso s) (fiberPower s q) ≡ pos (q ^ suc s))
  (value : (S₊ (doubleℕ (suc j)) → typ (Ω Y)) → Fin (suc n))
  (valuePower : (k : ℕ) (f : S₊ (doubleℕ (suc j)) → typ (Ω Y))
              → value (loopPower k ∘ f) ≡ reduce n k ·ₘ value f)
  where
  private
    L = typ (Ω Y)
    D = doubleℕ (suc j)
    module R = CommRingStr (snd (residueRing n))
    module F = FieldStr (snd (residueField n prime))

  Stage : ℕ → Type ℓ
  Stage m = Σ[ g ∈ (CP (height j m) → L) ] Σ[ f ∈ (S₊ D → L) ]
    ((g ∘ includes j m ≡ f ∘ collapse j) × (¬ (value f ≡ fzero)))
```

### Cells below the prime

Suppose $m+2<p$ and write $i=j+1+m$ for the present stage. The power map $\psi_q$ has degree $q^{i+1}$ on the next attaching sphere and degree $q^{j+1}$ on the top cell of $\mathbb{CP}^{j+1}$. The [cell extension](Extension.lagda.md) therefore gives a map on $\mathbb{CP}^{i+1}$ whose restriction to $\mathbb{CP}^{j+1}$ factors through $f^{k}$, where $k+q^{j+1}=q^{i+1}$.

We choose $q$ with $q^{m+2}\not\equiv q$ modulo $p$, which is possible since $1<m+2<p$. Writing $k_0+q=q^{m+2}$, the residue of $k_0$ is nonzero, and so is the residue of $q$, since otherwise both sides of the incongruence would vanish. Then $k=k_0q^j$ satisfies $k+q^{j+1}=q^{m+2}q^j=q^{i+1}$, and its residue is a product of nonzero elements of the field $\mathbb F_p$. [The root count](PolynomialRoots.lagda.md)

```agda
  private
    module Below (m : ℕ) (below : suc (suc m) < suc n) where
      q-choice = powerWitness n prime (suc (suc m)) (suc-≤-suc zero-<suc) below
      q = fst q-choice
      Q = q ^ suc j
      gap = L≤^suc q (suc m)
      k₀ = fst gap
      k = k₀ · q ^ j

      total : k + Q ≡ q ^ suc (height j m)
      total = ·-distribʳ k₀ q (q ^ j) ∙ cong (_· q ^ j) (snd gap) ∙ sym (^-+ q (suc (suc m)) j)

      degree-top : sphereDegree (sphereFiberIso (height j m)) (fiberPower (height j m) q)
                 ≡ pos (k + Q)
      degree-top = topDegree (height j m) q ∙ cong pos (sym total)

      q≠0 : ¬ (reduce n q ≡ fzero)
      q≠0 zero-q = snd q-choice
        (zero-q ∙ sym (reduce-mul n q (q ^ suc m)
                      ∙ cong (_·ₘ reduce n (q ^ suc m)) zero-q
                      ∙ RingTheory.0LeftAnnihilates (CommRing→Ring (residueRing n))
                          (reduce n (q ^ suc m))))

      power≠0 : (i : ℕ) → ¬ (reduce n (q ^ i) ≡ fzero)
      power≠0 zero eq = F.0≢1 (sym eq)
      power≠0 (suc i) eq = q≠0
        (Units.UnitsAreNotZeroDivisors (residueRing n) (reduce n (q ^ i))
          ⦃ F.hasInverse _ (power≠0 i) ⦄ (reduce n q) (sym (reduce-mul n q (q ^ i)) ∙ eq))

      k₀≠0 : ¬ (reduce n k₀ ≡ fzero)
      k₀≠0 zero-k = snd q-choice
        (sym (R.+IdL (reduce n q)) ∙ cong (_+ₘ reduce n q) (sym zero-k)
         ∙ sym (reduce-add n k₀ q) ∙ cong (reduce n) (snd gap))

      k≠0 : ¬ (reduce n k ≡ fzero)
      k≠0 zero-k = k₀≠0
        (Units.UnitsAreNotZeroDivisors (residueRing n) (reduce n (q ^ j))
          ⦃ F.hasInverse _ (power≠0 j) ⦄ (reduce n k₀) (sym (reduce-mul n k₀ (q ^ j)) ∙ zero-k))
```

Let $x$ be a point of $\mathbb{CP}^{j+1}$ and $c$ its image under the collapse. The extension takes the value $g(x)^{k+Q}\cdot g(\psi_q x)^{-1}$ with $Q=q^{j+1}$. The first factor is $f(c)^{k+Q}$. The inclusions and the collapse commute with the power maps, so the second is the inverse of $f$ at the image of $c$ under a map of degree $Q$, hence of $f(c)^Q$. The product reduces to $f(c)^k$. The new value is $\bar k$ times the old one, and both factors are nonzero.

```agda
      step : Stage m → ∥ Stage (suc m) ∥₁
      step (g , f , restrict , detected) = PT.rec2 PT.squash₁ (λ ext act → ∣ build ext act ∣₁)
        (cellExtension {Y = Y} connected (height j m) q (k + Q) g degree-top)
        (loopDegreeAction {Y = Y} connected (suc (doubleℕ j)) Q idIso (cellPower j q) f
          (cellPowerDegree j q))
        where
        build : Σ[ h ∈ (CP (suc (height j m)) → L) ]
                  (h ∘ include (height j m)
                   ≡ λ x → loopPower (k + Q) (g x) ∙ sym (g (power (height j m) q x)))
              → (f ∘ cellPower j q ≡ loopPower Q ∘ f) → Stage (suc m)
        build (h , ext) act = h , loopPower k ∘ f , funExt restrict′ , detected′
          where
          restrict′ : (x : CP (suc j))
            → h (includes j (suc m) x) ≡ loopPower k (f (collapse j x))
          restrict′ x =
            let c = f (collapse j x)
                cᵏ = loopPower k c
                cᵠ = loopPower Q c
            in funExt⁻ ext (includes j m x)
              ∙ cong₂ _∙_ (cong (loopPower (k + Q)) (funExt⁻ restrict x) ∙ loopPowerAdd k Q c)
                  (cong sym (cong g (includes-power j m q x)
                            ∙ funExt⁻ restrict (power (suc j) q x)
                            ∙ cong f (collapse-power j q x)
                            ∙ funExt⁻ act (collapse j x)))
              ∙ sym (assoc cᵏ cᵠ (sym cᵠ))
              ∙ cong (cᵏ ∙_) (rCancel cᵠ)
              ∙ sym (rUnit cᵏ)

          detected′ : ¬ (value (loopPower k ∘ f) ≡ fzero)
          detected′ zero-value = k≠0
            (Units.UnitsAreNotZeroDivisors (residueRing n) (value f)
              ⦃ F.hasInverse (value f) detected ⦄ (reduce n k)
              (sym (valuePower k f) ∙ zero-value))
```

### Cells above the prime

When $p\le m+2$ we instead assume that the attaching map composed with $g$ is constant. The [cell extension principle](Projective.lagda.md) then extends $g$ itself. The new map restricts to $g$ on the old stage by computation, so the same $f$ serves.

```agda
  extendStage : (m : ℕ) (s : Stage m) (c : L)
    → ((u : HopfFiber (height j m)) → c ≡ fst s (attach (height j m) u)) → Stage (suc m)
  extendStage m (g , f , restrict , detected) c filler =
    extend (height j m) g c filler , f , restrict , detected
```

Starting from a map $f_0$ of nonzero value, the first stage is $f_0$ after the collapse. The stages below the prime need nothing more. To reach the stage of index $M$ past the prime, we assume that every map to $L$ from an attaching sphere of a lower stage $m<M$ with $p\le m+2$ is merely constant. Each further stage then uses one of the two steps, according to whether $m+2<p$. Only attaching spheres below the target stage enter, which bounds the homotopy groups that the hypothesis concerns. The results are propositional truncations since each step uses a merely existing homotopy.

```agda
  module _ (f₀ : S₊ D → L) (detected : ¬ (value f₀ ≡ fzero)) where
    private
      initial : Stage zero
      initial = f₀ ∘ collapse j , f₀ , refl , detected

    stageBelow : (m : ℕ) → suc m < suc n → ∥ Stage m ∥₁
    stageBelow zero _ = ∣ initial ∣₁
    stageBelow (suc m) below =
      PT.rec PT.squash₁ (Below.step m below) (stageBelow m (≤-trans (≤-suc ≤-refl) below))

    stage : (M : ℕ)
      → ((m : ℕ) → m < M → suc n ≤ suc (suc m) → (φ : HopfFiber (height j m) → L)
         → ∥ Σ[ c ∈ L ] ((u : HopfFiber (height j m)) → c ≡ φ u) ∥₁)
      → ∥ Stage M ∥₁
    stage zero constant = ∣ initial ∣₁
    stage (suc m) constant with splitℕ-< (suc (suc m)) (suc n)
    ... | inl below = PT.rec PT.squash₁ (Below.step m below)
            (stage m (λ m' m'<m → constant m' (≤-trans m'<m (≤-suc ≤-refl))))
    ... | inr above = PT.rec PT.squash₁
            (λ s → PT.map (λ (c , filler) → extendStage m s c filler)
              (constant m ≤-refl above (fst s ∘ attach (height j m))))
            (stage m (λ m' m'<m → constant m' (≤-trans m'<m (≤-suc ≤-refl))))
```
