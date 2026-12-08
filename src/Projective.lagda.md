# Finite complex projective spaces

We construct the stages of $\mathbb{CP}^\infty$ from the universal circle bundle over ${K(\mathbb Z,2)}$. This gives both the attaching map ${S^{2n+1}\to\mathbb{CP}^n}$ for the next stage and a power map $\psi_q$ that acts compatibly on all the stages and their attaching spheres.
```agda
module Projective where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; zero; suc; doubleℕ)
open import Cubical.HITs.S1 using (S¹; base; loop; intLoop; isGroupoidS¹)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp.Base using (merid; suspFun)
open import Cubical.HITs.Join as Join using (join; join→; Iso→joinIso)
open import Cubical.HITs.Truncation as Tr using (truncIdempotentIso)
open import Cubical.ZCohomology.Base using (coHomK; coHom-pt)
open import Cubical.ZCohomology.Properties using (Iso-Kn-ΩKn+1)
```

Write $o$ for the base point of ${K(\mathbb Z,2)}$. The universal bundle has fibre ${o=b}$ over $b$. We take the join of ${n+1}$ copies of this fibre at each $b$ and form the total space, `CP n`. At $o$ the initial fibre is ${\Omega K(\mathbb Z,2)\simeq S^1}$. Each join with $S^1$ raises the sphere dimension by two, so the fibre of ${\mathbb{CP}^n\to K(\mathbb Z,2)}$ at $o$ is $S^{2n+1}$.
```agda
CP∞ : Type
CP∞ = coHomK 2

origin : CP∞
origin = coHom-pt 2

ProjectiveFiber : ℕ → CP∞ → Type
ProjectiveFiber zero b = origin ≡ b
ProjectiveFiber (suc n) b = join (origin ≡ b) (ProjectiveFiber n b)

CP : ℕ → Type
CP n = Σ CP∞ (ProjectiveFiber n)

HopfFiber : ℕ → Type
HopfFiber n = ProjectiveFiber n origin

circleIso : Iso (HopfFiber 0) S¹
circleIso = compIso (invIso (Iso-Kn-ΩKn+1 1)) (truncIdempotentIso 3 isGroupoidS¹)

sphereFiberIso : (n : ℕ) → Iso (HopfFiber n) (S₊ (suc (doubleℕ n)))
sphereFiberIso zero = circleIso
sphereFiberIso (suc n) =
  compIso (Iso→joinIso circleIso (sphereFiberIso n)) (IsoSphereJoin 1 (suc (doubleℕ n)))
```

The attaching map includes this fibre into the total space. In the next join the right summand contains the old stage, and the total space of the left summand, the based path space, is contractible. To extend a map $f$ on the old stage, choose a constant value $c$ on the left. The join segments then require paths from $c$ to the values of $f$. Path induction on the left coordinate reduces this requirement to a nullhomotopy of $f$ on the attaching sphere. On the right summand the extension computes to $f$.
```agda
attach : (n : ℕ) → HopfFiber n → CP n
attach n u = origin , u

include : (n : ℕ) → CP n → CP (suc n)
include n (b , u) = b , Join.inr u

extend : ∀ {ℓ} {X : Type ℓ} (n : ℕ) (f : CP n → X) (c : X)
       → ((u : HopfFiber n) → c ≡ f (attach n u)) → CP (suc n) → X
extend n f c h (b , Join.inl p) = c
extend n f c h (b , Join.inr u) = f (b , u)
extend n f c h (b , Join.push p u i) =
  J (λ b p → (u : ProjectiveFiber n b) → c ≡ f (b , u)) h p u i
```

## Power maps

The circle map of degree $q$ winds the generating loop $q$ times. Its suspension acts on $S^2$ and hence on the 2-truncation ${K(\mathbb Z,2)}$. Applying this map to paths gives a map on the initial fibre, and applying it to every join factor gives `fiberPower`.
```agda
circlePower : ℕ → S¹ → S¹
circlePower q base = base
circlePower q (loop i) = intLoop (pos q) i

power∞ : ℕ → CP∞ → CP∞
power∞ q = Tr.map (suspFun (circlePower q))

fiberPower : (n q : ℕ) {b : CP∞} → ProjectiveFiber n b → ProjectiveFiber n (power∞ q b)
fiberPower zero q = cong (power∞ q)
fiberPower (suc n) q = join→ (cong (power∞ q)) (fiberPower n q)

power : (n q : ℕ) → CP n → CP n
power n q (b , u) = power∞ q b , fiberPower n q u
```

To identify the action on the first fibre under `circleIso`, use the inverse isomorphism. It represents ${x\in S^1}$ by the loop that follows the meridian at $x$ and returns along the base meridian. The suspended power map sends these meridians to the meridians at $x^q$ and the base point. Applying `circleIso` gives the required equality on the circle.
```agda
circlePower-natural : (q : ℕ) (p : HopfFiber 0)
                    → Iso.fun circleIso (cong (power∞ q) p)
                    ≡ circlePower q (Iso.fun circleIso p)
circlePower-natural q p =
  cong (λ r → Iso.fun circleIso (cong (power∞ q) r)) (sym (Iso.ret circleIso p))
  ∙∙ cong (Iso.fun circleIso) (inverse-natural (Iso.fun circleIso p))
  ∙∙ Iso.sec circleIso (circlePower q (Iso.fun circleIso p))
  where
  inverse-natural : (x : S¹) → cong (power∞ q) (Iso.inv circleIso x)
                              ≡ Iso.inv circleIso (circlePower q x)
  inverse-natural x = cong (cong Tr.∣_∣)
    (cong-∙ (suspFun (circlePower q)) (merid x) (sym (merid base)))
```
