# Finite complex projective spaces

We construct the stages of $\mathbb{CP}^\infty$ from the universal circle bundle over $K(\mathbb Z,2)$. This gives both the attaching map $S^{2n+1}\to\mathbb{CP}^n$ for the next stage and a power map $\psi_q$ that acts compatibly on all the stages and their attaching spheres.

```agda
module Projective where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma using (Σ-cong-iso-snd; _×_)
open import Cubical.Data.Unit using (Unit; tt; isContrUnit)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; zero; suc; doubleℕ)
open import Cubical.HITs.Pushout as PO using (Pushout; pushoutIso; PushoutSuspIsoSusp)
open import Cubical.HITs.S1 using (S¹; base; loop; intLoop; isGroupoidS¹)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid; suspFun)
open import Cubical.HITs.Join as Join using (join; join→; Iso→joinIso)
open import Cubical.HITs.Truncation as Tr using (truncIdempotentIso)
open import Cubical.ZCohomology.Base using (coHomK; coHom-pt)
open import Cubical.ZCohomology.Properties using (Iso-Kn-ΩKn+1)

```

Write $o$ for the base point of $K(\mathbb Z,2)$. The universal bundle has fibre $o=b$ over $b$. We take the join of $n+1$ copies of this fibre at each $b$ and form the total space, `CP n`. At $o$ the initial fibre is $\Omega K(\mathbb Z,2)\simeq S^1$. Each join with $S^1$ raises the sphere dimension by two, so the fibre of $\mathbb{CP}^n\to K(\mathbb Z,2)$ at $o$ is $S^{2n+1}$.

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

The circle map of degree $q$ winds the generating loop $q$ times. Its suspension acts on $S^2$ and hence on the 2-truncation $K(\mathbb Z,2)$. Applying this map to paths gives a map on the initial fibre, and applying it to every join factor gives `fiberPower`. The resulting total-space map preserves the base point of $K(\mathbb Z,2)$ in the first coordinate, so its square with `attach` commutes by reflexivity.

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

attachPower : (n q : ℕ) (u : HopfFiber n)
            → power n q (attach n u) ≡ attach n (fiberPower n q u)
attachPower n q u = refl
```

To identify the action on the first fibre under `circleIso`, use the inverse isomorphism. It represents $x\in S^1$ by the loop that follows the meridian at $x$ and returns along the base meridian. The suspended power map sends these meridians to the meridians at $x^q$ and the base point. Applying `circleIso` gives the required equality on the circle.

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

## The projective line

For $n=1$, the total space of the fibrewise join is a pushout. Both ends are copies of the contractible space of based paths $(b,p)$ with $p:o=b$. A point of the middle space consists of two such paths $p,r$ with the same endpoint. Composing $r$ with $p^{-1}$ gives a loop at $o$. This identifies the middle space with $S^1$, since the remaining coordinate $(b,p)$ is contractible. Replacing the three spaces in the pushout by these equivalents gives $\mathbb{CP}^1\simeq \Sigma S^1=S^2$.

```agda
private
  Ends = singl origin
  Equator = Σ[ s ∈ Ends ] (origin ≡ fst s)

  leftEnd rightEnd : Equator → Ends
  leftEnd = fst
  rightEnd ((b , p) , r) = b , r

  lineSpanIso : Iso (CP 1) (Pushout leftEnd rightEnd)
  Iso.fun lineSpanIso (b , Join.inl p) = PO.inl (b , p)
  Iso.fun lineSpanIso (b , Join.inr r) = PO.inr (b , r)
  Iso.fun lineSpanIso (b , Join.push p r i) = PO.push ((b , p) , r) i
  Iso.inv lineSpanIso (PO.inl (b , p)) = b , Join.inl p
  Iso.inv lineSpanIso (PO.inr (b , r)) = b , Join.inr r
  Iso.inv lineSpanIso (PO.push ((b , p) , r) i) = b , Join.push p r i
  Iso.sec lineSpanIso (PO.inl _) = refl
  Iso.sec lineSpanIso (PO.inr _) = refl
  Iso.sec lineSpanIso (PO.push _ i) = refl
  Iso.ret lineSpanIso (_ , Join.inl _) = refl
  Iso.ret lineSpanIso (_ , Join.inr _) = refl
  Iso.ret lineSpanIso (_ , Join.push _ _ i) = refl

  endIso : Iso Ends Unit
  endIso = isContr→Iso (isContrSingl origin) isContrUnit

  equatorIso : Iso Equator S¹
  equatorIso = compIso
    (Σ-cong-iso-snd (λ s → equivToIso (compPathrEquiv (sym (snd s)))))
    (compIso forgetEnd circleIso)
    where
    forgetEnd : Iso (Ends × HopfFiber 0) (HopfFiber 0)
    Iso.fun forgetEnd = snd
    Iso.inv forgetEnd r = (origin , refl) , r
    Iso.sec forgetEnd r = refl
    Iso.ret forgetEnd (s , r) i = snd (isContrSingl origin) s i , r

  collapseLine = pushoutIso leftEnd rightEnd (λ (_ : S¹) → tt) (λ _ → tt)
    (isoToEquiv equatorIso) (isoToEquiv endIso) (isoToEquiv endIso) refl refl

  rawLineIso : Iso (CP 1) (S₊ 2)
  rawLineIso = compIso lineSpanIso (compIso collapseLine PushoutSuspIsoSusp)
```

For the comparison with the power map, we want to know the image of each join segment. `lineMap` sends the two ends to the poles and the segment for $(p,r)$ to the meridian indexed by $r\cdot p^{-1}$ in circle coordinates. The pushout equivalence has this value up to the unit paths introduced by pushout functoriality. The homotopy `compareLine` removes these unit paths, so `lineIso` can use `lineMap` as its forward function.

```agda
  lineMap : CP 1 → S₊ 2
  lineMap (b , Join.inl p) = north
  lineMap (b , Join.inr r) = south
  lineMap (b , Join.push p r i) = merid (Iso.fun circleIso (r ∙ sym p)) i

  compareLine : (v : CP 1) → Iso.fun rawLineIso v ≡ lineMap v
  compareLine (_ , Join.inl _) = refl
  compareLine (_ , Join.inr _) = refl
  compareLine (b , Join.push p r i) j = Iso.fun PushoutSuspIsoSusp
    (doubleCompPath-filler refl (PO.push (Iso.fun circleIso (r ∙ sym p))) refl (~ j) i)

lineIso : Iso (CP 1) (S₊ 2)
Iso.fun lineIso = lineMap
Iso.inv lineIso = Iso.inv rawLineIso
Iso.sec lineIso x = sym (compareLine (Iso.inv rawLineIso x)) ∙ Iso.sec rawLineIso x
Iso.ret lineIso x = cong (Iso.inv rawLineIso) (sym (compareLine x)) ∙ Iso.ret rawLineIso x
```

Under this identification $\psi_q$ acts on the projective line by the suspension of the circle power map. Both maps fix the poles. On a segment, `power∞` carries $r\cdot p^{-1}$ to the composite of the image of $r$ with the reverse of the image of $p$. The calculation `circlePower-natural` identifies this loop with the *q*th power of the original circle coordinate.

```agda
linePower : (q : ℕ) (u : CP 1) → Iso.fun lineIso (power 1 q u)
          ≡ suspFun (circlePower q) (Iso.fun lineIso u)
linePower q (b , Join.inl p) = refl
linePower q (b , Join.inr r) = refl
linePower q (b , Join.push p r i) j = merid (path j) i
  where
  path = cong (Iso.fun circleIso) (sym (cong-∙ (power∞ q) r (sym p)))
       ∙ circlePower-natural q (r ∙ sym p)
```
