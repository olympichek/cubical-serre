# The Gysin sequence of the tautological circle bundle

Let $e\in H^2(\mathbb{CP}^{m+1};R)$ be the Euler class of the tautological circle bundle, with coefficients in a commutative ring $R$. We prove that $x\mapsto x\smile e$ is an equivalence from $H^d$ to $H^{d+2}$ whenever $d+2\leq 2m+2$. The upper bound comes from the dimension of the total space, $S^{2m+3}$.

```agda
{-# OPTIONS --lossy-unification #-}
module ProjectiveGysin where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed using (Pointed; pt)
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Sigma using (Σ-contractSnd; fiberProjIso)
open import Cubical.Data.Unit using (isContrUnit*)
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.Gysin
  using (module Gysin; module Thom; module genThom)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sᵐ,G]Full)
open import Cubical.HITs.S1 using (base)
open import Cubical.HITs.Sn using (S₊; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.Join as Join
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Projective

```

The [projective-space construction](Projective.lagda.md) presents $\mathbb{CP}^{m+1}$ as a family over $K(\mathbb Z,2)$ whose fibre at the base point is $S^{2m+3}$. This sphere is simply connected. Connectedness of the base propagates this property to every fibre. The $1$-truncation of each fibre is therefore contractible. The $1$-truncation of the total space is equivalent to that of the base $K(\mathbb Z,2)$, and the latter truncation is contractible. This gives the simple connectivity required for the orientation below.

```agda
CP-connected : (m : ℕ) → isConnected 3 (CP (suc m))
CP-connected m = isOfHLevelRetractFromIso 0 (Tr.truncOfΣIso 3)
  (isConnectedRetractFromIso 3 (equivToIso (Σ-contractSnd conn)) (isConnectedKn 1))
  where
  fibre = ProjectiveFiber (suc m)

  conn : (b : CP∞) → isConnected 3 (fibre b)
  conn = isConnectedPoint.elim 2 (isConnectedKn 1) (λ _ → isProp→isSet isPropIsContr)
    (origin , isConnectedRetractFromIso 3 (sphereFiberIso (suc m))
      (isConnectedSubtr' (suc (doubleℕ m)) 3 (sphereConnected (3 + doubleℕ m))))

```

Consider a circle bundle $P$ over a simply connected pointed type $B$, and write $E=\sum_{b:B}P(b)$ for its total space. Identifying the fibre at the base point with $S^1$ identifies its suspension with $S^2$. The generator of $H^2(S^2;R)$ specifies the orientation there. Simple connectivity lets `genThom` extend this choice over $B$. The Gysin construction takes the resulting family of fibre classes to the Euler class $e\in H^2(B;R)$.

```agda
private
  module Bundle (B : Pointed ℓ-zero) (P : fst B → Type)
    (conB : isConnected 3 (fst B)) (R : CommRing ℓ-zero)
    (circle : P (pt B) ≃ S₊ 1) (m : ℕ)
    (totalIso : Iso (Σ (fst B) P) (S₊ (3 + doubleℕ m))) where
    private
      conn = isConnectedSubtr 2 1 conB
      G = CommRing→AbGroup R
      H : ℕ → Type
      H d = coHom d G (fst B)
      module T = Thom B P (invEq circle base) conn R
      module O = genThom B (λ b → Susp∙ (P b)) conB R 2
        (T.Q≃ 1 (circle , secEq circle base))
      module S = Gysin B P conn R 1 circle O.c O.c-id

    eulerClass : H 2
    eulerClass = S.e O.c-id

```

If $E\simeq S^{2m+3}$, its cohomology vanishes in every degree strictly between $0$ and $2m+3$. The code expresses vanishing by contractibility of the type of cohomology classes, so each class in those degrees equals zero.

```agda
    private
      totalVanish : (k : ℕ) → suc k < 3 + doubleℕ m → isContr (coHom (suc k) G S.E)
      totalVanish k bound = subst (λ X → isContr (coHom (suc k) G X))
        (sym (isoToPath totalIso)) (isOfHLevelRetractFromIso 0 (equivToIso (zeroGroup .fst))
          isContrUnit*)
        where
        zeroGroup = Hⁿ[Sᵐ,G]Full G (suc k) (2 + doubleℕ m) .snd (snotz , <→≢ bound)

```

The relevant segment of the Gysin sequence is

$$H^{d+1}(E)\longrightarrow H^d(B)\xrightarrow{\mspace{3mu}(-)\smile e\mspace{3mu}}H^{d+2}(B)\longrightarrow H^{d+2}(E).$$

When $d+2<2m+3$, both outer groups vanish. By exactness, a class in the kernel of cup with $e$ comes from $H^{d+1}(E)$ and hence is zero. Every class in $H^{d+2}(B)$ maps to zero on $E$, so exactness also supplies a preimage. These are the injectivity and surjectivity proofs in `eulerStep`.

```agda
    eulerStep : (d : ℕ) → 2 + d < 3 + doubleℕ m → H d ≃ H (2 + d)
    eulerStep d bound = BijectionIsoToGroupEquiv
      {G = AbGroup→Group (coHomGr d G (fst B))}
      {H = AbGroup→Group (coHomGr (2 + d) G (fst B))}
      (bijIso cup injective surjective) .fst
      where
      t : 2 ≤ 2 + d
      t = suc-≤-suc (suc-≤-suc zero-≤)
      cup = S.⌣-hom O.c-id (2 + d) t
      boundary = S.mapₗ O.c-id (suc d) t

      injective : isInjective cup
      injective x inKer = PT.rec (ST.squash₂ _ _) (λ { (y , eq) →
        sym eq ∙ cong (boundary .fst)
                 (isContr→isProp (totalVanish d (suc-< bound)) y (0ₕ (suc d)))
               ∙ IsGroupHom.pres1 (boundary .snd) })
        (S.Ker-⌣⊂Im-mapₗ O.c-id (suc d) t x inKer)

      surjective : isSurjective cup
      surjective x = S.Ker-mapᵣ⊂Im--⌣ O.c-id (2 + d) t x
        (isContr→isProp (totalVanish (suc d) bound) _ _)

```

The cup product lands in degree $d+2$, while `eulerStep` gives its target as $2+d$. The Gysin construction already transports along a proof that these degrees agree. Since natural numbers form a set, any other proof of this equality gives the same transport.

```agda
    eulerStep-cup : (d : ℕ) (bound : 2 + d < 3 + doubleℕ m) (x : H d)
      (idx : PlusBis._+'_ d 2 ≡ 2 + d)
      → eulerStep d bound .fst x ≡ subst H idx (x ⌣[ R ]C eulerClass)
    eulerStep-cup d bound x idx = cong (λ p → subst H p (x ⌣[ R ]C eulerClass))
      (isSetℕ _ _ (S.minusPath O.c-id (2 + d) (suc-≤-suc (suc-≤-suc zero-≤))) idx)

```

For $B=\mathbb{CP}^{m+1}$, the circle bundle assigns to $b$ the paths from its image in $K(\mathbb Z,2)$ to the base point. Its total space is precisely the fibre of the projection $B\to K(\mathbb Z,2)$ there. Thus `sphereFiberIso` supplies the sphere needed above.

```agda
module ProjectiveGysin (m : ℕ) (R : CommRing ℓ-zero) where
  private
    B : Pointed ℓ-zero
    B = CP (suc m) , (origin , Join.inl refl)
    P : fst B → Type
    P b = fst b ≡ origin
    totalIso : Iso (Σ (fst B) P) (S₊ (3 + doubleℕ m))
    totalIso = compIso (invIso (fiberProjIso CP∞ (ProjectiveFiber (suc m)) origin))
                       (sphereFiberIso (suc m))
  open Bundle B P (CP-connected m) R (isoToEquiv circleIso) m totalIso public
```
