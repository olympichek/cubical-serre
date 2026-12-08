# The Hopf fibration on higher homotopy groups

The Hopf projection ${S^3 \to S^2}$ induces an isomorphism ${\pi_k(S^3) \cong \pi_k(S^2)}$ for every ${k \ge 3}$. We use the pointed projection from the total space of the circle bundle over $\mathop{\mathrm{Susp}}(S^1)$. Its fiber over the north pole is $S^1$ with its usual base point.

```agda
module Hopf where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_; ua∙)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso; isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (Σ-syntax; fiberProjEquiv)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.S1 using (S¹; base; isGroupoidS¹)
open import Cubical.HITs.S2.Base using (S²∙)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp.Base using (north; S²IsoSuspS¹)
open import Cubical.HITs.SetTruncation using (isContr→isContrSetTrunc)
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import Cubical.Homotopy.Group.Base using (π; πGr; πIso; 1π)
open import Cubical.Homotopy.Group.LES using (module πLES)
open import Cubical.Homotopy.Hopf using (module S¹Hopf)
open import Cubical.Algebra.Group.Exact using (SES→isEquiv)
open import Cubical.Algebra.Group.Instances.Unit using (isContr→≡UnitGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)

private
  total∙ : Pointed₀
  total∙ = S¹Hopf.TotalHopf , (north , base)

  projection : total∙ →∙ S₊∙ 2
  projection = fst , refl

  module LES = πLES projection

```

The circle is a $1$-type, so the equality between the constant loop and itself is a proposition. Reflexivity inhabits it, making $\Omega^2 S^1$ contractible. Every further loop space of a contractible type is contractible as well. The homotopy group $\pi_j$ is the set truncation of the $j$-fold loop space, so identifying the fiber of the projection with the circle gives ${\pi_j(\mathrm{fiber})=0}$ for all ${j\ge 2}$.

```agda
  circle-loops : (n : ℕ) → isContr (fst ((Ω^ (2 + n)) (S¹ , base)))
  circle-loops zero = inhProp→isContr refl (isGroupoidS¹ _ _ _ _)
  circle-loops (suc n) = isContr→isContrPath (circle-loops n) _ _

  fiber-π : (n : ℕ) → isContr (π (2 + n) LES.fib)
  fiber-π n = subst (λ A → isContr (π (2 + n) A))
    (ua∙ (fiberProjEquiv _ S¹Hopf.HopfSuspS¹ north) refl)
    (isContr→isContrSetTrunc (circle-loops n))

```

Write $E$ for the total space. The long exact sequence contains the segment

$$
\pi_k(S^1) \longrightarrow \pi_k(E) \longrightarrow \pi_k(S^2) \longrightarrow \pi_{k-1}(S^1).
$$

For ${k=3+n}$ the two outer groups are trivial. Exactness then gives both injectivity and surjectivity of the middle homomorphism, which `SES→isEquiv` packages as an equivalence. In the library's indexing, `πGr (2 + n)` denotes the group in degree ${3+n}$.

```agda
  projection-equiv : (n : ℕ) → GroupEquiv (πGr (2 + n) total∙) (πGr (2 + n) (S₊∙ 2))
  projection-equiv n .fst .fst = LES.A→B (2 + n) .fst
  projection-equiv n .fst .snd =
    SES→isEquiv (isContr→≡UnitGroup (fiber-π (suc n))) (isContr→≡UnitGroup (fiber-π n))
      (LES.fib→A (2 + n)) (LES.A→B (2 + n)) (LES.B→fib (1 + n))
      (LES.Ker-A→B⊂Im-fib→A (2 + n)) (LES.Ker-B→fib⊂Im-A→B (1 + n))
  projection-equiv n .snd = LES.A→B (2 + n) .snd

```

The pointed identifications ${S^3 \simeq E}$ and ${\mathop{\mathrm{Susp}}(S^1) \simeq S^2}$ put this equivalence in the desired sphere models. Its forward map carries the identity to the identity. If the image of $x$ were the identity, injectivity would therefore give ${x=1}$, contradicting the given witness.

```agda
πS³≃πS² : (n : ℕ) → GroupEquiv (πGr (2 + n) (S₊∙ 3)) (πGr (2 + n) S²∙)
πS³≃πS² n =
  compGroupEquiv (πIso (isoToEquiv S¹Hopf.IsoS³TotalHopf , refl) (2 + n))
    (compGroupEquiv (projection-equiv n)
      (πIso (isoToEquiv (invIso S²IsoSuspS¹) , refl) (2 + n)))

Hopf-nonzero : (n : ℕ)
  → (Σ[ x ∈ π (3 + n) (S₊∙ 3) ] ¬ (x ≡ 1π (3 + n) {A = S₊∙ 3}))
  → Σ[ x ∈ π (3 + n) S²∙ ] ¬ (x ≡ 1π (3 + n) {A = S²∙})
Hopf-nonzero n (x , nonzero) =
  e .fst .fst x , λ p → nonzero
    (isoFunInjective (equivToIso (e .fst)) x _ (p ∙ sym (IsGroupHom.pres1 (e .snd))))
  where
  e = πS³≃πS² n
```
