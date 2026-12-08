# The loop class of an odd-dimensional sphere

Let $a=2j+2$ and consider $S^{a+1}$, the suspension of $S^a$. A cocycle $u:S^a\to K(R,a)$ gives a class of degree $a$ on $\Omega S^{a+1}$, exactly as in the [case $a=2$](LoopCup.lagda.md). Since $a$ is even, the same argument shows that its *p*th cup power vanishes when $p\cdot1_R=0$. The suspension map $S^a\to\Omega S^{a+1}$ pulls the class back to $u$.

```agda
{-# OPTIONS --lossy-unification #-}
module OddSphere where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.CommRing.Base
open import Cubical.Algebra.Field.Base using (FieldStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Ring using (module RingTheory)
open import Cubical.Data.Nat
  using (ℕ; zero; suc; _+_; _·_; doubleℕ; +-suc; isEvenT; module PlusBis)
open import Cubical.Data.Sigma using (_×_; _,_; fst; snd)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid; suspFun↑)
open import Cubical.HITs.Susp.Properties using (toSusp)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (EM→ΩEM+1; ΩEM+1→EM; Iso-EM-ΩEM+1; EM→ΩEM+1-0ₖ; ΩEM+1→EM-refl; ΩEM+1→EM-hom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; 0ₕ; _+ₕ_)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
  using (Hⁿ[Sⁿ,G]≅G; isContr-Hᵐ⁺ⁿ[Sⁿ,G]; gen-HⁿSⁿ-raw; gen-HⁿSⁿ-raw↦1)
open import Cubical.Relation.Nullary using (¬_)
open import CupPower using (cup-natural)
open import GradedPower using (gradedPower; gradedPower-natural; graded-translation)
open import LoopCup using (path-fibration-glue)
open import LoopClass using (LoopClass)
open import Primes using (IsPrime)
open import Residues using (residueRing; residueField; residue-characteristic)

open PlusBis

private
  evenDouble : (j : ℕ) → isEvenT (doubleℕ j)
  evenDouble zero = tt
  evenDouble (suc j) = evenDouble j
```

## The class and its meridian formula

Write $a=a'+2$. Suspending $u$ and looping gives `loop-cocycle` on the loops at the north pole, and the same formula defines a cocycle on the paths from north to south. Appending the meridian at $x$ adds $u(x)$. In particular the suspension map $x\mapsto\mathop{\mathrm{merid}}(x)\cdot\mathop{\mathrm{merid}}(\ast)^{-1}$ recovers $u$ when $u(\ast)=0$.

```agda
module _ {G : AbGroup ℓ-zero} (a' : ℕ) (u : S₊ (2 + a') → EM G (2 + a')) where
  private
    a = 2 + a'
    Sphere = Susp (S₊ a)

  suspend-cocycle : Sphere → EM G (suc a)
  suspend-cocycle = suspFun↑ (0ₖ {G = G} (suc a)) (λ x → EM→ΩEM+1 {G = G} a (u x))

  loop-cocycle : Path Sphere north north → EM G a
  loop-cocycle q = ΩEM+1→EM {G = G} a (cong suspend-cocycle q)

  south-cocycle : Path Sphere north south → EM G a
  south-cocycle q = ΩEM+1→EM {G = G} a (cong suspend-cocycle q)

  loop-cocycle-refl : loop-cocycle refl ≡ 0ₖ {G = G} a
  loop-cocycle-refl = ΩEM+1→EM-refl {G = G} a

  add-meridian : (x : S₊ a) (q : Path Sphere north north)
    → south-cocycle (q ∙ merid x) ≡ loop-cocycle q +[ a ]ₖ u x
  add-meridian x q =
      cong (ΩEM+1→EM {G = G} a) (cong-∙ suspend-cocycle q (merid x))
    ∙ ΩEM+1→EM-hom {G = G} a (cong suspend-cocycle q) (EM→ΩEM+1 {G = G} a (u x))
    ∙ cong (λ z → loop-cocycle q +[ a ]ₖ z) (Iso.ret (Iso-EM-ΩEM+1 {G = G} a) (u x))

  loop-cocycle-meridian : u (ptSn a) ≡ 0ₖ {G = G} a
    → (x : S₊ a) → loop-cocycle (toSusp (S₊∙ a) x) ≡ u x
  loop-cocycle-meridian based x =
      cong (ΩEM+1→EM {G = G} a)
        (cong-∙ suspend-cocycle (merid x) (sym (merid (ptSn a)))
         ∙ cong (λ z → EM→ΩEM+1 {G = G} a (u x) ∙ sym z)
                (cong (EM→ΩEM+1 {G = G} a) based ∙ EM→ΩEM+1-0ₖ {G = G} a)
         ∙ sym (rUnit _))
    ∙ Iso.ret (Iso-EM-ΩEM+1 {G = G} a) (u x)
```

## The vanishing power

Let $a$ be even and $p\cdot1_R=0$. On the product of $S^a$ with the loop space, the meridian formula reads $t^{\ast}[c_S]=\mathop{\mathrm{pr}}\nolimits_2^{\ast}[c_N]+\mathop{\mathrm{pr}}\nolimits_1^{\ast}[u]$. The square of $\mathop{\mathrm{pr}}\nolimits_1^{\ast}[u]$ is pulled back from $H^{2a}(S^a;R)=0$. The [translation lemma](GradedPower.lagda.md) therefore gives equal *p*th powers on both sides, and these powers glue over the path fibration. [Gluing over a suspension](LoopCup.lagda.md)

```agda
module _ (R : CommRing ℓ-zero) (a' : ℕ) (even : isEvenT (2 + a'))
  (u : S₊ (2 + a') → EM (CommRing→AbGroup R) (2 + a')) where
  private
    G = CommRing→AbGroup R
    a = 2 + a'
    Sphere = Susp (S₊ a)
    N = Path Sphere north north
    S = Path Sphere north south

    act : S₊ a × N → S
    act (x , q) = q ∙ merid x

    square-zero : (x : coHom a G (S₊ a)) → x ⌣[ R ]C x ≡ 0ₕ (a +' a)
    square-zero x = isContr→isProp
      (subst (λ k → isContr (coHom k G (S₊ a))) (cong suc (+-suc (suc a') (suc a')))
        (isContr-Hᵐ⁺ⁿ[Sⁿ,G] G (suc a') (suc a'))) _ _

  loop-power-zero : (p : ℕ)
    → RingTheory.fromℕ (CommRing→Ring R) (suc p) ≡ CommRingStr.0r (snd R)
    → gradedPower {R = R} a (suc p) ∣ loop-cocycle {G = G} a' u ∣₂ ≡ 0ₕ (suc p · a)
  loop-power-zero p char = path-fibration-glue {A = S₊ a} {H = G} (suc (a' + p · a))
    (Φ ∣ loop-cocycle {G = G} a' u ∣₂) (Φ ∣ south-cocycle {G = G} a' u ∣₂)
    (gradedPower-natural {R = R} a (suc p) snd ∣ loop-cocycle {G = G} a' u ∣₂
     ∙ sym (graded-translation {R = R} a even (suc p) char
              (coHomFun {G = G} a snd ∣ loop-cocycle {G = G} a' u ∣₂)
              (coHomFun {G = G} a fst ∣ u ∣₂)
              (sym (cup-natural {R = R} a a fst ∣ u ∣₂ ∣ u ∣₂)
               ∙ cong (coHomFun {G = G} (a +' a) fst) (square-zero ∣ u ∣₂)))
     ∙ cong Φ (sym (cong ∣_∣₂ (funExt λ (x , q) → add-meridian {G = G} a' u x q)))
     ∙ sym (gradedPower-natural {R = R} a (suc p) act ∣ south-cocycle {G = G} a' u ∣₂))
    where
    Φ : {X : Type₀} → coHom a G X → coHom (suc p · a) G X
    Φ = gradedPower {R = R} a (suc p)
```

## The loop class

Take $R=\mathbb Z/p$ with $p=n+1$ prime, and let $u$ be the generator of $H^a(S^a;R)$ with $a=2j+2$. The isomorphism $H^a(S^a;R)\cong R$ sends its class to $1\ne0$, so the class is nonzero. The meridian formula identifies the pullback of the loop class along the suspension map with this generator. Together with the vanishing power this is a [loop class](LoopClass.lagda.md) on $S^{2j+3}$.

```agda
oddLoopClass : (j n : ℕ) → IsPrime (suc n) → LoopClass (suc (doubleℕ j)) j n
oddLoopClass j n prime =
    loop-cocycle {G = G} a' u
  , loop-cocycle-refl {G = G} a' u
  , loop-power-zero R a' (evenDouble (suc j)) u n (residue-characteristic n)
  , toSusp (S₊∙ a)
  , λ trivial → generator-nonzero
      (sym (cong ∣_∣₂ (funExt (loop-cocycle-meridian {G = G} a' u based))) ∙ trivial)
  where
  R = residueRing n
  G = CommRing→AbGroup R
  a' = doubleℕ j
  a = 2 + a'
  module F = FieldStr (snd (residueField n prime))
  u = fst (gen-HⁿSⁿ-raw (CommRing→Ring R) a)

  based : u (ptSn a) ≡ 0ₖ {G = G} a
  based = snd (gen-HⁿSⁿ-raw (CommRing→Ring R) a)

  generator-nonzero : ¬ (∣ u ∣₂ ≡ 0ₕ a {G = G})
  generator-nonzero trivial = F.0≢1
    (sym (IsGroupHom.pres1 (snd e)) ∙ cong (fst (fst e)) (sym trivial)
     ∙ gen-HⁿSⁿ-raw↦1 (CommRing→Ring R) a)
    where e = Hⁿ[Sⁿ,G]≅G G (suc a')
```
