# Nonzero cup powers of classes of higher even degree

Let $F$ be a field and let $z\in H^{2j}(\mathbb{CP}^{m+1};F)$ be nonzero. We show that $z^k\neq 0$ whenever $kj\leq m+1$. For $j=1$ this is the [degree-two statement](ProjectiveCup.lagda.md). The general case uses the same [Gysin equivalence](ProjectiveGysin.lagda.md), now applied $j$ times to write $z$ as a nonzero scalar multiple of the *j*th power of the Euler class. The powers are the [graded cup powers](GradedPower.lagda.md).

```agda
{-# OPTIONS --lossy-unification #-}
module ProjectivePower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Algebra.CommRing.Base using (CommRing→Ring; CommRing→AbGroup)
open import Cubical.Algebra.Field.Base using (Field; FieldStr; Field→CommRing)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.Groups.Connected
  using (H⁰→G; H⁰→G→H⁰)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.Nat
  using (ℕ; zero; suc; doubleℕ; _+_; _·_; +-comm; module PlusBis)
open import Cubical.Data.Nat.Order
import Cubical.HITs.Join as Join
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Relation.Nullary using (¬_)
open import Projective using (CP; origin)
open import ProjectiveGysin using (CP-connected)
open import GradedPower using (gradedPower; powerDegree)

open PlusBis
```

## Doubling and products

Doubling is monotone and additive. Hence $k\cdot 2j=2(kj)$, and a bound $kj\leq m+1$ on the exponent gives the bound $k\cdot 2j<2m+3$ on the degree of the *k*th power.

```agda
private
  double-mono : (i j : ℕ) → i ≤ j → doubleℕ i ≤ doubleℕ j
  double-mono zero j le = zero-≤
  double-mono (suc i) zero le = ⊥.rec (¬-<-zero le)
  double-mono (suc i) (suc j) le = suc-≤-suc (suc-≤-suc
    (double-mono i j (pred-≤-pred le)))

  double-add : (a b : ℕ) → doubleℕ (a + b) ≡ doubleℕ a + doubleℕ b
  double-add zero b = refl
  double-add (suc a) b = cong (λ i → suc (suc i)) (double-add a b)

  mul-double : (k j : ℕ) → k · doubleℕ j ≡ doubleℕ (k · j)
  mul-double zero j = refl
  mul-double (suc k) j = cong (doubleℕ j +_) (mul-double k j) ∙ sym (double-add j (k · j))

degreeBound : (m j k : ℕ) → k · j ≤ suc m → k · doubleℕ j < 3 + doubleℕ m
degreeBound m j k le = subst (_< 3 + doubleℕ m) (sym (mul-double k j))
  (suc-≤-suc (double-mono (k · j) (suc m) le))
```

## Cancelling the Euler class

Write $B=\mathbb{CP}^{m+1}$ and $H^d=H^d(B;F)$. As in degree two, `scalar` assigns to $a\in F$ its constant class in $H^0$, and reindexing along an equality of degrees preserves the zero class in both directions. Cup product on the left commutes with such a reindexing of the right factor.

```agda
module GradedProjectivePowers (m : ℕ) (F : Field ℓ-zero) where
  private
    module K = FieldStr (F .snd)
    R = Field→CommRing F
    ring = CommRing→Ring R
    G = CommRing→AbGroup R
    B = CP (suc m)
    H : ℕ → Type
    H d = coHom d G B
    module Gysin = ProjectiveGysin.ProjectiveGysin m R
    e = Gysin.eulerClass
    conn = isConnectedSubtr 2 1 (CP-connected m)

    scalar : F .fst → H 0
    scalar s = ST.∣ (λ _ → s) ∣₂

    castZero : {i j : ℕ} (p : i ≡ j) → subst H p (0ₕ i) ≡ 0ₕ j
    castZero p = fromPathP (λ k → 0ₕ (p k))

    uncastZero : {i j : ℕ} (p : i ≡ j) (x : H i) → subst H p x ≡ 0ₕ j → x ≡ 0ₕ i
    uncastZero p x h = sym (subst⁻Subst H p x) ∙ cong (subst H (sym p)) h ∙ castZero (sym p)

    cup-cast : (d : ℕ) (y : H d) {i i' : ℕ} (p : i ≡ i') (w : H i)
      → y ⌣[ R ]C subst H p w ≡ subst H (cong (d +'_) p) (y ⌣[ R ]C w)
    cup-cast d y {i} = J
      (λ i' p → (w : H i)
              → y ⌣[ R ]C subst H p w ≡ subst H (cong (d +'_) p) (y ⌣[ R ]C w))
      (λ w → cong (λ v → y ⌣[ R ]C v) (transportRefl w)
           ∙ sym (transportRefl (y ⌣[ R ]C w)))
```

Suppose $y\smile e=0$ and $d+2\leq 2m+2$, where $y\in H^d$ and $e$ is the Euler class. The Gysin equivalence takes both $y$ and $0$ to the same class in $H^{d+2}$. Applying its inverse gives $y=0$.

```agda
    cancelEuler : (d : ℕ) (bound : 2 + d < 3 + doubleℕ m) (x : H d)
                → x ⌣[ R ]C e ≡ 0ₕ _ → x ≡ 0ₕ d
    cancelEuler d bound x h = sym (retEq step x) ∙ cong (invEq step)
      (Gysin.eulerStep-cup d bound x idx ∙ cong (subst H idx) h ∙ castZero idx
      ∙ sym (Gysin.eulerStep-cup d bound (0ₕ d) idx
             ∙ cong (subst H idx) (0ₕ-⌣ {G'' = ring} d 2 e) ∙ castZero idx))
      ∙ retEq step (0ₕ d)
      where
      step = Gysin.eulerStep d bound
      idx = +'≡+ d 2 ∙ +-comm d 2
```

## Cancelling a class of degree $2j$

Let $z\in H^{2j}$ be nonzero and let $y\in H^d$ with $2j+d\leq 2m+2$. We prove that $y\smile z=0$ implies $y=0$ by induction on $j$.

For $j=0$ the class $z$ is the constant class of a scalar $a$, since $B$ is connected. If $a$ were zero, $z$ would be zero, so the field supplies an inverse $b$. Multiplying $y\smile a=0$ on the right by $b$ recovers $y$, since $a\smile b=1$ as constant classes.

```agda
    cancel : (j : ℕ) (z : H (doubleℕ j)) → ¬ z ≡ 0ₕ (doubleℕ j)
      → (d : ℕ) → doubleℕ j + d < 3 + doubleℕ m → (y : H d)
      → y ⌣[ R ]C z ≡ 0ₕ (d +' doubleℕ j) → y ≡ 0ₕ d
    cancel zero z nonzero d bound y yz=0 = uncastZero (+'-comm 0 d) y
      (sym (⌣-1ₕ {G'' = ring} d y) ∙ cong (λ w → y ⌣[ R ]C w) (sym reciprocal)
      ∙ uncastZero (+'-assoc d 0 0) (y ⌣[ R ]C (scalar a ⌣[ R ]C scalar b))
           (sym (assoc⌣ {G'' = ring} d 0 0 y (scalar a) (scalar b))
            ∙ cong (λ w → w ⌣[ R ]C scalar b) ya=0 ∙ 0ₕ-⌣ {G'' = ring} _ 0 (scalar b)))
      where
      a = H⁰→G conn G z

      a=z : scalar a ≡ z
      a=z = H⁰→G→H⁰ conn G z

      a≠0 : ¬ a ≡ K.0r
      a≠0 p = nonzero (sym a=z ∙ cong scalar p)

      b = K.hasInverse a a≠0 .fst

      reciprocal : scalar a ⌣[ R ]C scalar b ≡ 1ₕ {G'' = ring}
      reciprocal = cong scalar (K.hasInverse a a≠0 .snd)

      ya=0 : y ⌣[ R ]C scalar a ≡ 0ₕ (d +' 0)
      ya=0 = cong (λ w → y ⌣[ R ]C w) a=z ∙ yz=0
```

For the step, let $z\in H^{2j+2}$. The Gysin equivalence $H^{2j}\to H^{2j+2}$ is surjective, so $z=z'\smile e$ for some $z'\in H^{2j}$. If $z'$ were zero, $z$ would be zero. Associativity turns $y\smile z=0$ into $(y\smile z')\smile e=0$. Cancelling $e$ gives $y\smile z'=0$, and the induction hypothesis gives $y=0$. The degree bound for $z$ implies the bounds needed for the Gysin equivalence, for cancelling $e$ in degree $d+2j$, and for the induction hypothesis.

```agda
    cancel (suc j) z nonzero d bound y yz=0 =
      cancel j z' z'≠0 d (≤<-trans (≤-suc ≤-sucℕ) bound) y
        (cancelEuler (d +' t) (subst (λ i → 2 + i < 3 + doubleℕ m)
                                 (+-comm t d ∙ sym (+'≡+ d t)) bound)
          (y ⌣[ R ]C z')
          (assoc⌣ {G'' = ring} d t 2 y z' e
           ∙ cong (subst H (+'-assoc d t 2)) inner ∙ castZero (+'-assoc d t 2)))
      where
      t = doubleℕ j

      stepBound : 2 + t < 3 + doubleℕ m
      stepBound = ≤<-trans (≤SumLeft {n = 2 + t} {k = d}) bound

      step = Gysin.eulerStep t stepBound
      idx = +'≡+ t 2 ∙ +-comm t 2
      z' = invEq step z

      decompose : z ≡ subst H idx (z' ⌣[ R ]C e)
      decompose = sym (secEq step z) ∙ Gysin.eulerStep-cup t stepBound z' idx

      z'≠0 : ¬ z' ≡ 0ₕ t
      z'≠0 p = nonzero (decompose
        ∙ cong (subst H idx) (cong (λ w → w ⌣[ R ]C e) p ∙ 0ₕ-⌣ {G'' = ring} t 2 e)
        ∙ castZero idx)

      inner : y ⌣[ R ]C (z' ⌣[ R ]C e) ≡ 0ₕ (d +' (t +' 2))
      inner = uncastZero (cong (d +'_) idx) (y ⌣[ R ]C (z' ⌣[ R ]C e))
        (sym (cup-cast d y idx (z' ⌣[ R ]C e))
         ∙ cong (λ w → y ⌣[ R ]C w) (sym decompose) ∙ yz=0)
```

## Powers

The zeroth power is the unit in $H^0$. Evaluating it at the base point gives $1\in F$, which is distinct from zero. For the induction step, if $z^{k+1}=z^k\smile z$ were zero, `cancel` would give $z^k=0$. The bound $(k+1)j\leq m+1$ ensures that this cancellation takes place in degree $2(k+1)j\leq 2m+2$, and it implies the bound $kj\le m+1$ for the smaller power.

```agda
  powerNonzero : (j : ℕ) (z : H (doubleℕ j)) → ¬ z ≡ 0ₕ (doubleℕ j)
    → (k : ℕ) → k · j ≤ suc m
    → ¬ gradedPower {R = R} (doubleℕ j) k z ≡ 0ₕ (k · doubleℕ j)
  powerNonzero j z nonzero zero le p = K.0≢1 (sym (cong eval p))
    where
    eval : H 0 → F .fst
    eval = ST.rec K.is-set (λ f → f (origin , Join.inl refl))
  powerNonzero j z nonzero (suc k) le p =
    powerNonzero j z nonzero k (≤-trans (≤SumRight {n = k · j} {k = j}) le)
      (cancel j z nonzero (k · doubleℕ j) (degreeBound m j (suc k) le)
        (gradedPower {R = R} (doubleℕ j) k z)
        (uncastZero (powerDegree (doubleℕ j) k) _ p))
```
