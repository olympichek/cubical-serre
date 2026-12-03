# Nonzero cup powers on complex projective space

Let $F$ be a field and let $x\in H^2(\mathbb{CP}^{m+1};F)$ be nonzero. We show that $x^k\neq 0$ for every $0\leq k\leq m+1$, including the power in the top degree. The [Gysin equivalence](ProjectiveGysin.lagda.md) gives cancellation for cup product with the Euler class. To cancel an arbitrary $x$, we first identify its coefficient relative to the Euler class.

```agda
{-# OPTIONS --lossy-unification #-}
module ProjectiveCup where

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
open import Cubical.Data.Nat using (ℕ; zero; suc; doubleℕ; _+_; +-comm; module PlusBis)
open import Cubical.Data.Nat.Order
import Cubical.HITs.Join as Join
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Relation.Nullary using (¬_)
open import Projective using (CP; origin)
open import ProjectiveGysin using (CP-connected)
open import CupPower using (cupPower; cupDegree)

open PlusBis

private
  double-mono : (i j : ℕ) → i ≤ j → doubleℕ i ≤ doubleℕ j
  double-mono zero j le = zero-≤
  double-mono (suc i) zero le = ⊥.rec (¬-<-zero le)
  double-mono (suc i) (suc j) le = suc-≤-suc (suc-≤-suc
    (double-mono i j (pred-≤-pred le)))

```

Write $B=\mathbb{CP}^{m+1}$ and $H^d=H^d(B;F)$. Since $B$ is connected, every element of $H^0$ is represented by a constant map. We write `scalar` for the map assigning to $a\in F$ its constant class. Reindexing a cohomology group along an equality of degrees preserves its zero class in both directions.

```agda
module ProjectivePowers (m : ℕ) (F : Field ℓ-zero) where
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

    bottomBound : 2 < 3 + doubleℕ m
    bottomBound = suc-≤-suc (suc-≤-suc (suc-≤-suc zero-≤))

```

In degree zero the same equivalence takes $H^0$ onto $H^2$. Applying its inverse to $x$ gives a scalar $a$ with $x=a\smile e$. If $a$ were zero, $x$ would be zero, so the field supplies an inverse $b$ for $a$. Now $y\smile x=0$ implies $(y\smile a)\smile e=0$ by associativity. Cancelling $e$ gives $y\smile a=0$. Multiplying on the right by $b$ recovers $y$, since $a\smile b=1$ as constant classes.

```agda
    cancelClass : (x : H 2) → ¬ x ≡ 0ₕ 2
      → (d : ℕ) → 2 + d < 3 + doubleℕ m → (y : H d)
      → y ⌣[ R ]C x ≡ 0ₕ _ → y ≡ 0ₕ d
    cancelClass x nonzero d bound y yx=0 = uncastZero (+'-comm 0 d) y
      (sym (⌣-1ₕ {G'' = ring} d y) ∙ cong (λ z → y ⌣[ R ]C z) (sym reciprocal)
      ∙ uncastZero (+'-assoc d 0 0) (y ⌣[ R ]C (scalar a ⌣[ R ]C scalar b))
           (sym (assoc⌣ {G'' = ring} d 0 0 y (scalar a) (scalar b))
            ∙ cong (λ z → z ⌣[ R ]C scalar b) cancel ∙ 0ₕ-⌣ {G'' = ring} _ 0 (scalar b)))
      where
      step = Gysin.eulerStep 0 bottomBound
      h₀ = invEq step x
      a = H⁰→G conn G h₀

      a·e=x : scalar a ⌣[ R ]C e ≡ x
      a·e=x = cong (λ z → z ⌣[ R ]C e) (H⁰→G→H⁰ conn G h₀)
            ∙ sym (substRefl {B = H} (h₀ ⌣[ R ]C e))
            ∙ sym (Gysin.eulerStep-cup 0 bottomBound h₀ refl) ∙ secEq step x

      a≠0 : ¬ a ≡ K.0r
      a≠0 p = nonzero (sym a·e=x ∙ cong (λ z → scalar z ⌣[ R ]C e) p
                     ∙ 0ₕ-⌣ {G'' = ring} 0 2 e)
      b = K.hasInverse a a≠0 .fst
      reciprocal : scalar a ⌣[ R ]C scalar b ≡ 1ₕ {G'' = ring}
      reciprocal = cong scalar (K.hasInverse a a≠0 .snd)

      cancel : y ⌣[ R ]C scalar a ≡ 0ₕ _
      cancel = cancelEuler (d +' 0) (subst (λ j → 2 + j < 3 + doubleℕ m)
                 (sym (+'-rid d)) bound) (y ⌣[ R ]C scalar a)
             (assoc⌣ {G'' = ring} d 0 2 y (scalar a) e
             ∙ cong (subst H (+'-assoc d 0 2))
                (cong (λ z → y ⌣[ R ]C z) a·e=x ∙ yx=0) ∙ castZero (+'-assoc d 0 2))

```

The zeroth [cup power](CupPower.lagda.md) is the unit in $H^0$. Evaluating it at the base point gives $1\in F$, which is distinct from zero. For the induction step, if $x^{k+1}=x^k\smile x$ were zero, `cancelClass` would give $x^k=0$. The bound $k+1\leq m+1$ ensures that this cancellation takes place in degree $2k+2\leq 2m+2$.

```agda
  powerNonzero : (x : H 2) → ¬ x ≡ 0ₕ 2 → (k : ℕ) → k ≤ suc m
               → ¬ cupPower {R = R} k x ≡ 0ₕ (doubleℕ k)
  powerNonzero x nz zero le p = K.0≢1 (sym (cong eval p))
    where
    eval : H 0 → F .fst
    eval = ST.rec K.is-set (λ f → f (origin , Join.inl refl))
  powerNonzero x nz (suc k) le p = powerNonzero x nz k (<-weaken le)
    (cancelClass x nz (doubleℕ k) (suc-≤-suc (double-mono (suc k) (suc m) le))
      (cupPower {R = R} k x) (uncastZero (cupDegree k) _ p))
```
