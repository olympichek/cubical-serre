# Finding a nonroot over a prime field

Given a prime $p$ and an exponent ${1<d<p}$, we seek a natural number $q$ such that ${q^d\not\equiv q\pmod p}$. The proof finds a nonroot of the monic polynomial ${X^d-X}$ among the ${d+1}$ distinct residues ${0,\ldots,d}$. The intermediate root bound works over any field with decidable equality.

```agda
module PolynomialRoots where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Field
open import Cubical.Algebra.Ring using (module RingTheory)
import Cubical.Data.Empty as ⊥
open import Cubical.Data.Fin using (Fin; discreteFin)
open import Cubical.Data.Fin.Arithmetic using (_·ₘ_)
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.Nat as Nat
open import Cubical.Data.Nat.Order using (_<_; <≤-trans; ¬-<-zero; <-irrefl)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ)
import Cubical.Data.FinData as D
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Relation.Nullary using (¬_; Discrete; yes; no)
open import Cubical.Tactics.CommRingSolver using (solve!)
open import Primes
open import Residues

module _ {ℓ} (F : Field ℓ) where
  private
    R = Field→CommRing F
    K = fst F
    open CommRingStr (snd R)
    open Exponentiation R
    open RingTheory (CommRing→Ring R) using (equalByDifference)
    open FieldStr (snd F) using (hasInverse; 0≢1)
```

A monic polynomial of degree zero is the constant $1$. A monic polynomial of degree ${d+1}$ is stored as a pair ${(a,P)}$ representing ${a+XP(X)}$, where $P$ is monic of degree $d$. This representation fixes the leading coefficient and gives Horner’s rule for `eval`.

```agda
    Monic : ℕ → Type ℓ
    Monic zero = Unit*
    Monic (suc d) = K × Monic d

    eval : (d : ℕ) → Monic d → K → K
    eval zero P x = 1r
    eval (suc d) (a , P) x = a + x · eval d P x
```

For a point $z$ and a monic polynomial $P$ of positive degree, `quotient` constructs the monic $Q$ one degree lower satisfying

$$P(x)=P(z)+Q(x)(x-z).$$

To see the recursive step, write ${P(X)=a+XT(X)}$. If ${T(x)-T(z)=U(x)(x-z)}$, then ${P(x)-P(z)=(T(z)+xU(x))(x-z)}$. Thus the next quotient has constant coefficient $T(z)$ and tail $U$.

```agda
    quotient : (d : ℕ) → Monic (suc d) → K → Monic d
    quotient zero P z = tt*
    quotient (suc d) (a , P) z = eval (suc d) P z , quotient d P z

    divide : (d : ℕ) (P : Monic (suc d)) (x z : K)
      → eval (suc d) P x ≡ eval (suc d) P z + eval d (quotient d P z) x · (x + (- z))
    divide zero (a , P) x z = solve! R
    divide (suc d) (a , P) x z =
      cong (λ u → a + x · u) (divide d P x z) ∙ rearrange a x z _ _
      where
      rearrange : (a x z v w : K)
        → a + x · (v + w · (x + (- z))) ≡ (a + z · v) + (v + x · w) · (x + (- z))
      rearrange a x z v w = solve! R
```

For a monic polynomial of degree $d$ and ${d+1}$ distinct field elements, `find-nonroot` returns the index of a nonroot. At degree zero any point works since ${1\ne 0}$. Otherwise, test the first point $z$. If ${P(z)=0}$, apply the induction hypothesis to the quotient $Q$ on the remaining points. It gives an $x$ with ${Q(x)\ne 0}$ and ${x\ne z}$. Since ${x-z}$ is invertible, ${P(x)=Q(x)(x-z)}$ is nonzero as well.

```agda
    find-nonroot : (dec : Discrete K) (d : ℕ) (P : Monic d)
      (points : D.Fin (suc d) → K) → (∀ {i j} → points i ≡ points j → i ≡ j)
      → Σ[ i ∈ D.Fin (suc d) ] ¬ (eval d P (points i) ≡ 0r)
    find-nonroot dec zero P points inj = D.zero , λ eq → 0≢1 (sym eq)
    find-nonroot dec (suc d) P points inj with dec (eval (suc d) P (points D.zero)) 0r
    ... | no nonzero = D.zero , nonzero
    ... | yes root with find-nonroot dec d (quotient d P (points D.zero))
                         (λ i → points (D.suc i)) (λ eq → D.injSucFin (inj eq))
    ...   | i , nonzero = D.suc i , λ eq → nonzero
            (Units.UnitsAreNotZeroDivisors R (x + (- z)) ⦃ hasInverse _ apart ⦄ value
              (sym (+IdL product) ∙ cong (_+ product) (sym root)
               ∙ sym (divide d P x z) ∙ eq))
      where
      x = points (D.suc i)
      z = points D.zero
      value = eval d (quotient d P z) x
      product = value · (x + (- z))
      apart : ¬ (x + (- z) ≡ 0r)
      apart eq = D.snotz (inj (equalByDifference x z eq))
```

For ${d=m+2}$, the coefficients ${(0,-1,X^m)}$ in this representation give ${0+X(-1+X\cdot X^m)=X^d-X}$. At the point selected by `find-nonroot`, equality ${x^d=x}$ would make that value zero.

```agda
    monomial : (d : ℕ) → Monic d
    monomial zero = tt*
    monomial (suc d) = 0r , monomial d

    eval-power : (m : ℕ) (x : K) → eval m (monomial m) x ≡ x ^ m
    eval-power zero x = refl
    eval-power (suc m) x = +IdL _ ∙ cong (x ·_) (eval-power m x)

  power-differs : (dec : Discrete K) (m : ℕ) (points : D.Fin (suc (suc (suc m))) → K)
    → (∀ {i j} → points i ≡ points j → i ≡ j)
    → Σ[ i ∈ D.Fin (suc (suc (suc m))) ] ¬ (points i ^ suc (suc m) ≡ points i)
  power-differs dec m points inj with
    find-nonroot dec (suc (suc m)) (0r , (- 1r) , monomial m) points inj
  ... | i , nonzero = i , λ eq → nonzero
      (cong (λ u → 0r + x · ((- 1r) + x · u)) (eval-power m x)
       ∙ simplify x (x ^ m) ∙ cong (_+ (- x)) eq ∙ +InvR x)
    where
    x = points i
    simplify : (x w : K) → 0r + x · ((- 1r) + x · w) ≡ x · (x · w) + (- x)
    simplify x w = solve! R
```

In the [prime field](Residues.lagda.md) with ${p=n+1}$ elements, ${d<p}$ ensures that ${0,\ldots,d}$ are distinct representatives. Taking the natural-number index of the selected point gives $q$. The lemma `reduce-power` identifies the reduction of $q^d$ with the *d*th power computed in the field, so the same $q$ witnesses the required incongruence.

```agda
module _ (n : ℕ) (prime : IsPrime (suc n)) where
  private
    F = residueField n prime
    open Exponentiation (residueRing n) using (_^_)

    reduce-power : (a k : ℕ) → reduce n (a Nat.^ k) ≡ reduce n a ^ k
    reduce-power a zero = refl
    reduce-power a (suc k) =
      reduce-mul n a (a Nat.^ k) ∙ cong (reduce n a ·ₘ_) (reduce-power a k)

  powerWitness : (m : ℕ) → 1 < m → m < suc n
    → Σ[ q ∈ ℕ ] ¬ (reduce n q ≡ reduce n (q Nat.^ m))
  powerWitness zero large _ = ⊥.rec (¬-<-zero large)
  powerWitness (suc zero) large _ = ⊥.rec (<-irrefl large)
  powerWitness d@(suc (suc m)) _ below =
    let i , different = power-differs F (discreteFin {suc n}) m points
                          (λ eq → D.inj-toℕ (cong fst eq))
        q = D.toℕ i
        x = points i
        section = reduce-section n x
    in q , λ eq → different
      (sym (cong (_^ d) section) ∙ sym (reduce-power q d) ∙ sym eq ∙ section)
    where
    points : D.Fin (suc d) → Fin (suc n)
    points i = D.toℕ i , <→<ᵗ (<≤-trans (D.toℕ<n i) below)
```
