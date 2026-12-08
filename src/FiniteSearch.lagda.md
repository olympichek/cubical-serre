# Search in a finite range

Let $P$ and $Q$ be families over the natural numbers, and suppose that for every ${k\le U}$ we have $P(k)$ or $Q(k)$. If $P(k)$ cannot hold for all ${k\le U}$, then we can name a ${k\le U}$ with $Q(k)$. The proof inspects the range from the top. At ${k=U}$ the given alternative either supplies $Q(U)$ or leaves the shorter range ${k\le U-1}$, where $P$ again cannot hold throughout. When ${U=0}$ the range is the single point $0$.

```agda
module FiniteSearch where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-suc; ≤-split; ≤0→≡0; pred-≤-pred)
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
open import Cubical.Data.Sum as ⊎ using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)

search : ∀ {ℓ ℓ'} {P : ℕ → Type ℓ} {Q : ℕ → Type ℓ'} (U : ℕ)
  → ((k : ℕ) → k ≤ U → P k ⊎ Q k)
  → ¬ ((k : ℕ) → k ≤ U → P k)
  → Σ[ k ∈ ℕ ] (k ≤ U) × Q k
search {P = P} zero choice notAll = ⊎.rec
  (λ p → ⊥.rec (notAll λ k k≤0 → subst P (sym (≤0→≡0 k≤0)) p))
  (λ q → zero , ≤-refl , q)
  (choice zero ≤-refl)
search {P = P} {Q} (suc U) choice notAll = ⊎.rec below
  (λ q → suc U , ≤-refl , q)
  (choice (suc U) ≤-refl)
  where
  below : P (suc U) → Σ[ k ∈ ℕ ] (k ≤ suc U) × Q k
  below p =
    let (k , k≤U , q) = search U (λ k k≤U → choice k (≤-suc k≤U)) notBelow
    in k , ≤-suc k≤U , q
    where
    notBelow : ¬ ((k : ℕ) → k ≤ U → P k)
    notBelow all = notAll λ k k≤U → ⊎.rec
      (λ k<U → all k (pred-≤-pred k<U)) (λ k≡U → subst P (sym k≡U) p) (≤-split k≤U)
```
