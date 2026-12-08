# Search in a finite range

Let $P$ and $Q$ be families over the natural numbers, and suppose that for every $k$ with $B<k\le U$ we have $P(k)$ or $Q(k)$. If $P(k)$ cannot hold throughout this range, then we can name a $k$ in the range with $Q(k)$. The proof inspects the range from the top. At $k=U$ the given alternative either supplies $Q(U)$ or leaves the shorter range $B<k\le U-1$, where $P$ again cannot hold throughout. An empty range would make the hypothesis vacuous, which is impossible.

```agda
module FiniteSearch where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order
  using (_<_; _≤_; ¬-<-zero; <-irrefl; ≤-refl; ≤-suc; ≤-trans; ≤-split; pred-≤-pred; splitℕ-<)
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
open import Cubical.Data.Sum as ⊎ using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)

search : ∀ {ℓ ℓ'} {P : ℕ → Type ℓ} {Q : ℕ → Type ℓ'} (B U : ℕ)
  → ((k : ℕ) → B < k → k ≤ U → P k ⊎ Q k)
  → ¬ ((k : ℕ) → B < k → k ≤ U → P k)
  → Σ[ k ∈ ℕ ] (B < k) × (k ≤ U) × Q k
search B zero choice notAll =
  ⊥.rec (notAll λ k B<k k≤0 → ⊥.rec (¬-<-zero (≤-trans B<k k≤0)))
search {P = P} {Q} B (suc U) choice notAll = ⊎.rec atTop outside (splitℕ-< B (suc U))
  where
  outside : suc U ≤ B → Σ[ k ∈ ℕ ] (B < k) × (k ≤ suc U) × Q k
  outside U≤B = ⊥.rec (notAll λ k B<k k≤U → ⊥.rec (<-irrefl (≤-trans (≤-trans B<k k≤U) U≤B)))

  widen : Σ[ k ∈ ℕ ] (B < k) × (k ≤ U) × Q k → Σ[ k ∈ ℕ ] (B < k) × (k ≤ suc U) × Q k
  widen (k , B<k , k≤U , q) = k , B<k , ≤-suc k≤U , q

  atTop : B < suc U → Σ[ k ∈ ℕ ] (B < k) × (k ≤ suc U) × Q k
  atTop B<U = ⊎.rec below (λ q → suc U , B<U , ≤-refl , q) (choice (suc U) B<U ≤-refl)
    where
    below : P (suc U) → Σ[ k ∈ ℕ ] (B < k) × (k ≤ suc U) × Q k
    below p = widen (search B U (λ k B<k k≤U → choice k B<k (≤-suc k≤U)) notBelow)
      where
      notBelow : ¬ ((k : ℕ) → B < k → k ≤ U → P k)
      notBelow all = notAll λ k B<k k≤U → ⊎.rec
        (λ k<U → all k B<k (pred-≤-pred k<U)) (λ k≡U → subst P (sym k≡U) p) (≤-split k≤U)
```
