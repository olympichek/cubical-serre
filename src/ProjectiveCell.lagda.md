# The top cell of a projective space

The stage $\mathbb{CP}^{n+1}$ is obtained from $\mathbb{CP}^n$ by attaching one cell along the sphere $S^{2n+1}$. We record two consequences of this description. The first is an induction principle for dependent functions on $\mathbb{CP}^{n+1}$. The second is the map ${\mathbb{CP}^{n+1}\to\Sigma S^{2n+1}}$ that collapses the old stage, together with its compatibility with the power maps. [The projective stages](Projective.lagda.md)

```agda
module ProjectiveCell where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (Σ-syntax)
import Cubical.HITs.Join as Join
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid; suspFun)
open import Projective
```

## Induction over the new cell

A point of $\mathbb{CP}^{n+1}$ lies over some $b$ in ${K(\mathbb Z,2)}$ and is a point of the join of the paths ${o=b}$ with the old fibre. The left end of this join, taken over all $b$, is the contractible space of based paths. To define a dependent function it is therefore enough to give its value at the constant path, its values on the old stage, and the dependent paths along the join segments that start at the constant path. Those segments are indexed by the attaching sphere. Path induction on ${(b,p)}$ produces the value at every left end together with all the segments leaving it, so the resulting function needs no computation rule for path induction.

```agda
module _ {ℓ} (n : ℕ) (Q : CP (suc n) → Type ℓ)
  (centre : Q (origin , Join.inl refl))
  (old : (x : CP n) → Q (include n x))
  (cell : (u : HopfFiber n)
        → PathP (λ i → Q (origin , Join.push refl u i)) centre (old (attach n u)))
  where
  private
    Segments : (b : CP∞) → origin ≡ b → Type ℓ
    Segments b p = Σ[ c ∈ Q (b , Join.inl p) ]
      ((u : ProjectiveFiber n b) → PathP (λ i → Q (b , Join.push p u i)) c (old (b , u)))

    segments : (b : CP∞) (p : origin ≡ b) → Segments b p
    segments b p = J Segments (centre , cell) p

  CP-elim : (x : CP (suc n)) → Q x
  CP-elim (b , Join.inl p) = fst (segments b p)
  CP-elim (b , Join.inr u) = old (b , u)
  CP-elim (b , Join.push p u i) = snd (segments b p) u i
```

## Collapsing the old stage

Send the left end of each join to the north pole and the old stage to the south pole. A join segment from the path ${p:o=b}$ to a point $u$ of the old fibre over $b$ goes to a meridian. To index it by the attaching sphere, transport $u$ back along $p$ into the fibre over $o$.

```agda
topCell : (n : ℕ) → CP (suc n) → Susp (HopfFiber n)
topCell n (b , Join.inl p) = north
topCell n (b , Join.inr u) = south
topCell n (b , Join.push p u i) = merid (subst (ProjectiveFiber n) (sym p) u) i
```

The power map $\psi_q$ acts on each fibre, and this action commutes with transport along $p$. Path induction on $p$ reduces the claim to the fibre over $o$, where both transports are trivial. Consequently the collapse map carries $\psi_q$ to the suspension of its action on the attaching sphere.

```agda
private
  pullPower : (n q : ℕ) {b : CP∞} (p : origin ≡ b) (u : ProjectiveFiber n b)
    → subst (ProjectiveFiber n) (sym (cong (power∞ q) p)) (fiberPower n q u)
    ≡ fiberPower n q (subst (ProjectiveFiber n) (sym p) u)
  pullPower n q = J (λ b p → (u : ProjectiveFiber n b)
      → subst (ProjectiveFiber n) (sym (cong (power∞ q) p)) (fiberPower n q u)
      ≡ fiberPower n q (subst (ProjectiveFiber n) (sym p) u))
    (λ u → transportRefl (fiberPower n q u)
         ∙ cong (fiberPower n q) (sym (transportRefl u)))

topCell-power : (n q : ℕ) (x : CP (suc n))
  → topCell n (power (suc n) q x) ≡ suspFun (fiberPower n q) (topCell n x)
topCell-power n q (b , Join.inl p) = refl
topCell-power n q (b , Join.inr u) = refl
topCell-power n q (b , Join.push p u i) j = merid (pullPower n q p u j) i
```
