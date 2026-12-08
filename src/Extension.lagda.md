# Extending a loop-valued map over a projective cell

Let $g:\mathbb{CP}^n\to\Omega S^3$. To extend a map from $\mathbb{CP}^n$ over the next cell, its restriction to the attaching sphere $S^{2n+1}$ must be nullhomotopic. We use a projective power map $\psi_q$ to modify $g$ so that this restriction cancels. The same modification has a computable effect on the bottom $S^2$, which lets us track the class through successive extensions.

```agda
module Extension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Int as Int using (ℤ; pos)
open import Cubical.Data.Nat using (ℕ; suc; zero; doubleℕ; _+_; _·_)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Truncation using (propTruncTrunc1Iso)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.HITs.S1.Base using (S¹; base; loop; intLoop)
open import Cubical.HITs.Susp.Base using (suspFun)
open import Cubical.HITs.Sn.Base
open import Cubical.HITs.Sn.Degree
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; ∣_∣₁)
open import Cubical.HITs.SetTruncation using (∣_∣₂; PathIdTrunc₀Iso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
  using (∙Π; 1Π; ∙Π∘∙; ∙Π-lUnit; ∙Π-rUnit)
open import Projective

loopPower : ∀ {ℓ} {A : Type ℓ} {b : A} → ℕ → b ≡ b → b ≡ b
loopPower zero p = refl
loopPower (suc d) p = p ∙ loopPower d p

```

## The action of degree on loops

There are two ways to combine pointed maps $f,g:S^{n+1}\to\Omega Y$. Pinching the sphere gives their sum `∙Π`, while concatenating the two loops at each point gives their pointwise product. To identify these operations, form the pinch sum of $(f,1)$ and $(1,g)$ in $\Omega Y\times\Omega Y$, where $1$ is the constant loop. Its two projections are $f$ and $g$ by the unit laws. Postcomposing with concatenation therefore gives the pointwise product, and naturality of the pinch sum identifies it with the original sum.

```agda
loopSphereSum : ∀ {ℓ} (n : ℕ) {Y : Pointed ℓ}
  (f g : S₊∙ (suc n) →∙ Ω Y)
  → fst (∙Π {n = suc n} f g) ≡ λ x → f .fst x ∙ g .fst x
loopSphereSum n {Y} f g =
  cong (λ z → ∙Π {n = suc n} z g .fst) (sym leftUnit)
  ∙ cong (λ z → ∙Π {n = suc n} (mul ∘∙ l) z .fst) (sym rightUnit)
  ∙ cong fst (sym (∙Π∘∙ n l r mul))
  ∙ funExt (λ x → cong₂ _∙_ (funExt⁻ (cong fst first) x)
                             (funExt⁻ (cong fst second) x))
  where
  L = Ω Y
  T : Pointed _
  T = (fst L × fst L) , (refl , refl)
  l r : S₊∙ (suc n) →∙ T
  l = (λ x → f .fst x , refl) , λ i → f .snd i , refl
  r = (λ x → refl , g .fst x) , λ i → refl , g .snd i
  mul : T →∙ L
  mul = (λ z → z .fst ∙ z .snd) , sym (rUnit refl)
  leftUnit : mul ∘∙ l ≡ f
  leftUnit = →∙Homogeneous≡ (isHomogeneousPath (fst Y) refl)
    (funExt (λ x → sym (rUnit (f .fst x))))
  rightUnit : mul ∘∙ r ≡ g
  rightUnit = →∙Homogeneous≡ (isHomogeneousPath (fst Y) refl)
    (funExt (λ x → sym (lUnit (g .fst x))))
  pr₁ pr₂ : T →∙ L
  pr₁ = fst , refl
  pr₂ = snd , refl
  same : {h k : S₊∙ (suc n) →∙ L} → h .fst ≡ k .fst → h ≡ k
  same = →∙Homogeneous≡ (isHomogeneousPath (fst Y) refl)
  first : pr₁ ∘∙ ∙Π l r ≡ f
  first = ∙Π∘∙ n l r pr₁ ∙ cong₂ ∙Π (same refl) (same refl) ∙ ∙Π-rUnit f
  second : pr₂ ∘∙ ∙Π l r ≡ g
  second = ∙Π∘∙ n l r pr₂ ∙ cong₂ ∙Π (same refl) (same refl) ∙ ∙Π-lUnit g

```

The $d$-fold pinch sum of the identity is a sphere self-map of degree $d$, since degree takes pinch sums to sums of integers. Postcomposing this representative with a pointed $f:S^{n+1}\to\Omega Y$ gives the $d$-fold pointwise power of $f$. Degree classifies sphere self-maps up to homotopy, so every self-map $s$ of degree $d$ has the same effect. The equality of set-truncated maps yields a merely existing homotopy $f\circ s\simeq f^d$ in `degreeAction`.

```agda
sphereMultiple : (n d : ℕ) → S₊∙ (suc n) →∙ S₊∙ (suc n)
sphereMultiple n zero = 1Π
sphereMultiple n (suc d) = ∙Π (idfun∙ _) (sphereMultiple n d)

multipleDegree : (n d : ℕ) → degree (suc n) (sphereMultiple n d .fst) ≡ pos d
multipleDegree n zero = degreeConst (suc n)
multipleDegree n (suc d) = degreeHom (idfun∙ _) (sphereMultiple n d)
  ∙ cong₂ Int._+_ (degreeIdfun (suc n)) (multipleDegree n d)
  ∙ sym (Int.pos+ 1 d)

multipleAction : ∀ {ℓ} (n d : ℕ) {Y : Pointed ℓ} (f : S₊∙ (suc n) →∙ Ω Y)
  → f .fst ∘ sphereMultiple n d .fst ≡ loopPower d ∘ f .fst
multipleAction n zero f = funExt (λ _ → f .snd)
multipleAction n (suc d) f =
  cong fst (∙Π∘∙ n (idfun∙ _) (sphereMultiple n d) f)
  ∙ loopSphereSum n (f ∘∙ idfun∙ _) (f ∘∙ sphereMultiple n d)
  ∙ funExt (λ x → cong (f .fst x ∙_) (funExt⁻ (multipleAction n d f) x))

degreeAction : ∀ {ℓ} (n d : ℕ) {Y : Pointed ℓ} (f : S₊∙ (suc n) →∙ Ω Y)
  (s : S₊ (suc n) → S₊ (suc n)) → degree (suc n) s ≡ pos d
  → ∥ f .fst ∘ s ≡ loopPower d ∘ f .fst ∥₁
degreeAction n d f s deg = PT.map (λ h → cong (f .fst ∘_) h ∙ multipleAction n d f)
  (Iso.fun PathIdTrunc₀Iso
    (sym (Iso.ret e ∣ s ∣₂)
     ∙ cong (Iso.inv e) (deg ∙ sym (multipleDegree n d))
     ∙ Iso.ret e ∣ sphereMultiple n d .fst ∣₂))
  where
  e = degree∥₂Iso n

```

The attaching sphere comes with an isomorphism to a standard sphere, and its map into a loop space $\Omega Y$ need not carry specified basepoint data. We conjugate its self-map by the isomorphism to compute the degree. Suppose every loop in $Y$ is merely equal to the constant loop. Then the image of the sphere's basepoint supplies the pointing needed for `degreeAction` inside the propositional truncation of `loopDegreeAction`. Since $S^3$ is simply connected, this applies to $\Omega S^3$ and gives `sphereDegreeAction`.

```agda
LoopsS³ : Type
LoopsS³ = fst (Ω (S₊∙ 3))

private
  merelyRefl : (p : LoopsS³) → ∥ p ≡ refl ∥₁
  merelyRefl p = Iso.inv propTruncTrunc1Iso
    (isConnectedPath 1 (isConnectedPath 2
      (isConnectedSubtr 3 1 (sphereConnected 3)) _ _) p refl .fst)

sphereDegree : ∀ {ℓ} {X : Type ℓ} {n : ℕ} → Iso X (S₊ (suc n)) → (X → X) → ℤ
sphereDegree {n = n} e s = degree (suc n) (Iso.fun e ∘ s ∘ Iso.inv e)

loopDegreeAction : ∀ {ℓ ℓ'} {Y : Pointed ℓ'} → ((p : typ (Ω Y)) → ∥ p ≡ refl ∥₁)
  → {X : Type ℓ} (n d : ℕ) (e : Iso X (S₊ (suc n)))
  (s : X → X) (f : X → typ (Ω Y)) → sphereDegree e s ≡ pos d
  → ∥ f ∘ s ≡ loopPower d ∘ f ∥₁
loopDegreeAction {Y = Y} connected n d e s f deg = PT.rec PT.squash₁ step
  (connected (f (Iso.inv e (ptSn (suc n)))))
  where
  step : f (Iso.inv e (ptSn (suc n))) ≡ refl → ∥ f ∘ s ≡ loopPower d ∘ f ∥₁
  step p = PT.map (λ h → funExt λ x →
        cong (f ∘ s) (sym (Iso.ret e x))
      ∙ cong f (sym (Iso.ret e _))
      ∙ funExt⁻ h (Iso.fun e x)
      ∙ cong (loopPower d ∘ f) (Iso.ret e x))
    (degreeAction n d {Y = Y} (f ∘ Iso.inv e , p) _ deg)

sphereDegreeAction : ∀ {ℓ} {X : Type ℓ} (n d : ℕ) (e : Iso X (S₊ (suc n)))
  (s : X → X) (f : X → LoopsS³) → sphereDegree e s ≡ pos d
  → ∥ f ∘ s ≡ loopPower d ∘ f ∥₁
sphereDegreeAction = loopDegreeAction {Y = S₊∙ 3} merelyRefl

```

## Cancelling the attaching map

Write $a:S^{2n+1}\to\mathbb{CP}^n$ for the attaching map and $s$ for the lift of $\psi_q$ to the sphere. The square $\psi_q\circ a=a\circ s$ makes $(g\circ\psi_q)\circ a$ homotopic to $(g\circ a)^d$ when $s$ has degree $d$. Thus the pointwise product $g^d\cdot(g\circ\psi_q)^{-1}$ restricts to a loop followed by its inverse. The resulting nullhomotopy is exactly the input to the [extension over a projective cell](Projective.lagda.md). The extended map restricts to this product by construction. The construction `cellExtension` applies to every $\Omega Y$ whose loops are merely constant, and `projectiveExtension` is its instance for $S^3$.

```agda
cellExtension : ∀ {ℓ} {Y : Pointed ℓ} → ((p : typ (Ω Y)) → ∥ p ≡ refl ∥₁)
  → (n q d : ℕ) (g : CP n → typ (Ω Y))
  → sphereDegree (sphereFiberIso n) (fiberPower n q) ≡ pos d
  → ∥ Σ[ h ∈ (CP (suc n) → typ (Ω Y)) ]
      (h ∘ include n ≡ λ x → loopPower d (g x) ∙ sym (g (power n q x))) ∥₁
cellExtension {Y = Y} connected n q d g deg = PT.map build
  (loopDegreeAction {Y = Y} connected (doubleℕ n) d (sphereFiberIso n) (fiberPower n q)
    (g ∘ attach n) deg)
  where
  difference : CP n → typ (Ω Y)
  difference x = loopPower d (g x) ∙ sym (g (power n q x))

  build : (g ∘ attach n ∘ fiberPower n q ≡ loopPower d ∘ g ∘ attach n)
    → Σ[ h ∈ (CP (suc n) → typ (Ω Y)) ] (h ∘ include n ≡ difference)
  build eq = extend n difference refl
    (λ u → sym (cong (loopPower d (g (attach n u)) ∙_)
                     (cong sym (funExt⁻ eq u)) ∙ rCancel _)) , refl

projectiveExtension : (n q d : ℕ) (g : CP n → LoopsS³)
  → sphereDegree (sphereFiberIso n) (fiberPower n q) ≡ pos d
  → ∥ Σ[ h ∈ (CP (suc n) → LoopsS³) ]
      (h ∘ include n ≡ λ x → loopPower d (g x) ∙ sym (g (power n q x))) ∥₁
projectiveExtension = cellExtension {Y = S₊∙ 3} merelyRefl

```

On the bottom sphere suppose that $\psi_q$ acts by degree $q$ and write $d=k+q$. If $u$ is the restriction of $g$ to that sphere, the product used in the extension restricts to $u^{k+q}\cdot(u^q)^{-1}\simeq u^k$. This cancellation only combines powers of the same loop. The equality in `extendBottom` records the resulting restriction as part of the extension witness.

```agda
loopPowerAdd : ∀ {ℓ} {Y : Type ℓ} {y : Y} (k q : ℕ) (p : y ≡ y)
  → loopPower (k + q) p ≡ loopPower k p ∙ loopPower q p
loopPowerAdd zero q p = lUnit _
loopPowerAdd (suc k) q p = cong (p ∙_) (loopPowerAdd k q p) ∙ assoc _ _ _

loopPowerMul : ∀ {ℓ} {Y : Type ℓ} {y : Y} (k d : ℕ) (p : y ≡ y)
  → loopPower k (loopPower d p) ≡ loopPower (k · d) p
loopPowerMul zero d p = refl
loopPowerMul (suc k) d p =
  cong (loopPower d p ∙_) (loopPowerMul k d p) ∙ sym (loopPowerAdd d (k · d) p)

extendBottom : (n q k : ℕ) (bottom : S₊ 2 → CP n) (s : S₊ 2 → S₊ 2)
  → power n q ∘ bottom ≡ bottom ∘ s
  → degree 2 s ≡ pos q
  → sphereDegree (sphereFiberIso n) (fiberPower n q) ≡ pos (k + q)
  → (g : CP n → LoopsS³)
  → ∥ Σ[ h ∈ (CP (suc n) → LoopsS³) ]
      (h ∘ include n ∘ bottom ≡ loopPower k ∘ g ∘ bottom) ∥₁
extendBottom n q k bottom s square botDeg topDeg g =
  PT.rec2 PT.squash₁ step (projectiveExtension n q (k + q) g topDeg)
    (sphereDegreeAction 1 q idIso s (g ∘ bottom) botDeg)
  where
  step : Σ[ h ∈ (CP (suc n) → LoopsS³) ]
          (h ∘ include n ≡ λ x → loopPower (k + q) (g x) ∙ sym (g (power n q x)))
       → (g ∘ bottom ∘ s ≡ loopPower q ∘ g ∘ bottom)
       → ∥ Σ[ h ∈ (CP (suc n) → LoopsS³) ]
           (h ∘ include n ∘ bottom ≡ loopPower k ∘ g ∘ bottom) ∥₁
  step (h , restrict) bottomAction = ∣ h , funExt (λ x →
    let p = g (bottom x)
        pᵏ = loopPower k p
        pᵠ = loopPower q p
    in funExt⁻ restrict (bottom x)
      ∙ cong₂ _∙_ (loopPowerAdd k q p)
           (cong sym (cong g (funExt⁻ square x) ∙ funExt⁻ bottomAction x))
      ∙ sym (assoc pᵏ pᵠ (sym pᵠ))
      ∙ cong (pᵏ ∙_) (rCancel pᵠ)
      ∙ sym (rUnit pᵏ)) ∣₁

```

In the projective tower the bottom sphere is the projective line $\mathbb{CP}^1\simeq S^2$ followed by the stage inclusions. On this line $\psi_q$ is the suspension of the circle map that winds the generating loop $q$ times. Increasing $q$ by one adds the identity under the pinch sum, so this circle map has degree $q$. Suspension preserves degree, and the inclusions commute with $\psi_q$. These facts supply the bottom-square and degree hypotheses of `extendBottom` at every stage.

```agda
circlePowerDegree : (q : ℕ) → degree 1 (circlePower q) ≡ pos q
circlePowerDegree zero = cong (degree 1) (funExt constant) ∙ degreeConst 1
  where
  constant : (x : S¹) → circlePower 0 x ≡ base
  constant base = refl
  constant (loop i) = refl
circlePowerDegree (suc q) =
  cong (degree 1) (funExt next) ∙ degreeHom (circlePower q , refl) (idfun∙ _)
  ∙ cong₂ Int._+_ (circlePowerDegree q) (degreeIdfun 1)
  ∙ Int.+Comm (pos q) (pos 1) ∙ sym (Int.pos+ 1 q)
  where
  next : (x : S¹) → circlePower (suc q) x
                   ≡ ∙Π {n = 1} (circlePower q , refl) (idfun∙ _) .fst x
  next base = refl
  next (loop i) j = ((doubleCompPath-filler refl (intLoop (pos q)) refl j)
                      ∙ doubleCompPath-filler refl loop refl j) i

bottomSphere : (n : ℕ) → S₊ 2 → CP (suc n)
bottomSphere zero = Iso.inv lineIso
bottomSphere (suc n) = include (suc n) ∘ bottomSphere n

bottomPower : (n q : ℕ) → power (suc n) q ∘ bottomSphere n
             ≡ bottomSphere n ∘ suspFun (circlePower q)
bottomPower zero q = funExt λ x →
  sym (Iso.ret lineIso _)
  ∙ cong (Iso.inv lineIso) (linePower q (Iso.inv lineIso x)
                            ∙ cong (suspFun (circlePower q)) (Iso.sec lineIso x))
bottomPower (suc n) q = cong (include (suc n) ∘_) (bottomPower n q)

extendProjectiveStage : (n q k : ℕ) (g : CP (suc n) → LoopsS³)
  → sphereDegree (sphereFiberIso (suc n)) (fiberPower (suc n) q) ≡ pos (k + q)
  → ∥ Σ[ h ∈ (CP (suc (suc n)) → LoopsS³) ]
       (h ∘ bottomSphere (suc n) ≡ loopPower k ∘ g ∘ bottomSphere n) ∥₁
extendProjectiveStage n q k g deg =
  extendBottom (suc n) q k (bottomSphere n) (suspFun (circlePower q))
    (bottomPower n q) (sym (degreeSusp 1 (circlePower q)) ∙ circlePowerDegree q) deg g
```
