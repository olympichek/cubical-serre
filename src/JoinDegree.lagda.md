# Degrees of joins of sphere maps

For self-maps ${f:S^a\to S^a}$ and ${g:S^b\to S^b}$ of positive-dimensional spheres, the join $f\ast g$ acts on ${S^a\ast S^b\simeq S^{a+b+1}}$ with degree $\deg(f)\deg(g)$. First we compute the degree when one factor is the identity. The general formula then follows by composition.

```agda
module JoinDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed using (Pointed₀; pt)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Int using (ℤ; pos; pos·pos) renaming (_·_ to _·ℤ_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; doubleℕ; _^_; ·-identityʳ)
open import Cubical.HITs.Join
open import Cubical.HITs.Sn using (S₊; S₊∙; IsoSucSphereSusp)
open import Cubical.HITs.Sn.Degree using (degree; degreeComp; degreeComp'; degreeSusp)
open import Cubical.HITs.Susp
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Projective
open import Extension using (circlePowerDegree)

private
  variable
    A B C D E₁ E₂ : Type

  conjugate : Iso A B → (A → A) → B → B
  conjugate e f = Iso.fun e ∘ f ∘ Iso.inv e

```

There are several useful identifications of a join with a sphere. The degree of an endomorphism is independent of which identification we use to conjugate it onto the sphere. Indeed, for two identifications ${e,d}$, put ${u=e d^{-1}}$ and ${v=d f e^{-1}}$. The conjugates of $f$ are homotopic to $uv$ and $vu$, whose degrees agree by multiplicativity and commutativity of integer multiplication.

```agda
  degree-coordinate : (n : ℕ) (e d : Iso A (S₊ n)) (f : A → A)
    → degree n (conjugate e f) ≡ degree n (conjugate d f)
  degree-coordinate n e d f =
    cong (degree n) (funExt λ x → cong (Iso.fun e) (sym (Iso.ret d _)))
    ∙ degreeComp n u v ∙ sym (degreeComp' n v u)
    ∙ cong (degree n) (funExt λ x → cong (Iso.fun d ∘ f) (Iso.ret e _))
    where
    u = Iso.fun e ∘ Iso.inv d
    v = Iso.fun d ∘ f ∘ Iso.inv e

```

## The action on one factor

Joining on the left with $S^0$ suspends the right factor. For the induction on the dimension of the left sphere, we also need the equivalence ${(\Sigma A)\ast B\simeq\Sigma(A\ast B)}$ to carry the action of a self-map $g$ of $B$ to the suspended action. In `join-susp-natural` the only higher-dimensional case is a join segment whose left endpoint runs along a meridian. The cubical filler compares the image of that square under the suspended map with the square formed directly at $g(b)$.

```agda
  join-compose : (f : A → C) (g : B → D) (h : C → E₁) (k : D → E₂)
    (x : join A B) → join→ (h ∘ f) (k ∘ g) x ≡ join→ h k (join→ f g x)
  join-compose f g h k (inl a) = refl
  join-compose f g h k (inr b) = refl
  join-compose f g h k (push a b i) = refl

  susp-natural : (e : A → B) (f : A → A) (g : B → B)
    → ((x : A) → e (f x) ≡ g (e x))
    → (x : Susp A) → suspFun e (suspFun f x) ≡ suspFun g (suspFun e x)
  susp-natural e f g h north = refl
  susp-natural e f g h south = refl
  susp-natural e f g h (merid a i) j = merid (h a j) i

  join-susp-natural : (P Q : Pointed₀) (g : fst Q → fst Q)
    (x : join (Susp (fst P)) (fst Q))
    → joinSusp→suspJoin {A = P} {B = Q} (join→ (idfun _) g x)
    ≡ suspFun (join→ (idfun _) g) (joinSusp→suspJoin {A = P} {B = Q} x)
  join-susp-natural P Q g (inl north) = refl
  join-susp-natural P Q g (inl south) = refl
  join-susp-natural P Q g (inl (merid a i)) = refl
  join-susp-natural P Q g (inr b) = refl
  join-susp-natural P Q g (push north b i) = refl
  join-susp-natural P Q g (push south b i) = refl
  join-susp-natural P Q g (push (merid a j) b i) t =
    hcomp (λ k → λ { (i = i0) → merid (push a (g b) (~ k)) j
                   ; (i = i1) → north
                   ; (j = i0) → north
                   ; (j = i1) → merid (push (pt P) (g b) (~ k)) (~ i)
                   ; (t = i1) → suspFun (join→ (idfun _) g) (filler k) })
          (merid (inr (g b)) (~ i ∧ j))
    where
    filler : I → Susp (join (fst P) (fst Q))
    filler = hfill (λ k → λ { (i = i0) → merid (push a b (~ k)) j
                            ; (i = i1) → north
                            ; (j = i0) → north
                            ; (j = i1) → merid (push (pt P) b (~ k)) (~ i) })
                   (inS (merid (inr b) (~ i ∧ j)))

  boolJoin : Iso (join Bool B) (Susp B)
  boolJoin = compIso join-comm (invIso Susp-iso-joinBool)

  bool-natural : (g : B → B) (x : join Bool B)
    → Iso.fun boolJoin (join→ (idfun _) g x) ≡ suspFun g (Iso.fun boolJoin x)
  bool-natural g (inl true) = refl
  bool-natural g (inl false) = refl
  bool-natural g (inr b) = refl
  bool-natural g (push true b i) = refl
  bool-natural g (push false b i) = refl

```

Starting with the two-point sphere and moving one suspension out of the join at each step gives `rightIso`. Under it the map $\mathrm{id}_{S^m}\ast g$ becomes the ${(m+1)}$-fold suspension of $g$. The inductive step in `right-natural` first moves the suspension past the join and then suspends the equality for the smaller sphere.

```agda
  rightIso : (m n : ℕ) → Iso (join (S₊ m) (S₊ (suc n))) (S₊ (suc (m + suc n)))
  rightIso zero n = boolJoin
  rightIso (suc m) n =
    compIso (Iso→joinIso (IsoSucSphereSusp m) idIso)
      (compIso (Iso-joinSusp-suspJoin {A = S₊∙ m} {B = S₊∙ (suc n)})
               (congSuspIso (rightIso m n)))

  liftRight : (m n : ℕ) → (S₊ (suc n) → S₊ (suc n))
    → S₊ (suc (m + suc n)) → S₊ (suc (m + suc n))
  liftRight zero n g = suspFun g
  liftRight (suc m) n g = suspFun (liftRight m n g)

  right-natural : (m n : ℕ) (g : S₊ (suc n) → S₊ (suc n))
    (x : join (S₊ m) (S₊ (suc n)))
    → Iso.fun (rightIso m n) (join→ (idfun _) g x)
    ≡ liftRight m n g (Iso.fun (rightIso m n) x)
  right-natural zero n g = bool-natural g
  right-natural (suc m) n g x =
    cong (suspFun (Iso.fun E) ∘ switch)
      (sym (join-compose (idfun _) g a (idfun _) x) ∙ join-compose a (idfun _) (idfun _) g x)
    ∙ cong (suspFun (Iso.fun E)) (join-susp-natural (S₊∙ m) (S₊∙ (suc n)) g y)
    ∙ susp-natural (Iso.fun E) (join→ (idfun _) g) (liftRight m n g)
                   (right-natural m n g) (switch y)
    where
    a = Iso.fun (IsoSucSphereSusp m)
    y = join→ a (idfun _) x
    switch = joinSusp→suspJoin {A = S₊∙ m} {B = S₊∙ (suc n)}
    E = rightIso m n

```

Suspension preserves degree. Applying this fact ${m+1}$ times shows that $\mathrm{id}_{S^m}\ast g$ has degree $\deg(g)$ in the coordinates of `rightIso`. The change-of-coordinates lemma gives the same answer for any chosen identification with a sphere of the required dimension.

```agda
  lift-degree : (m n : ℕ) (g : S₊ (suc n) → S₊ (suc n))
    → degree (suc (m + suc n)) (liftRight m n g) ≡ degree (suc n) g
  lift-degree zero n g = sym (degreeSusp (suc n) g)
  lift-degree (suc m) n g = sym (degreeSusp (suc (m + suc n)) (liftRight m n g))
                            ∙ lift-degree m n g

  right-degree : (m n : ℕ) {d : ℕ} (p : suc (m + suc n) ≡ d)
    (e : Iso (join (S₊ m) (S₊ (suc n))) (S₊ d)) (g : S₊ (suc n) → S₊ (suc n))
    → degree d (conjugate e (join→ (idfun _) g)) ≡ degree (suc n) g
  right-degree m n p = J (λ d _ → (e : Iso _ (S₊ d)) (g : S₊ (suc n) → S₊ (suc n))
                           → degree d (conjugate e (join→ (idfun _) g)) ≡ degree (suc n) g)
    (λ e g → degree-coordinate _ e d (join→ (idfun _) g)
      ∙ cong (degree _) (funExt λ x → right-natural m n g (Iso.inv d x)
                                     ∙ cong (liftRight m n g) (Iso.sec d x))
      ∙ lift-degree m n g) p
    where
    d = rightIso m n

```

## Multiplicativity

Factor $f\ast g$ as ${(f\ast\mathrm{id})\circ(\mathrm{id}\ast g)}$. The second factor has degree $\deg(g)$ by `right-degree`. Interchanging the join factors conjugates the first factor to $\mathrm{id}\ast f$, so its degree is $\deg(f)$. Multiplicativity of degree for composition now gives `joinDegree`.

```agda
  conjugate-natural : (e : Iso A B) (s : Iso B C) (f : A → A) (g : B → B)
    → ((x : A) → Iso.fun e (f x) ≡ g (Iso.fun e x))
    → conjugate (compIso e s) f ≡ conjugate s g
  conjugate-natural e s f g h = funExt λ x →
    cong (Iso.fun s) (h (Iso.inv e (Iso.inv s x)) ∙ cong g (Iso.sec e (Iso.inv s x)))

  switch-natural : (f : A → A) (g : B → B) (x : join A B)
    → join-commFun (join→ f g x) ≡ join→ g f (join-commFun x)
  switch-natural f g (inl a) = refl
  switch-natural f g (inr b) = refl
  switch-natural f g (push a b i) = refl

  degree-composite : (n : ℕ) (s : Iso A (S₊ n)) (f g : A → A)
    → degree n (conjugate s (f ∘ g)) ≡ degree n (conjugate s f) ·ℤ degree n (conjugate s g)
  degree-composite n s f g =
    cong (degree n) (funExt λ x → cong (Iso.fun s ∘ f) (sym (Iso.ret s _)))
    ∙ degreeComp n (conjugate s f) (conjugate s g)

joinDegree : (m n : ℕ) (e : Iso (join (S₊ (suc m)) (S₊ (suc n))) (S₊ (suc (suc m + suc n))))
  (f : S₊ (suc m) → S₊ (suc m)) (g : S₊ (suc n) → S₊ (suc n))
  → degree (suc (suc m + suc n)) (conjugate e (join→ f g))
  ≡ degree (suc m) f ·ℤ degree (suc n) g
joinDegree m n e f g =
  cong (degree dim) (cong (conjugate e) (funExt (join-compose (idfun _) g f (idfun _))))
  ∙ degree-composite dim e (join→ f (idfun _)) (join→ (idfun _) g)
  ∙ cong₂ _·ℤ_ left (right-degree (suc m) n refl e g)
  where
  dim = suc (suc m + suc n)
  left : degree dim (conjugate e (join→ f (idfun _))) ≡ degree (suc m) f
  left = cong (degree dim) (sym (conjugate-natural join-comm e (join→ (idfun _) f) (join→ f (idfun _))
                                 (switch-natural (idfun _) f)))
       ∙ right-degree (suc n) m (cong suc (+-comm (suc n) (suc m))) (compIso join-comm e) f

```

## The power map on an attaching sphere

The attaching sphere for $\mathbb{CP}^{n+1}$ is the join of ${n+1}$ circle fibres. On each one the projective power map has degree $q$ by `circlePower-natural` and `circlePowerDegree`. To apply the product formula to the fibres themselves, `joinDegreeIn` first conjugates each factor map by its own sphere identification. [Projective spaces and their power maps](Projective.lagda.md) · [The circle power degree](Extension.lagda.md)

```agda
private
  join-coordinate-map : (e : Iso A C) (d : Iso B D) (f : A → A) (g : B → B)
    (x : join A B) → Iso.fun (Iso→joinIso e d) (join→ f g x)
    ≡ join→ (conjugate e f) (conjugate d g) (Iso.fun (Iso→joinIso e d) x)
  join-coordinate-map e d f g (inl a) i = inl (Iso.fun e (f (Iso.ret e a (~ i))))
  join-coordinate-map e d f g (inr b) i = inr (Iso.fun d (g (Iso.ret d b (~ i))))
  join-coordinate-map e d f g (push a b j) i =
    push (Iso.fun e (f (Iso.ret e a (~ i)))) (Iso.fun d (g (Iso.ret d b (~ i)))) j

  fiber-circle-degree : (q : ℕ) → degree 1 (conjugate circleIso (fiberPower 0 q)) ≡ pos q
  fiber-circle-degree q = cong (degree 1) (funExt λ x →
    circlePower-natural q (Iso.inv circleIso x) ∙ cong (circlePower q) (Iso.sec circleIso x))
    ∙ circlePowerDegree q

private
  joinDegreeIn : (m n : ℕ) (d : Iso A (S₊ (suc m))) (e : Iso B (S₊ (suc n)))
    (s : Iso (join (S₊ (suc m)) (S₊ (suc n))) (S₊ (suc (suc m + suc n))))
    (f : A → A) (g : B → B)
    → degree (suc (suc m + suc n)) (conjugate (compIso (Iso→joinIso d e) s) (join→ f g))
    ≡ degree (suc m) (conjugate d f) ·ℤ degree (suc n) (conjugate e g)
  joinDegreeIn m n d e s f g =
    cong (degree (suc (suc m + suc n)))
      (conjugate-natural (Iso→joinIso d e) s (join→ f g) (join→ (conjugate d f) (conjugate e g))
        (join-coordinate-map d e f g))
    ∙ joinDegree m n s (conjugate d f) (conjugate e g)

```

If $D_n$ denotes the degree on the fibre $S^{2n+1}$, the join decomposition gives ${D_0=q}$ and ${D_{n+1}=qD_n}$. Thus the degree on the attaching sphere is $q^{n+1}$. The induction uses only the circle value and the product formula. Passing both to `PowerDegrees` lets Agda identify the maps at each step without unfolding the definition of degree.

```agda
private
  module PowerDegrees (D : (n : ℕ) → (S₊ n → S₊ n) → ℤ)
    (product : {A B : Type} (m n : ℕ) (d : Iso A (S₊ (suc m))) (e : Iso B (S₊ (suc n)))
      (s : Iso (join (S₊ (suc m)) (S₊ (suc n))) (S₊ (suc (suc m + suc n))))
      (f : A → A) (g : B → B)
      → D (suc (suc m + suc n)) (conjugate (compIso (Iso→joinIso d e) s) (join→ f g))
      ≡ D (suc m) (conjugate d f) ·ℤ D (suc n) (conjugate e g))
    (circle : (q : ℕ) → D 1 (conjugate circleIso (fiberPower 0 q)) ≡ pos q) where

    compute : (n q : ℕ)
      → D (suc (doubleℕ n)) (conjugate (sphereFiberIso n) (fiberPower n q {b = origin}))
      ≡ pos (q ^ suc n)
    compute zero q = circle q ∙ cong pos (sym (·-identityʳ q))
    compute (suc n) q =
      product {HopfFiber 0} {HopfFiber n} 0 (doubleℕ n) circleIso (sphereFiberIso n)
        (IsoSphereJoin 1 (suc (doubleℕ n))) (fiberPower 0 q) (fiberPower n q {b = origin})
      ∙ cong₂ _·ℤ_ (circle q) (compute n q) ∙ sym (pos·pos q (q ^ suc n))

fiberPowerDegree : (n q : ℕ)
  → degree (suc (doubleℕ n)) (conjugate (sphereFiberIso n) (fiberPower n q {b = origin}))
  ≡ pos (q ^ suc n)
fiberPowerDegree = PowerDegrees.compute degree joinDegreeIn fiber-circle-degree
```
