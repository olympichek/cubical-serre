# Cubical Serre

This library proves Serre’s nonvanishing theorem for spheres in Cubical Agda. For every sphere $S^N$ with ${N\ge2}$ and every prime $p$, odd if $N$ is even, one of finitely many explicit groups $\pi_k(S^N)$ with ${k\ge2p}$ contains a nonidentity class, and the proof computes which. Consequently the homotopy groups of $S^N$ do not vanish above any bound, $S^N$ has no finite h-level, and $\pi_{2p}(S^2)$ is nontrivial for every prime $p$. [Documentation](https://olympichek.github.io/cubical-serre/)

## Nonvanishing in degrees determined by a prime

[`oddSphereNonvanishing`](https://olympichek.github.io/cubical-serre/Serre.html#oddSphereNonvanishing) and [`evenSphereNonvanishing`](https://olympichek.github.io/cubical-serre/Serre.html#evenSphereNonvanishing) prove the following. Let ${j=i}$ for the odd sphere $S^{2i+3}$, and ${j=2i}$ for the even sphere $S^{2i+2}$, where $p$ must be odd. Then for some ${r\le(p-1)j}$ the group $\pi_{2(p+j+r)}(S^N)$ contains a nonidentity class. The index $r$ is computed; only the class is propositionally truncated.

1. Find a class $b$ of even degree ${2(j+1)}$ on $\Omega S^N$ with coefficients in $\mathbb F_p$, with ${b^p=0}$, that is nonzero on a map ${S^{2(j+1)}\to\Omega S^N}$. For odd $N$ it has degree ${N-1}$ and is detected by the suspension map. For even $N$ it has degree ${2(N-1)}$ and is detected, for odd $p$, by a commutator of two suspension maps. [Odd spheres](src/OddSphere.lagda.md) · [Even spheres](src/EvenSphere.lagda.md)
2. Start from ${\mathbb{CP}^{j+1}\to S^{2(j+1)}\to\Omega S^N}$, collapsing all but the top cell. The power-map step extends this map while keeping $b$ nonzero, up to the first cell where its coefficient could vanish modulo $p$. The remaining cells up to $\mathbb{CP}^{p(j+1)}$ have attaching classes in the groups $\pi_{2(p+j+r)}(S^N)$ with ${r\le(p-1)j}$. If all these groups were trivial, the attaching maps would be null. [Induction over the cells](src/Tower.lagda.md)
3. On $\mathbb{CP}^{p(j+1)}$ the class would pull back to a nonzero class, whose *p*th cup power is nonzero. This contradicts ${b^p=0}$, so the candidate groups are not all trivial. [Projective stages from a loop class](src/Spheres.lagda.md)
4. By the Serre finiteness theorem in the Cubical library, each $\pi_k(S^N)$ is finitely presented, so it is either trivial or contains a nonidentity class. A search through the candidates finds a nontrivial group. [Finitely presented groups](src/GroupDichotomy.lagda.md) · [Homotopy groups of spheres](src/SphereGroups.lagda.md) · [Finite search](src/FiniteSearch.lagda.md)

## Nonvanishing above every bound

[`sphereNonvanishing`](https://olympichek.github.io/cubical-serre/Serre.html#sphereNonvanishing) proves for every ${N\ge2}$ and every bound $B$ that there is a degree ${k>B}$ with a nonidentity class in $\pi_k(S^N)$. Choose an odd prime ${p>B}$; every candidate degree is at least $2p$.

## Sᴺ has no finite h-level

[`Sⁿ-not-truncated`](https://olympichek.github.io/cubical-serre/Serre.html#Sⁿ-not-truncated) follows from `sphereNonvanishing`. If $S^N$ had h-level $h$, then $\pi_k(S^N)$ would be trivial for every ${k\ge h}$.

## Nonvanishing in degree 2p for S²

[`primeNonvanishing`](https://olympichek.github.io/cubical-serre/Serre.html#primeNonvanishing) proves that $\pi_{2p}(S^2)$ contains a nonidentity class for every prime $p$. For $S^3$ we have ${j=0}$, so the only candidate degree is $2p$. The Hopf fibration carries the class from $\pi_{2p}(S^3)$ to $\pi_{2p}(S^2)$. [The Hopf fibration](src/Hopf.lagda.md)

## Typechecking and documentation

Use [Agda 2.9.0](https://github.com/agda/agda/releases/tag/v2.9.0) and [Cubical revision `47a6e53`](https://github.com/agda/cubical/tree/47a6e53089f16a8409efe402f1b172f9050a113c). [Register the Cubical checkout’s `cubical.agda-lib` with Agda](https://agda.readthedocs.io/en/latest/tools/package-system.html#installing-libraries). Import `Serre` to use the definitions. To check the library from the repository root, run

```sh
agda -Werror src/Serre.lagda.md
```

With Python 3 and Pandoc on your path, build the highlighted documentation with

```sh
python3 docs/build.py
```

Open `_build/html/index.html` to read it offline. [Documentation guide](docs/README.md)

## AI disclosure

This project was developed with assistance from an LLM.
