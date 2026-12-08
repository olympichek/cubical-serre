# Cubical Serre

This library proves Serre’s nonvanishing theorem for spheres in Cubical Agda. For each prime $p$, the attaching map of the top cell of $\mathbb{CP}^p$ gives a nonidentity class in $\pi_{2p}(S^2)$ via the Hopf fibration. For every sphere $S^N$ with $N\ge2$, no bound $B$ makes all the groups $\pi_k(S^N)$ with $k>B$ trivial. [Documentation](https://olympichek.github.io/cubical-serre/)

- [`serreNonvanishing`](https://olympichek.github.io/cubical-serre/Serre.html#serreNonvanishing) proves that for every natural number $N$ there exists $k>N$ with a nonidentity class in $\pi_k(S^2)$.
- [`S²-not-truncated`](https://olympichek.github.io/cubical-serre/Serre.html#S²-not-truncated) deduces that $S^2$ has no finite h-level.
- [`sphereGroupsUnbounded`](https://olympichek.github.io/cubical-serre/Serre.html#sphereGroupsUnbounded) proves for every $N\ge2$ and every bound $B$ that the groups $\pi_k(S^N)$ with $k>B$ are not all trivial.
- [`Sⁿ-not-truncated`](https://olympichek.github.io/cubical-serre/Serre.html#Sⁿ-not-truncated) deduces that no sphere $S^N$ with $N\ge2$ has a finite h-level.

## How the proof works

1. Construct a map $g:\mathbb{CP}^{p-1}\to\Omega S^3$ whose restriction to the bottom sphere has nonzero degree modulo $p$. At each cell, a projective power map lets us cancel the attaching map while keeping that degree nonzero. [Induction over the projective cells](src/Stages.lagda.md)
2. Show that $g$ cannot extend to $\mathbb{CP}^p$. An extension would pull a degree-two class with zero *p*th cup power back to a class with nonzero *p*th cup power. [Loop-space calculation](src/LoopCup.lagda.md) · [Projective-space calculation](src/ProjectiveCup.lagda.md)
3. Restrict $g$ to the last attaching sphere $S^{2p-1}$. A nullhomotopy would give precisely the forbidden extension, so this restriction yields a nonidentity class in $\pi_{2p}(S^3)$. The Hopf fibration carries it to $\pi_{2p}(S^2)$. [The attaching class](src/Obstruction.lagda.md) · [Nonvanishing in prime-indexed degrees](src/PrimeClass.lagda.md)

## Spheres of every dimension

For $S^N$ the prime is chosen after assuming a bound $B$ on the nontrivial homotopy groups.

1. Find a class $b$ of even degree $2j$ on $\Omega S^N$ with coefficients in $\mathbb F_p$, with $b^p=0$, that is nonzero on a map $S^{2j}\to\Omega S^N$. For odd $N$ it has degree $N-1$ and is detected by the suspension map. For even $N$ it has degree $2(N-1)$ and is detected, for odd $p$, by a commutator of two suspension maps. [Odd spheres](src/OddSphere.lagda.md) · [Even spheres](src/EvenSphere.lagda.md)
2. Start from $\mathbb{CP}^j\to S^{2j}\to\Omega S^N$, collapsing all but the top cell. The power-map step extends this map while keeping $b$ nonzero, up to the first cell where its coefficient could vanish modulo $p$. For $p>B+2$ the remaining attaching maps are null by the assumed bound. [Induction over the cells](src/Tower.lagda.md)
3. On $\mathbb{CP}^{pj}$ the class pulls back to a nonzero class, whose *p*th cup power is nonzero. This contradicts $b^p=0$. [The assembled argument](src/Spheres.lagda.md)

## Typechecking and documentation

Use [Agda 2.9.0](https://github.com/agda/agda/releases/tag/v2.9.0) and [Cubical revision `c37782b`](https://github.com/agda/cubical/tree/c37782bb4e382dc41035e0970409a0c17b55e6ce). [Register the Cubical checkout’s `cubical.agda-lib` with Agda](https://agda.readthedocs.io/en/latest/tools/package-system.html#installing-libraries). Import `Serre` to use the definitions. To check the library from the repository root, run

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
