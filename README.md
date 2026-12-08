# Cubical Serre

This library proves Serre’s nonvanishing theorem for spheres in Cubical Agda. For every sphere $S^N$ with $N\ge2$ and every bound $B$, some group $\pi_k(S^N)$ with $k>B$ contains a nonidentity class, and the proof computes such a degree $k$. For each prime $p$, the attaching map of the top cell of $\mathbb{CP}^p$ also gives a nonidentity class in $\pi_{2p}(S^2)$ via the Hopf fibration. [Documentation](https://olympichek.github.io/cubical-serre/)

## Results

All results are stated in [`Serre`](src/Serre.lagda.md).

### Nonvanishing for every sphere

[`sphereNonvanishing`](https://olympichek.github.io/cubical-serre/Serre.html#sphereNonvanishing) proves for every $N\ge2$ and every bound $B$ that there exists $k>B$ with a nonidentity class in $\pi_k(S^N)$. Its proof [`sphereNonvanishingDegree`](https://olympichek.github.io/cubical-serre/Serre.html#sphereNonvanishingDegree) computes the degree $k$; only the class is propositionally truncated. Choose a prime $p>B+2$.

1. Find a class $b$ of even degree $2j$ on $\Omega S^N$ with coefficients in $\mathbb F_p$, with $b^p=0$, that is nonzero on a map $S^{2j}\to\Omega S^N$. For odd $N$ it has degree $N-1$ and is detected by the suspension map. For even $N$ it has degree $2(N-1)$ and is detected, for odd $p$, by a commutator of two suspension maps. [Odd spheres](src/OddSphere.lagda.md) · [Even spheres](src/EvenSphere.lagda.md)
2. Start from $\mathbb{CP}^j\to S^{2j}\to\Omega S^N$, collapsing all but the top cell. The power-map step extends this map while keeping $b$ nonzero, up to the first cell where its coefficient could vanish modulo $p$. The remaining cells up to $\mathbb{CP}^{pj}$ have attaching maps in degrees $B<k\le U$ for an explicit bound $U$. If all these groups $\pi_k(S^N)$ were trivial, the attaching maps would be null. [Induction over the cells](src/Tower.lagda.md)
3. On $\mathbb{CP}^{pj}$ the class would pull back to a nonzero class, whose *p*th cup power is nonzero. This contradicts $b^p=0$, so the groups with $B<k\le U$ are not all trivial. [Projective stages from a loop class](src/Spheres.lagda.md)
4. By the Serre finiteness theorem in the Cubical library, each $\pi_k(S^N)$ is finitely presented, so it is either trivial or contains a nonidentity class. A search through $B<k\le U$ finds a nontrivial group. [Finitely presented groups](src/GroupDichotomy.lagda.md) · [Homotopy groups of spheres](src/SphereGroups.lagda.md) · [Finite search](src/FiniteSearch.lagda.md)

### Nonvanishing for S²

[`serreNonvanishing`](https://olympichek.github.io/cubical-serre/Serre.html#serreNonvanishing) is the case $N=2$, transported to the higher inductive type `S²`. [`primeNonvanishing`](https://olympichek.github.io/cubical-serre/Serre.html#primeNonvanishing) names the degree: for every prime $p$ there is a nonidentity class in $\pi_{2p}(S^2)$. It is the case $N=3$ of the construction above, using only the cells below the prime.

1. Construct a map $g:\mathbb{CP}^{p-1}\to\Omega S^3$ whose restriction to the bottom sphere has nonzero degree modulo $p$. At each cell, a projective power map lets us cancel the attaching map while keeping that degree nonzero. [Induction over the projective cells](src/Tower.lagda.md)
2. Show that $g$ cannot extend to $\mathbb{CP}^p$. An extension would pull a degree-two class with zero *p*th cup power back to a class with nonzero *p*th cup power. [Loop-space calculation](src/OddSphere.lagda.md) · [Projective-space calculation](src/ProjectivePower.lagda.md)
3. Restrict $g$ to the last attaching sphere $S^{2p-1}$. A nullhomotopy would give precisely the forbidden extension, so this restriction yields a nonidentity class in $\pi_{2p}(S^3)$. The Hopf fibration carries it to $\pi_{2p}(S^2)$. [The attaching class](src/Obstruction.lagda.md) · [The Hopf fibration](src/Hopf.lagda.md)

### Unbounded homotopy of Sᴺ

[`sphereGroupsUnbounded`](https://olympichek.github.io/cubical-serre/Serre.html#sphereGroupsUnbounded) states the negative form: for every $N\ge2$ and every bound $B$, the groups $\pi_k(S^N)$ with $k>B$ are not all trivial. It follows from `sphereNonvanishingDegree`.

### Sᴺ has no finite h-level

If $S^N$ had h-level $h$, then $\pi_k(S^N)$ would be trivial for every $k\ge h$. For $N=2$, [`S²-not-truncated`](https://olympichek.github.io/cubical-serre/Serre.html#S²-not-truncated) derives a contradiction from [`serreNonvanishing`](https://olympichek.github.io/cubical-serre/Serre.html#serreNonvanishing). For all $N\ge2$, [`Sⁿ-not-truncated`](https://olympichek.github.io/cubical-serre/Serre.html#Sⁿ-not-truncated) derives one from [`sphereGroupsUnbounded`](https://olympichek.github.io/cubical-serre/Serre.html#sphereGroupsUnbounded).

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
