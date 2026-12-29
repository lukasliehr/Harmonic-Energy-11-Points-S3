# The minimal harmonic energy of 11 points on S³

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution to the minimization problem of the harmonic energy of
$N=11$ points on the sphere $S^3$. The main theorem says that the harmonic energy has a unique
minimizer, gives the coordinates of the minimizer up to $10^{-11}$, and says that the minimal
energy is $28.208956505018\ldots$

![The minimizer for 11 points on the three-sphere in stereographic projection: five points on a sphere and three pairs of points on three rays, one point of each pair inside and one outside the sphere. Lines join the pairs of nearest points. The picture turns about a vertical axis.](Visualization/five-points-three-pairs.svg)

## Preliminaries

The *harmonic energy* of a configuration $Y=(y_1,\ldots,y_{11})$ of eleven distinct points on the
unit sphere $S^3\subset\mathbb{R}^4$ is

```math
E(Y)=\sum_{1\le i\lt j\le 11}\frac{1}{\lVert y_i-y_j\rVert^{2}}.
```

It is the electrostatic energy of unit charges at the points of $Y$: the potential of a point
charge in $\mathbb{R}^4$ is proportional to $1/r^2$.

We do not know a simple formula for the coordinates of the minimizer. In what follows, let
$X_0=(x_0,\ldots,x_{10})$ be the family of the eleven points of the following table, which gives
these coordinates rounded to twelve decimal places:

| Points | First coordinate | Second coordinate | Third coordinate | Fourth coordinate |
| --- | ---: | ---: | ---: | ---: |
| $x_0$ | 1 | 0 | 0 | 0 |
| $x_1$ | 0.204454030967 | −0.572648350007 | −0.793896981009 | 0 |
| $x_2$ | 0.037534199607 | 0.999295343660 | 0 | 0 |
| $x_3$ | 0.329635517510 | 0.162161623544 | 0.930077434112 | 0 |
| $x_4$ | −0.802319025204 | −0.018255183326 | −0.596616233502 | 0 |
| $x_5,\ x_6$ | 0.036946433900 | −0.755382624726 | 0.262788742166 | ±0.599144496991 |
| $x_7,\ x_8$ | 0.222436360676 | 0.291555630657 | −0.457910355427 | ±0.809836703338 |
| $x_9,\ x_{10}$ | −0.639541758191 | 0.181824347166 | 0.425355742370 | ±0.614002230240 |

The first five points lie on the great sphere on which the fourth coordinate is zero, and the
other six form three pairs of mirror images with respect to it.

## Formalized theorem

**Theorem.** There is a configuration $X$ of 11 distinct points on $S^3$ with the following
properties:

1. Every configuration $Y$ of 11 distinct points on $S^3$ satisfies $E(Y)\ge E(X)$, with equality
   if and only if $Y$ arises from $X$ by an orthogonal transformation and a relabelling of the
   points.
2. Every coordinate of $X$ differs from the corresponding coordinate of $X_0$ by at most $10^{-11}$.
3. The derivative of the energy vanishes at $X$ in all directions tangent to the sphere.
4. The minimal energy is $E(X)=28.208956505018\ldots$

`minimal_energy_11_points` is the Lean formulation of this theorem. The following declaration
is from [Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `energy` is the harmonic energy $E$, `X₀` is the family $X_0$ of the
table, and `IsCritical X` is the third property. That the mirror symmetry of the minimizer is exact
is not a part of the statement: it gives the coordinates up to $10^{-11}$.

```lean
theorem minimal_energy_11_points :
    ∃ X : Fin 11 → Point,
      IsUniqueMinimizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      IsCritical X ∧
      28.2089565050185 < energy X ∧ energy X < 28.2089565050187
```

<table><tr><td>

**Dependencies:** The proof of `minimal_energy_11_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`.

</td></tr></table>

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/HE/Statement.lean](LeanCode/HE/Statement.lean): the theorem in the coordinates of
  the proof, `HE.Harmonic11`.
- [LeanCode/N11/Roots.lean](LeanCode/N11/Roots.lean): the case distinction. Every minimizer lies in
  one of finitely many boxes, which prescribe an interval for every inner product,
  `HE.N11.Dag.root_cover`.
- [LeanCode/N11/FormBound.lean](LeanCode/N11/FormBound.lean): the lower bound for the energy in a
  box, `HE.N11.Box.form_bound`.
- [LeanCode/N11/BoxLoad.lean](LeanCode/N11/BoxLoad.lean): the command `box_certs`, which reads the
  certificates of one file of [Certificates](Certificates) and lets the kernel check them.
- [LeanCode/HE/Eleven.lean](LeanCode/HE/Eleven.lean): uniqueness near the minimizer,
  `HE.L11.harmonic11_of`.
- [LeanCode/N11/Main.lean](LeanCode/N11/Main.lean): the theorem `HE.harmonic11 : HE.Harmonic11`.
  [LeanCode/HE/Euclidean.lean](LeanCode/HE/Euclidean.lean) translates it into the statement of the
  showcase file.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [Certificates](Certificates) | The certificates, which Lean reads from this folder: binary files with exact data for the covering and for the central box, the SHA-256 of all files, and the program that fetches the certificates of the 16,990 boxes, which are in the release `certificates`. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the arguments between the finite checks, the statements that the finite checks establish, and the names of the Lean theorems. |
| [LeanCode](LeanCode) | The Lean code of the verification: statements, checkers, soundness theorems, the general theorems of the proof, and the 564 modules of the proof for 11 points. |
| [Visualization](Visualization) | The animation above, an SVG file of 54 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To compile the library, the certificates and both
showcase files, run

```sh
python3 Certificates/unpack.py
lake exe cache get
LEAN_NUM_THREADS=2 lake build --log-level=warning
```

The first command fetches the certificates of the boxes from the release `certificates` of this
repository, 3.0 GB of archives that unpack to 3.8 GB;
[Certificates/README.md](Certificates/README.md) describes it. `Showcase.lean` produces one expected
`sorry` warning. `LEAN_NUM_THREADS` is the number of modules compiled at a time. A complete build
compiles the 637 modules of this repository on top of Mathlib. In the development repository
the build of these modules took 36 minutes with ten threads (5.3 hours of processor time), without
the download of Mathlib; ten threads used about 18 GB of memory, and the largest single process
8.4 GB.
