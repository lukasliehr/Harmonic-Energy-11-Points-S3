# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the arguments between the finite checks, the statements that the finite checks establish, and the names of the Lean theorems. |

The text covers the case of 11 points from the beginning to the end.

* Section 1 states the theorem, which is the statement of [Showcase.lean](../Showcase.lean), gives the
  approximate coordinates of the configuration, and describes the structure of the proof.
  Lean file: `HE/Statement`.
* Section 2 shows that a minimizer exists, bounds its energy from above, derives the balance equations, and
  bounds the inner products with a polynomial of degree three.
  Lean files: `N11/Exist`, `N11/Upper`, `N11/Critical`, `N11/TypedRange`.
* Section 3 proves a bound for points that are divided into classes, shows how one evaluation at a point with
  integer coordinates verifies it, and applies it in six cases. The result is the range of the inner products
  and the properties of the graph of the pairs with inner product below $-1/2$.
  Lean files: `N11/TypedForm`, `N11/TypedSum`, `N11/TypedKernel`, `N11/TypedSound`, `N11/TypedMain`,
  `N11/TypedTab`, `N11/TypedEnd`, and the folder `N11/Typed`.
* Section 4 shows that every such graph fits to one of the roots, a finite list of boxes.
  Lean files: `N11/RootKernel`, `N11/RootSound`, `N11/Roots`, and the folder `N11/Enum`.
* Section 5 proves the lower bound for the energy of the minimizers in a box and describes the certificates and
  what the kernel computes. Lean files: `N11/Rooted`, `N11/BoxSum`, `N11/BoxKernel`, `N11/BoxRep`, `N11/BoxGram`,
  `N11/BoxRoots`, `N11/BoxPoly`, `N11/BoxInv`, `N11/BoxTriple`, `N11/BoxPair`, `N11/Box`, `N11/FormKernel`,
  `N11/FormSum`, `N11/FormRow`, `N11/FormBound`, `N11/FormCov`.
* Section 6 covers the boxes of all roots with boxes that have certificates, and with one central box.
  Lean files: `N11/Cover`, `N11/CoverKernel`, `N11/CoverSound`, `N11/CoverSrc`, and the folders `N11/First`,
  `N11/Middle`, `N11/Valley`, `N11/Split` and `N11/Cert`.
* Section 7 shows that the balance equations have only one solution in the central box, and completes the proof.
  Lean files: `N11/Cert/CentralCov`, `N11/Near`, `HE/Eleven` and the files `HE/Eleven…`.
* Section 8 compares the proof with the original proof of Lukas Liehr, and contains the references.

The files `HE/…` and `N11/…` are in the folder [LeanCode](../LeanCode/README.md).
To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
