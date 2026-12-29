# LeanCode

The Lean code of the verification: the statements, the checkers with their soundness theorems, the
general theorems, and the proof for 11 points. The certificates on which the checkers run are the
files of [Certificates](../Certificates). The folder is the source directory of three Lake
libraries; the module `HE.Statement` is the file `HE/Statement.lean`.

| Path | Files | Lines | Contents |
| --- | ---: | ---: | --- |
| [HE](HE) | 44 | 9,615 | The statements, the local lemma for 11 points, and general theorems that the proof imports. |
| [CAP](CAP) | 27 | 6,579 | Modules of Lukas Liehr's library Lean4CAP: a checker for positive definite matrices of integers, vectors that are stored in one natural number, positive definite polynomials on the sphere, and bounds by triples of points with their checker. |
| [N11](N11) | 564 | 13,379 | The proof for 11 points. A *minimizer* is a configuration of 11 points with the least energy. |

No file uses `native_decide`, `sorry` or an additional axiom. The finite checks are evaluated by
the kernel of Lean: with `decide +kernel`, or by the commands that read the certificates, which
declare a theorem `check … = true` with a proof by reflexivity.
[Showcase_WithProofs.lean](../Showcase_WithProofs.lean) tests during the build that the theorem
depends on the axioms `propext`, `Classical.choice` and `Quot.sound` only
(`#guard_msgs in #print axioms …`).

## The statements

| Module | Contents | Main declarations |
| --- | --- | --- |
| [Statement](HE/Statement.lean) | The energy, the configurations, and the statement of the theorem in terms of coordinates. The file is that of the common library of several cases: it also contains the statements for 12, 13 and 15 points, whose proofs are not part of this repository. | `HE.energy`, `HE.UniqueMinimizer`, `HE.Harmonic11` |
| [Euclidean](HE/Euclidean.lean) | From coordinates and orthogonal matrices to the norm and the isometries of Euclidean space, the language of the showcase files. | `HE.euclidean` |

## The local lemma for 11 points

We do not know a simple formula for the best configuration of 11 points. So these modules start from the
equations which say that the derivative of the energy vanishes.

| Module | Contents | Main declarations |
| --- | --- | --- |
| [ElevenForm](HE/ElevenForm.lean), [ElevenBound](HE/ElevenBound.lean), [ElevenBlock](HE/ElevenBlock.lean) | The expansion of these equations near an approximate solution, and estimates for its parts. | |
| [ElevenLocal](HE/ElevenLocal.lean), [ElevenUnique](HE/ElevenUnique.lean) | At most one solution of the equations is near the approximate one. | `HE.L11.Crt.near`, `HE.L11.Crt.unique` |
| [ElevenData](HE/ElevenData.lean), [ElevenKernel](HE/ElevenKernel.lean), [ElevenSound](HE/ElevenSound.lean), `ElevenChk1` to `ElevenChk3`, [ElevenCrt](HE/ElevenCrt.lean) | The numbers of the approximate solution, and the finite checks with integers. | |
| [ElevenSol](HE/ElevenSol.lean), [ElevenFrame](HE/ElevenFrame.lean), [ElevenEnd](HE/ElevenEnd.lean) | The energy and the coordinates of the solution. | |
| [Eleven](HE/Eleven.lean) | The theorem, if every minimizer is near the approximate solution. | `HE.L11.harmonic11_of` |

## The proof for 11 points

The modules of the library `N11`. The showcase file
[Showcase_WithProofs.lean](../Showcase_WithProofs.lean) imports `N11.Main` and `HE.Euclidean` and
translates `HE.harmonic11` into the language of Euclidean space.

### Minimizers

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Exist](N11/Exist.lean), [Upper](N11/Upper.lean) | A minimizer exists, and its energy is below 28.20895651. | `HE.exists_minimizer`, `HE.N11.Cover.ub` |
| [Critical](N11/Critical.lean) | The derivative of the energy vanishes at a minimizer: the balance equations. | `HE.balance` |
| [TypedRange](N11/TypedRange.lean) | All inner products of a minimizer are below 0.608. | |

### The range of the inner products and the graph

| Module | Contents | Main theorems |
| --- | --- | --- |
| [TypedSum](N11/TypedSum.lean), [TypedForm](N11/TypedForm.lean), [TypedMain](N11/TypedMain.lean) | A bound for the energy by triples of points, for points that are divided into classes. | |
| [TypedKernel](N11/TypedKernel.lean), [TypedSound](N11/TypedSound.lean), [TypedTab](N11/TypedTab.lean) | The checker of this bound, and the proof that it is correct. | |
| [Typed](N11/Typed) | The six certificates. | |
| [TypedEnd](N11/TypedEnd.lean) | All inner products of a minimizer are in $[-0.95,0.42]$, and the graph of the pairs with inner product below $-\frac12$ has few edges. | `HE.N11.Ty.typ` |
| [RootKernel](N11/RootKernel.lean), [RootSound](N11/RootSound.lean), [RootLoad](N11/RootLoad.lean), [Enum](N11/Enum) | The list of all such graphs up to a relabelling of the points. | |
| [Roots](N11/Roots.lean) | Every minimizer lies in one of the boxes that belong to these graphs. A *box* prescribes an interval for every inner product. | `HE.N11.Dag.root_cover` |

### The bound for a box

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Rooted](N11/Rooted.lean), [BoxSum](N11/BoxSum.lean), [FormSum](N11/FormSum.lean) | The lower bound for the energy of the minimizers in a box, in real numbers. | |
| [BoxKernel](N11/BoxKernel.lean), [FormKernel](N11/FormKernel.lean) | The checker of a certificate. It uses natural numbers only. | |
| [BoxRep](N11/BoxRep.lean), [BoxGram](N11/BoxGram.lean), [BoxRoots](N11/BoxRoots.lean), [BoxPoly](N11/BoxPoly.lean), [BoxInv](N11/BoxInv.lean), [BoxTriple](N11/BoxTriple.lean), [BoxPair](N11/BoxPair.lean), [FormRow](N11/FormRow.lean) | The meaning of the numbers in the checker. | |
| [Box](N11/Box.lean), [FormBound](N11/FormBound.lean), [FormCov](N11/FormCov.lean) | If the checker accepts a certificate, then no minimizer lies in its box. | `HE.N11.Box.box_bound`, `HE.N11.Box.form_bound` |
| [BoxLoad](N11/BoxLoad.lean) | The command `box_certs`, which reads the certificates of one file and lets the kernel check them. | |
| [Cert](N11/Cert) | One module for each file of certificates, and the central box. | `HE.N11.Cert.central_near` |

### The covering

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Cover](N11/Cover.lean), [CoverKernel](N11/CoverKernel.lean), [CoverSound](N11/CoverSound.lean), [CoverSrc](N11/CoverSrc.lean), [CoverLoad](N11/CoverLoad.lean) | A box is covered if it is the union of two covered boxes, or if a relabelling takes it to a covered box: the checker, its correctness, and the commands that read the data. | |
| [First](N11/First), [Middle](N11/Middle), [Valley](N11/Valley), [Split](N11/Split) | The four parts of the covering. | |
| [Assemble](N11/Assemble.lean), [Col](N11/Col) | The certificates as boxes of the covering. | |

### The end of the proof

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Near](N11/Near.lean) | The theorem from the covering. | `HE.N11.harmonic11_of_cover` |
| [Final](N11/Final.lean), [Main](N11/Main.lean) | All parts together, and the theorem in the form of the library. | `HE.harmonic11` |

## General modules

The other modules of `HE` were written for the proofs for 12, 13 and 15 points, which use the same
library. The proof for 11 points imports two of them, [Final](HE/Final.lean) in `N11.Cover` and
[FourPointDigits](HE/FourPointDigits.lean) in `N11.TypedSound`; the remaining ones are imports of
these two.

### The four-point bound

| Module | Contents | Main declarations |
| --- | --- | --- |
| [FourPointCore](HE/FourPointCore.lean), [FourPointTotal](HE/FourPointTotal.lean) | The polynomial identity in the six inner products of four points, for every type with addition and multiplication. | `HE.FP.Cert`, `HE.FP.total` |
| [FourPointWedge](HE/FourPointWedge.lean), [FourPointWedgeFast](HE/FourPointWedgeFast.lean) | Parts of a further family of kernels for pairs of pairs. |  |
| [FourPointSum](HE/FourPointSum.lean) | Sums over all choices of four points. |  |
| [FourPointFast](HE/FourPointFast.lean) | The fast evaluation of the identity at one point. |  |
| [FourPointDigits](HE/FourPointDigits.lean), [FourPointOrder](HE/FourPointOrder.lean), [FourPointSlots](HE/FourPointSlots.lean), [FourPointUnique](HE/FourPointUnique.lean) | From the digits of one integer to a bound for all coefficients of a symmetric polynomial. | `HE.FP.nrm_le` |
| [FourPointRel](HE/FourPointRel.lean) | The same formulas read with real numbers, polynomials, integers and bounds. |  |

### From the bound to the configuration

| Module | Contents | Main declarations |
| --- | --- | --- |
| [Penalty](HE/Penalty.lean) | A small penalty puts every inner product close to one of the values, which is the colour of the pair. One of the points has three neighbours of a certain colour. | `HE.cells_sound`, `HE.exists_three` |
| [FrameKernel](HE/FrameKernel.lean), [FrameReal](HE/FrameReal.lean), [FrameCast](HE/FrameCast.lean), [FrameFast](HE/FrameFast.lean), [FrameCands](HE/FrameCands.lean), [FrameList](HE/FrameList.lean), [FrameSound](HE/FrameSound.lean) | The colours of four points determine the colours of all points: the checker and its soundness. | `HE.Frame.found_of` |
| [CloseModel](HE/CloseModel.lean) | A configuration of small energy is close to the best one, after a relabelling. | `HE.close_model` |

### The local theorem

| Module | Contents | Main declarations |
| --- | --- | --- |
| [LocalAlgebra](HE/LocalAlgebra.lean), [LocalApprox](HE/LocalApprox.lean) | Near the best configuration the energy is larger, if a quadratic form is positive definite. | `HE.Local.local_core`, `HE.Local.local_min` |
| [FormKernel](HE/FormKernel.lean), [FormSound](HE/FormSound.lean), [FormCheck](HE/FormCheck.lean) | The check of this quadratic form with integers. |  |
| [Final](HE/Final.lean) | The three parts together. | `HE.unique_of` |

## Lean4CAP

The folder [CAP](CAP) contains unchanged modules of Lukas Liehr's library Lean4CAP: a checker for positive
definite matrices of integers (`CAP.PSD`), vectors that are stored in one natural number (`CAP.Core`), the
positive definiteness of the first Chebyshev polynomials of the second kind on $S^3$
(`CAP.Schema.LP.Gegenbauer4`), bounds by triples of points (`CAP.Schema.ThreePoint.Triples`), and a checker
for such bounds (`CAP.Wsos`).

## Differences from the development repository

The modules were developed in a repository that contains the proofs for 11, 12, 13 and 15 points with
one common library. The folders `HE` and `CAP` contain the files of that library which the proof for
11 points imports, without changes. The folder `N11` contains the modules of the proof for 11 points.
They are unchanged with one exception: a module that reads a certificate names its file by a path from the
root of the repository, and these paths now begin with `Certificates/`, the place of the folder in this
repository.
