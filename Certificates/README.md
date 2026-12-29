# Certificates

The certificates for 11 points, in the form in which Lean reads them. Lean does not trust these files: a wrong
file leads to an error in the compilation, not to a wrong theorem.

| Files | Contents |
| --- | --- |
| `first/*.bin`, `middle/*.bin`, `valley/*.bin`, `split/*.bin` | The certificates of the 16,990 boxes, at most 40 in each file. A certificate proves that no minimizer lies in its box. These files are not in the repository but in the archives of the release `certificates`. |
| [central.bin](central.bin) | The certificate of the box around the best configuration. |
| [coverings](coverings) | The four parts of the covering: the boxes (`.words`), the steps that join two boxes or relabel the points (`.code`), and the relabellings (`.perms`). |
| [enumeration](enumeration) | The graphs on 1 to 10 points (`T1.bin` to `T10.bin`), the list of the roots (`R.bin`, `rs.bin`), and the relabellings that take every larger graph to one of the list (`P1` to `P10`). |
| [ARCHIVES.sha256](ARCHIVES.sha256), [MANIFEST.sha256](MANIFEST.sha256) | The SHA-256 of the archives, and of all files that Lean reads. |
| [unpack.py](unpack.py) | The program that fetches, checks and unpacks the archives. |

## Unpacking

From the root of the repository:

```sh
python3 Certificates/unpack.py
```

The program downloads the 19 archives of the release (3.0 GB) with the GitHub command line program `gh` (sign in once
with `gh auth login`) into the folder `archives`. Without `gh`, download the files of the release in a
browser and put them into this folder, or into another folder that is then named with `--from FOLDER`. The
program unpacks an archive only if its SHA-256 is that of the list, and compares all unpacked files
(3.8 GB) with `MANIFEST.sha256`. It needs Python 3.6 or later. The archives can be deleted afterwards.

## Format

A file with certificates begins with their number (4 bytes). Every certificate consists of 23 natural numbers;
each of them is stored as its length in bytes (4 bytes) and its bytes, the lowest byte first. The first 18
numbers are the fields of the structure `HE.N11.Box.Cert` in
[N11/BoxKernel.lean](../LeanCode/N11/BoxKernel.lean), which describes their meaning, the next one is the bound
for the energy, and the last four are the fields of the structure `GForm` in
[N11/FormKernel.lean](../LeanCode/N11/FormKernel.lean). The command `box_certs` of
[N11/BoxLoad.lean](../LeanCode/N11/BoxLoad.lean) reads such a file, and the kernel of Lean checks every
certificate. The file `middle/063.bin` contains three
certificates more than the proof uses.

## The computer-assisted proof

Lukas Liehr solved the problem for 11 points with a computer-assisted proof in the repository
[HarmonicEnergy](https://github.com/lukasliehr/HarmonicEnergy). The formalization follows the plan
of that proof, with new certificates. Section 8 of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf) compares
the two proofs.
