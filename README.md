# An Infinite Family of Counterexamples to the Planar Gaussian Mixture Mode Conjecture

**David Tarkenton** · Revised December 15, 2026

[Read the paper (PDF, 16 pages)](paper.pdf) · [LaTeX source](paper.tex) · [Zenodo](https://zenodo.org/records/25646920) · [Lean statements](Challenge.lean) · [Proofs](Main.lean) · [Verification](VERIFICATION.md)

Preprint DOI [10.5281/zenodo.25646920](https://doi.org/10.5281/zenodo.25646920)

How many peaks can a mixture of $k$ planar Gaussians have? The conjectured maximum was $B(k)=k(k+1)/2$. The paper gives counterexamples for every $k\ge 3$. Put $m=\lfloor k/3\rfloor$. There is an equally weighted mixture with positive definite covariances and at least

$$\binom{k+1}{2}+\left\lfloor\frac{3m^2}{2}\right\rfloor$$

distinct strict local maxima. The ratio of this lower bound to $B(k)$ tends to $4/3$ as $k$ grows. A separate pentagram construction improves the lower bound from 16 to 20 at $k=5$.

**Verification scope.** Lean verifies slab lifting, the family $k=3m$, and the five-component pentagram. Theorem 1.6 extends the bound to every $k\ge3$ by an analytical argument in Section 5. The extension and its four-component example are outside the three Lean targets.

| Components | Conjectured count | Lower bound | Source of the bound |
|---:|---:|---:|---|
| 3 | 6 | 7 | Theorem 1.3 · Lean |
| 4 | 10 | 11 | Section 5.1 · analytical |
| 5 | 15 | 20 | Theorem 1.4 · Lean |
| 6 | 21 | 27 | Theorem 1.3 · Lean |
| 7 | 28 | 34 | Theorem 1.6 · analytical |
| 8 | 36 | 42 | Theorem 1.6 · analytical |
| 9 | 45 | 58 | Theorem 1.3 · Lean |
| 10 | 55 | 68 | Theorem 1.6 · analytical |
| 11 | 66 | 79 | Theorem 1.6 · analytical |
| 12 | 78 | 102 | Theorem 1.3 · Lean |
| 15 | 120 | 157 | Theorem 1.3 · Lean |
| 30 | 465 | 615 | Theorem 1.3 · Lean |

## How the extension works

Start with the perturbed arrangement in Section 3.5, before lifting the slabs to Gaussian components. If $s$ lines have $N$ certified discs, adding a sufficiently distant nonparallel line preserves those discs and adds $s$ new ones. Each new crossing contributes one. The excess $N-\binom{s}{2}$ stays constant. After adding zero, one or two lines, apply Theorem 1.2 once. For four components, the construction has seven discs and gains four modes from lifting.

## Statements to inspect

Start with [Challenge.lean](Challenge.lean). It imports only Mathlib.
`Covariance2D` encodes a symmetric matrix with positive first leading minor
and positive determinant. The formula for `gaussian2D` includes its normalizing
factor. Each component has weight $1/k$. An injection of a finite index set
into the plane certifies distinct points, each strictly higher than all other
points in some open disc around it. This definition requires no Hessian test.

[Main.lean](Main.lean) proves the three statements selected by [Comparator](comparator.json).

1. **Theorem 1.2, `slab_lifting_theorem`.** A slab is a Gaussian profile in the
   signed distance to a line. Take $k>0$ slabs with pairwise nonparallel normals.
   Suppose there are $m$ closed discs of positive radius whose centre distances
   strictly exceed the sums of their radii. On each disc the sum of the slabs
   must be strongly concave with a positive constant, and every boundary value
   must be below the centre value. There is then a genuine $k$-component
   mixture with at least $m+k$ modes. The case of zero discs is allowed.
   See [GmmSlabFoundation](Lemmas/GmmSlabFoundation.lean).
2. **Theorem 1.3, `gmm_modes_2d_two_thirds`.** For every $m\ge1$ there is
   an equal-weight mixture with $3m$ components and at least
   $\binom{3m+1}{2}+\lfloor 3m^2/2\rfloor$ strict modes. Start with three families of parallel ridges. At selected
   triangle centres three ridge gradients cancel because the residuals are equal
   and the normals sum to zero. Other ridges can move the maximum. The proof
   controls their derivatives so each selected region retains a peak.
   A small rotation separates the parallel directions. The construction
   counts $3m^2$ crossings, $\lfloor3m^2/2\rfloor$ triangle regions and
   $3\binom{m}{2}$ further regions from pairs in the same family. Lifting
   adds $3m$ more. See [DoubleTriangleAssembly](Lemmas/DoubleTriangleAssembly.lean).
3. **Theorem 1.4, `gmm_modes_2d_pentagram_20`.** Five slabs give 15 disjoint
   certified discs. The lifting theorem adds five modes. See
   [Pentagram](Lemmas/Pentagram.lean).

## Scope and sources

These are existential lower bounds. Covariances can differ. The results
give no exact maximum, upper bound or general higher-dimensional formula.
Equal weights are allowed in the unrestricted positive-weight problem.

[Améndola, Engström and Haase](https://arxiv.org/abs/1702.05066v3) record the conjecture attributed to Sturmfels and give a line construction attaining the planar benchmark. [Kabata, Matsumoto and Okuno](https://arxiv.org/abs/2608.01776v2) previously proved the seven-mode example at $k=3$. [Pang](https://arxiv.org/abs/2612.22240v1) obtains the binomial lower bound in arbitrary dimension using diagonal covariances. In the plane that bound is $B(k)$. These comparisons do not establish priority.

## Build the manuscript and check the examples

Run from the repository root with Python 3.9+ and a TeX Live installation including TikZ, AMS packages, booktabs, fancyhdr, geometry and hyperref.

```sh
python3 checks/verify.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The [rational checks](checks/verify.py) use the Python standard library. They read the 15 centres directly from Table 2 in the LaTeX source, check the four-component scalar bounds and test counting identities for $1$ through $100$. Section 5 gives the general proof.

## Reproduce the three Lean checks

Use the pinned toolchain on Linux with the Lean checker executables on PATH
and Bubblewrap available for Comparator. From the repository root run

```sh
lake exe cache get
lake build
lake comparator --paranoid
```

The three deliberate `sorry` bodies in Challenge are expected. The solution
and its supporting modules have none. Each proved theorem uses only
`propext`, `Classical.choice` and `Quot.sound`. Local replay passed with
NanoDa, Lean paranoid, lean4lean, con-leche, con-ron and Lean default.
See [verification](VERIFICATION.md) for the local results.

## Production and review

David Tarkenton is the sole human author and responsible maintainer.
Hermes Agent and Proof Finder carried out substantial mathematical exploration,
proof generation and manuscript drafting. FIN performed an automated review of
an earlier version. Codex prepared the module port, selected the proof dependencies,
checked the statements and prior literature, revised the manuscript and ran the
original local checks. ChatGPT proposed the distant-line proof and the
four-component example. Codex prepared the revised LaTeX manuscript and
rational checks. No independent human peer review is claimed. See
[formalization.yaml](formalization.yaml) for attribution, sources and scope.

The [Apache-2.0 license](LICENSE) covers the Lean project. It does not extend
to the manuscript ([PDF](paper.pdf) or [LaTeX source](paper.tex)).

See [manuscript terms](LICENSE-paper.md) for the preprint. The code license is unchanged.
