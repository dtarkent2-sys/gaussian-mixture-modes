# Triple Concurrence and the Failure of the Planar Gaussian Mixture Mode Conjecture

**David Tarkenton** · December 2026

**[Read the paper (PDF, 16 pages)](paper.pdf)** · [Lean statements](Challenge.lean) · [Proofs](Main.lean)

Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` · [Code license (Apache-2.0)](LICENSE)

How many distinct peaks can a mixture of Gaussian densities have? In the plane,
the conjectured maximum for $k$ components was $k(k+1)/2$. Here is a family
of counterexamples. For every positive integer $m$, there is an equally weighted
mixture of $3m$ planar Gaussians with at least

$$\binom{3m+1}{2}+\left\lfloor\frac{3m^2}{2}\right\rfloor$$

distinct strict local maxima. The ratio of this bound to the conjectured count
tends to $4/3$. A separate construction gives at least 20 peaks from five components.

| Components | Conjectured count | Guaranteed modes | Construction |
|---:|---:|---:|---|
| 3 | 6 | 7 | Three directions |
| 5 | 15 | 20 | Pentagram |
| 6 | 21 | 27 | Three directions |
| 9 | 45 | 58 | Three directions |
| 15 | 120 | 157 | Three directions |
| 30 | 465 | 615 | Three directions |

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
2. **Theorem 1.3, `gmm_modes_2d_two_thirds`.** For every $m\ge1$ the lower
   bound above holds. Start with three families of parallel ridges. At selected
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
Since the extra term is positive for every $m\ge1$, the examples disprove
the proposed planar maximum at those component counts. This last inference
(Corollary 1.5), the asymptotic ratio and the historical discussion are outside
the three formal declarations.

[Améndola, Engström and Haase](https://arxiv.org/abs/1702.05066v3),
Conjecture 5, record the conjecture attributed to Sturmfels. Their Theorem 6
gives a line-arrangement lower bound that equals the conjectured count in
the plane. [Kabata, Matsumoto and Okuno](https://arxiv.org/abs/2608.01776v2),
Theorem 1, previously gave an explicit seven-mode example for three
components. Our three-component instance recovers their numerical bound.
The principal additional results are the infinite family and the five-component
construction. The proofs here do not assume either paper. No prior Lean
formalization of these three results was identified in the limited registry
search. Mathematical priority remains unestablished.

## Reproduce the checks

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
local checks. No independent human peer review is claimed. See
[formalization.yaml](formalization.yaml) for attribution, sources and scope.

The [Apache-2.0 license](LICENSE) covers the Lean project. It does not extend
to the [manuscript](paper.pdf).
