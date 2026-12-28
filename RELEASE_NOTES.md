# Hitting times and sharp thresholds for partite and ordinary designs

## Palomar preparation · Lean 4.37.1 · unreleased

This branch carries the two design theorems and their limiting laws forward from [version 0.1.0](https://github.com/mmsimkin/design-thresholds/tree/dccb2dd7f1af21475c385099757abf8ca9fa4429). It preserves the manuscript, its absence of a byline and the existing licenses and third-party notices.

- [Challenge](Challenge.lean) states eight results with Mathlib alone. [Solution](Solution.lean) proves them from the original development. The partite case includes Latin squares. Kang, Kim, Lee and Methuku established the ordinary result first.
- [Metadata](formalization.yaml) records the joint source-based comparison, mathematical sources, adapted formalizations, AI involvement and human project direction.
- The port uses Lean modules, Mathlib v4.37.1 and its pinned dependencies. The [input records](docs/EXTERNAL_INPUTS.md) document the compatibility changes and upstream credits.
- The [verification guide](docs/VERIFICATION.md) covers the audit, all eight comparisons, separate kernel checks and the GitHub preflight. The original Lean license extends to the new Challenge and Solution. The local export helper also carries the Apache-2.0 identifier.

## Version 0.1.0 · Lean 4.28.0

Fix integers $q > r \ge 1$ and $\lambda \ge 1$. Take $q$ parts of size $n$. Expose the transversal $q$-blocks in a uniformly random order. With probability tending to one, the first prefix covering every transversal $r$-face at least $\lambda$ times already contains a set of distinct blocks covering each such face exactly $\lambda$ times.

For independent blocks the partite threshold is asymptotic to $\frac{r \log(n)}{n^{q-r}}$. In the ordinary model, with $n$ vertices and all $q$-sets available, the leading coefficient is $r \cdot (q-r)!$ along admissible orders. Both models admit a Poisson limit for deficient faces and an explicit critical-window law for designs.

This initial release includes the full manuscript, both appendices, the pinned Lean development and the axiom audit. The partite conclusions include Latin squares and higher-dimensional permutations. Appendix A constructs the physical template using bounded coloured absorbers and a dyadic graph tower. Appendix B obtains a uniform order by sorting finite arrival bands with a random tie-breaker and proves the window laws.

[Full paper (PDF)](paper/design-threshold-sharp.pdf) · [LaTeX](paper/design-threshold-sharp.tex) · [Bibliography](paper/references.bib) · [Proof map](docs/PAPER_MAP.md) · [External inputs](docs/EXTERNAL_INPUTS.md)

## Priority and related work

Dong Yeap Kang, Jaehoon Kim, Hyunwoo Lee and Abhishek Methuku first proved the general hitting-time theorem for ordinary (non-partite) designs, together with the sharp threshold and critical-window law. While the results here were obtained independently, no priority is claimed here for any result in the ordinary case.

See [*Hitting times for designs in random hypergraphs*](https://github.com/methuku-git-hub/ordinary-designs-lean) ([Palomar 196, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000196&version=1)) and the same authors’ [*Hitting times for resolvable designs in random hypergraphs*](https://github.com/methuku-git-hub/resolvable-designs-lean) ([Palomar 197, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000197&version=1)). In a resolvable design the blocks split into classes, each covering every vertex once. In a transversal design each block takes one vertex from each prescribed part.

## Verification

| Result | Lean declaration in `DesignThresholds` |
| --- | --- |
| Sharp thresholds | [`main_theorem : MainTarget`](DesignThresholds/MainTheorem.lean) |
| Hitting times | [`Process.hitting_theorem : Process.HittingTarget`](DesignThresholds/HittingTheorem.lean) |
| Critical-window probabilities | [`Process.partite_sharp_window` and `Process.ordinary_sharp_window`](DesignThresholds/HittingTheorem.lean) |
| Poisson count laws | [`Process.partite_deficient_count` and `Process.ordinary_deficient_count`](DesignThresholds/WindowCounts.lean) |
| Fixed success levels | [`partite_threshold_level` and `ordinary_threshold_level`](DesignThresholds/Quantile.lean) |

The [build instructions](README.md) cover the proof and paper. The formal audit covers 608 project modules and 242 vendored refined-absorption modules, with only `propext`, `Classical.choice` and `Quot.sound` permitted. The [input inventory](docs/EXTERNAL_INPUTS.md) identifies the mathematical sources, upstream formalizers, ports and licenses.

## Licenses

- **Lean development.** The original Lean code in `DesignThresholds/`, `DesignThresholds.lean` and `Audit.lean` is licensed under the [Apache License, Version 2.0](LICENSE).
- **Manuscript.** The [PDF](paper/design-threshold-sharp.pdf), [LaTeX source](paper/design-threshold-sharp.tex) and [bibliography](paper/references.bib) are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). The [full license text](paper/LICENSE) is included with the manuscript.

Third-party material retains its original licenses, credits and notices. The [refined-absorption sources](vendor/refined-absorption/PROVENANCE.md) retain their [upstream license](vendor/refined-absorption/LICENSE). The [cslib-frontier ports](vendor/cslib-frontier/PROVENANCE.md) in `DesignThresholds/GabberGalil/` (`DFT.lean`, `Energy.lean` and `Fourier.lean`) retain their [upstream license](vendor/cslib-frontier/LICENSE) and [NOTICE](vendor/cslib-frontier/NOTICE).

## Acknowledgments

This project was initiated and directed by Michael Simkin, who specified the mathematical objectives and guided the investigation through mathematical discussion and exploration of related results.

The mathematical arguments presented here were developed by AI (Specifically, chatGPT Astra 6.3 running on Pro mode, with formalization completed in Ultra mode). AI tools generated the manuscript and produced the Lean formalization.

The manuscript has no author byline. Lean verifies the formal declarations. The correspondence between the formal statements and their intended mathematical meaning, as well as the informal exposition, remains subject to human review.

Michael Simkin is affiliated with the Einstein Institute of Mathematics and the Rachel and Selim Benin School of Computer Science and Engineering at the Hebrew University of Jerusalem, Israel.

Michael Simkin’s research is supported by the Israel Science Foundation (ISF), Beresheet grant 4287/26.
