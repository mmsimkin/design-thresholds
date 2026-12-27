# Hitting times and sharp thresholds for partite and ordinary designs

Fix integers $q > r \ge 1$ and $\lambda \ge 1$. Take $q$ parts of size $n$. Expose the transversal $q$-blocks in a uniformly random order. With probability tending to one, the first prefix covering every transversal $r$-face at least $\lambda$ times already contains a set of distinct blocks covering each such face exactly $\lambda$ times.

For independent blocks the partite threshold is asymptotic to $\frac{r \log(n)}{n^{q-r}}$. In the ordinary model, with $n$ vertices and all $q$-sets available, the leading coefficient is $r \cdot (q-r)!$ along admissible orders. Both models admit a Poisson limit for deficient faces and an explicit critical-window law for designs.

Both the ordinary and partite results are fully formalized in Lean 4. The repository includes the complete formal proofs and an AI-generated mathematical manuscript.

[Full paper (PDF)](paper/design-threshold-sharp.pdf) · [LaTeX](paper/design-threshold-sharp.tex) · [Bibliography](paper/references.bib) · [Proof map](docs/PAPER_MAP.md) · [External inputs](docs/EXTERNAL_INPUTS.md)

## Priority and related work

Dong Yeap Kang, Jaehoon Kim, Hyunwoo Lee and Abhishek Methuku first proved the general hitting-time theorem for ordinary (non-partite) designs, together with the sharp threshold and critical-window law. While the results here were obtained independently, no priority is claimed here for any result in the ordinary case.

See [*Hitting times for designs in random hypergraphs*](https://github.com/methuku-git-hub/ordinary-designs-lean) ([Palomar 196, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000196&version=1)) and the same authors’ [*Hitting times for resolvable designs in random hypergraphs*](https://github.com/methuku-git-hub/resolvable-designs-lean) ([Palomar 197, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000197&version=1)). In a resolvable design the blocks split into classes, each covering every vertex once. In a transversal design each block takes one vertex from each prescribed part.

## Reading the proof

| Result | Lean declaration in `DesignThresholds` |
| --- | --- |
| Sharp thresholds | [`main_theorem : MainTarget`](DesignThresholds/MainTheorem.lean) |
| Hitting times | [`Process.hitting_theorem : Process.HittingTarget`](DesignThresholds/HittingTheorem.lean) |
| Critical-window probabilities | [`Process.partite_sharp_window` and `Process.ordinary_sharp_window`](DesignThresholds/HittingTheorem.lean) |
| Poisson count laws | [`Process.partite_deficient_count` and `Process.ordinary_deficient_count`](DesignThresholds/WindowCounts.lean) |
| Fixed success levels | [`partite_threshold_level` and `ordinary_threshold_level`](DesignThresholds/Quantile.lean) |

Start with the [faces and design predicate](DesignThresholds/Basic.lean), [Bernoulli law](DesignThresholds/Bernoulli.lean), [threshold specification](DesignThresholds/Targets.lean) and [uniform-order specification](DesignThresholds/Process.lean). The [proof map](docs/PAPER_MAP.md) gives the precise admissibility, limiting probabilities and links for all 16 numbered results. The proofs use direct sampling and existential choices. They give no running-time guarantee.

## Check the formalization

Install [Elan](https://lean-lang.org/install/) and Git. Open the folder containing `lakefile.toml` in VS Code with the Lean 4 extension, or use a terminal in that folder. Keep the [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pinned. The first run needs internet access for dependencies and the Mathlib cache.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The project uses Lean 4.28.0 and [Mathlib v4.28.0](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365). The [umbrella module](DesignThresholds.lean) imports the development. [Audit.lean](Audit.lean) checks source coverage and the axiom closures of 608 project modules, including the umbrella, and 242 refined-absorption modules. It allows only `propext`, `Classical.choice` and `Quot.sound`. The cslib-frontier ports are counted within the project modules.

## Build the manuscript

From the repository root, use a full TeX Live installation with pdfLaTeX, BibTeX and latexmk.

```sh
cd paper
latexmk -norc -pdf -interaction=nonstopmode -halt-on-error -file-line-error design-threshold-sharp.tex
```

This produces `paper/design-threshold-sharp.pdf`. The source and `references.bib` contain all manuscript inputs. The [release notes](RELEASE_NOTES.md) summarize version 0.1.0. See [dependency credits and licenses](docs/EXTERNAL_INPUTS.md) for the two source ports and their uses.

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

## Personal statement by Michael Simkin, December 27th, 2026

The threshold problem for designs in random hypergraphs has been with me for more than a decade, since nearly the start of my PhD. At the time the threshold was known only for perfect matchings (i.e., Shamir's problem and graphical perfect matchings). I may have spent more time trying to find the threshold for Steiner triple systems and Latin squares than on any other problem. Eventually, with coauthors Mehtaab Sawhney and Ashwin Sah, I was thrilled to find the correct exponent for this threshold. I was very excited later when the order of magnitude was found by Keevash and independently by Jain and Pham. Nevertheless, I was surprised that the arguments seemed so specific to triangle decompositions. I had imagined that when threshold results would be eventually extended beyond Shamir's problem, they would be found for all designs at once.

At last, we are here. And in the strongest sense imaginable: hitting time results for all families of design parameters. Congratulations to Kang, Kim, Lee, and Methuku, who first proved the general result for (ordinary) designs! While I currently do not fully understand these proofs, I have spent some time with the main ideas, and they seem quite elegant. I look forward to learning them properly, and perhaps, eventually writing up a proper exposition.

While I directed the process of mathematical discovery in a conversation with chatGPT, I feel my mathematical contribution to the solution was very modest, at best. For this reason, I do not feel I can claim much credit for these proofs' discovery, and I have not claimed authorship of the accompanying paper.