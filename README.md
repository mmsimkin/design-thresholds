# Hitting times and sharp thresholds for partite designs, Latin squares and ordinary designs

Fix integers $q > r \ge 1$ and $\lambda \ge 1$. Take $q$ parts of size $n$. Expose the transversal $q$-blocks in a uniformly random order. With probability tending to one, the first prefix covering every transversal $r$-face at least $\lambda$ times already contains a set of distinct blocks covering each such face exactly $\lambda$ times.

For independent blocks the partite threshold is asymptotic to $\frac{r \log(n)}{n^{q-r}}$. In the ordinary model, with $n$ vertices and all $q$-sets available, the leading coefficient is $r \cdot (q-r)!$ along admissible orders. Both models admit a Poisson limit for deficient faces and an explicit critical-window law for designs.

Both the ordinary and partite results are fully formalized in Lean 4. The repository includes the complete formal proofs and an AI-generated mathematical manuscript.

[Full paper (PDF)](paper/design-threshold-sharp.pdf) · [LaTeX](paper/design-threshold-sharp.tex) · [Bibliography](paper/references.bib) · [Proof map](docs/PAPER_MAP.md) · [External inputs](docs/EXTERNAL_INPUTS.md)

## Latin squares

Take $(q,r,\lambda)=(3,2,1)$ and label the parts by rows, columns and symbols. Each triple permits a symbol in a cell. Exact coverage of the row–column pairs fills every cell. Exact coverage of the row–symbol and column–symbol pairs uses each symbol once per row and once per column.

Thus, with high probability, a Latin square first becomes possible **when the last of the $3n^2$ pairs is covered**. If triples are instead permitted independently with probability $p=(2\log n+x)/n$ for fixed real $x$, the probability that a Latin square exists tends to $\exp(-3e^{-x})$. This is a specialization of the partite theorems, with no prescribed entries.

## Priority and related work

Dong Yeap Kang, Jaehoon Kim, Hyunwoo Lee and Abhishek Methuku first proved the general hitting-time theorem for ordinary (non-partite) designs, together with the sharp threshold and critical-window law. While the results here were obtained independently, no priority is claimed here for any result in the ordinary case.

See [*Hitting times for designs in random hypergraphs*](https://github.com/methuku-git-hub/ordinary-designs-lean) ([Palomar 196, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000196&version=1)) and the same authors’ [*Hitting times for resolvable designs in random hypergraphs*](https://github.com/methuku-git-hub/resolvable-designs-lean) ([Palomar 197, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000197&version=1)). In a resolvable design the blocks split into classes, each covering every vertex once. In a transversal design each block takes one vertex from each prescribed part.

The overlap with [the ordinary theorem](https://methuku-git-hub.github.io/papers/hitting-times-designs/) is the complete host at a fixed index. Their theorem also treats forbidden blocks and simultaneous indices. Their [resolvable theorem](https://methuku-git-hub.github.io/papers/hitting-times-resolvable-designs/) uses their prescribed-packing lemma. Neither setting imposes the transversal host in the Latin-square example.

The proof here uses a common residual sample for successive repair requests. In the partite setting a dyadic tower of graphs supplies the integral corrections needed to build a template on the prescribed parts. The [proof map](docs/PAPER_MAP.md) follows the two constructions through the uniform-order argument. Neither of the two Lean projects by Kang and coauthors is imported.

## Reading the proof

| Result | Lean declaration in `DesignThresholds` |
| --- | --- |
| Sharp thresholds | [`main_theorem : MainTarget`](DesignThresholds/MainTheorem.lean) |
| Hitting times | [`Process.hitting_theorem : Process.HittingTarget`](DesignThresholds/HittingTheorem.lean) |
| Critical-window probabilities | [`Process.partite_sharp_window` and `Process.ordinary_sharp_window`](DesignThresholds/HittingTheorem.lean) |
| Poisson count laws | [`Process.partite_deficient_count` and `Process.ordinary_deficient_count`](DesignThresholds/WindowCounts.lean) |
| Fixed success levels | [`partite_threshold_level` and `ordinary_threshold_level`](DesignThresholds/Quantile.lean) |

Start with the [faces and design predicate](DesignThresholds/Basic.lean), [Bernoulli law](DesignThresholds/Bernoulli.lean), [threshold specification](DesignThresholds/Targets.lean) and [uniform-order specification](DesignThresholds/Process.lean). The [proof map](docs/PAPER_MAP.md) gives the precise admissibility, limiting probabilities and links for all 16 numbered results. The proofs use direct sampling and existential choices. They give no running-time guarantee.

## Formal comparison

[Challenge.lean](Challenge.lean) states eight results using Mathlib alone. [Solution.lean](Solution.lean) proves them directly from the declarations above. The [comparison configuration](comparator.json) covers both models, including every fixed success level and the point probabilities for every deficient-face count. The [registration metadata](formalization.yaml) treats the joint entry as source-based because it includes an independent proof of the earlier ordinary theorem. The partite theorem is a separate contribution within the same proof. See the [source comparison](docs/EXTERNAL_INPUTS.md). OpenAI Codex (GPT-6) prepared the Lean 4.37.1 port and registration materials.

## Check the formalization

Install [Elan](https://lean-lang.org/install/) and Git. Open the folder containing `lakefile.toml` in VS Code with the Lean 4 extension, or use a terminal in that folder. Keep the [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pinned. The first run needs internet access for dependencies and the Mathlib cache.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The project uses Lean 4.37.1 and [Mathlib v4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The [umbrella module](DesignThresholds.lean) imports the development. [Audit.lean](Audit.lean) checks source coverage and the axiom dependencies of public declarations across 608 project modules (including the umbrella), 242 refined-absorption modules and Solution. It allows only `propext`, `Classical.choice` and `Quot.sound`. The cslib-frontier ports are counted within the project modules.

The eight deliberate proof holes in Challenge are outside the proof graph. See the [verification instructions](docs/VERIFICATION.md) for the audit including private declarations, independent statement check, kernel checks and Palomar preflight.

## Build the manuscript

From the repository root, use a full TeX Live installation with pdfLaTeX, BibTeX and latexmk.

```sh
cd paper
latexmk -norc -pdf -interaction=nonstopmode -halt-on-error -file-line-error design-threshold-sharp.tex
```

This produces `paper/design-threshold-sharp.pdf`. The source and `references.bib` contain all manuscript inputs. The [release notes](RELEASE_NOTES.md) cover the registration branch and version 0.1.0. See [dependency credits and licenses](docs/EXTERNAL_INPUTS.md) for the two source ports and their uses.

## Licenses

- **Lean development.** The original Lean code in `DesignThresholds/`, `DesignThresholds.lean`, `Challenge.lean`, `Solution.lean` and `Audit.lean` is licensed under the [Apache License, Version 2.0](LICENSE).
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