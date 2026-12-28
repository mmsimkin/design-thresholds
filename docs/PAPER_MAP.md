# Proof map

[Paper](../paper/design-threshold-sharp.pdf) · [Source](../paper/design-threshold-sharp.tex) · [Dependencies and credits](EXTERNAL_INPUTS.md)

## Comparison with the manuscript

[Challenge](../Challenge.lean) states the two models using only Mathlib.
[Solution](../Solution.lean) proves the same eight statements in
`DesignThresholds.Registered`. The suffixes match the names below.
Theorem 1 gives `main_theorem` and its two fixed-level consequences.
Theorem 15 gives `hitting_theorem`. Appendix B.3 gives the two
`sharp_window` and two `deficient_count` results.
The intermediate results in the table support those proofs.
[Verification notes](VERIFICATION.md) explain how to check the comparison.

## Numbered results

Read the declaration names below with the prefix `DesignThresholds.`. Each page number refers to the start of the statement. The source links lead to the LaTeX statements and the Lean links lead to their proofs.

| Result | PDF | Lean declarations |
| --- | --- | --- |
| [1. Sharp thresholds](../paper/design-threshold-sharp.tex#L77) | [1](../paper/design-threshold-sharp.pdf#page=1) | [`main_theorem`](../DesignThresholds/MainTheorem.lean#L37) |
| [2. Robust decomposition](../paper/design-threshold-sharp.tex#L103) | [2](../paper/design-threshold-sharp.pdf#page=2) | [`Precover.ordinary_robust`](../DesignThresholds/OrdinaryThreshold.lean#L149) · [`Precover.Partite.partite_robust`](../DesignThresholds/MainTheorem.lean#L25) |
| [3. Logarithmic bulk packing](../paper/design-threshold-sharp.tex#L135) | [3](../paper/design-threshold-sharp.pdf#page=3) | [`Bulk.Ordinary.logarithmic_bulk`](../DesignThresholds/OrdinaryBulk.lean#L98) · [`Bulk.Partite.logarithmic_bulk`](../DesignThresholds/PartiteBulk.lean#L111) |
| [4. Precover under the lower-rank hypotheses](../paper/design-threshold-sharp.tex#L291) | [8](../paper/design-threshold-sharp.pdf#page=8) | [`Precover.ordinary_precover`](../DesignThresholds/OrdinaryPrecover.lean#L83) · [`Precover.Partite.partite_precover`](../DesignThresholds/PartitePrecover.lean#L95) |
| [5. Template with holes](../paper/design-threshold-sharp.tex#L350) | [11](../paper/design-threshold-sharp.pdf#page=11) | [`Template.ordinary_clean_template`](../DesignThresholds/OrdinaryClean.lean#L16) · [`Template.ordinary_physical_template`](../DesignThresholds/CleanTemplate.lean#L75) · [`Template.partite_clean_template`](../DesignThresholds/CleanTemplate.lean#L112) |
| [6. Shared residual](../paper/design-threshold-sharp.tex#L480) | [16](../paper/design-threshold-sharp.pdf#page=16) | [`Shared.shared_residual`](../DesignThresholds/SharedResidual.lean#L45) |
| [7. Successive requests and a common witness](../paper/design-threshold-sharp.tex#L608) | [20](../paper/design-threshold-sharp.pdf#page=20) | [`Shared.serving_with_constant`](../DesignThresholds/Serving.lean#L40) |
| [8. Switch pattern](../paper/design-threshold-sharp.tex#L641) | [21](../paper/design-threshold-sharp.pdf#page=21) | [`Switch.exists_pattern`](../DesignThresholds/Switch.lean#L287) |
| [9. Simultaneous reserve counts](../paper/design-threshold-sharp.tex#L717) | [24](../paper/design-threshold-sharp.pdf#page=24) | [`ReservePattern.uniform_pattern_counts`](../DesignThresholds/ReserveCounts.lean#L71) |
| [10. Historical damage](../paper/design-threshold-sharp.tex#L741) | [25](../paper/design-threshold-sharp.pdf#page=25) | [`ReservePattern.uniform_ordinary_damage`](../DesignThresholds/UniformDamage.lean#L228) · [`ReservePattern.uniform_partite_damage`](../DesignThresholds/UniformDamage.lean#L135) |
| [11. Partite template](../paper/design-threshold-sharp.tex#L865) | [31](../paper/design-threshold-sharp.pdf#page=31) | [`PartiteList.partite_template`](../DesignThresholds/PartiteStaticTemplate.lean#L20) |
| [12. Integral box coefficients](../paper/design-threshold-sharp.tex#L944) | [34](../paper/design-threshold-sharp.pdf#page=34) | [`PartiteBox.Tensor.tower_box`](../DesignThresholds/TensorSpan.lean#L90) |
| [13. Dense list](../paper/design-threshold-sharp.tex#L977) | [35](../paper/design-threshold-sharp.pdf#page=35) | [`PartiteList.dense_list`](../DesignThresholds/DenseList.lean#L21) |
| [14. Sparse list](../paper/design-threshold-sharp.tex#L1002) | [36](../paper/design-threshold-sharp.pdf#page=36) | [`PartiteList.sparse_list`](../DesignThresholds/SparseListTheorem.lean#L47) |
| [15. Hitting time](../paper/design-threshold-sharp.tex#L1064) | [39](../paper/design-threshold-sharp.pdf#page=39) | [`Process.hitting_theorem`](../DesignThresholds/HittingTheorem.lean#L16) · [`Process.good_iff_common_first`](../DesignThresholds/HittingSemantics.lean#L36) |
| [16. Dependent main sample](../paper/design-threshold-sharp.tex#L1086) | [39](../paper/design-threshold-sharp.pdf#page=39) | [`Dependent.ordinary_input`](../DesignThresholds/DependentTheorem.lean#L74) · [`Dependent.partite_input`](../DesignThresholds/DependentTheorem.lean#L78) |

## Models and limits

The [physical design predicate](../DesignThresholds/Basic.lean) selects a subset of the sampled blocks with degree **exactly λ** at every face, even for λ > 1. Each host contributes once to the [product probability](../DesignThresholds/Bernoulli.lean). In the [threshold specification](../DesignThresholds/Targets.lean), s = q−r and the bounds are c(r ± ψ) log(n) / n^s for each 0 < ψ < r. The least probabilities attaining any fixed level in (0, 1) are covered by [`ordinary_threshold_level`](../DesignThresholds/Quantile.lean#L79) and [`partite_threshold_level`](../DesignThresholds/Quantile.lean#L91).

- In the partite case n is the size of **each** of the q parts. All transversal r-types are required. Set c = 1 and A = binom(q,r).
- Ordinary orders satisfy binom(q−i,r−i) ∣ λ binom(n−i,r−i) for every 0 ≤ i < r. This includes i = 0. The [admissible progression](../DesignThresholds/Basic.lean) includes n = q + t q! for every natural t. Set c = s! and A = 1/r!.

In [§B.3](../paper/design-threshold-sharp.pdf#page=45), put p = c(r log n + (λ−1) log log n + x)/n^s for fixed real x. The number of deficient faces converges to a Poisson variable of mean μ = A r^(λ−1) exp(−x)/(λ−1)!. See [`Process.ordinary_deficient_count`](../DesignThresholds/WindowCounts.lean#L40) and [`Process.partite_deficient_count`](../DesignThresholds/WindowCounts.lean#L56). The count needs no divisibility condition. Design probability tends to exp(−μ) by [`Process.ordinary_sharp_window`](../DesignThresholds/HittingTheorem.lean#L21) on admissible orders and [`Process.partite_sharp_window`](../DesignThresholds/HittingTheorem.lean#L28) for all part sizes. The Latin-square example on page 1 is the direct specialization (3, 2, 1) and has no separate Lean declaration.

## How the arguments connect

1. Theorem 2 uses induction on r at fixed s. Lemma 4 calls only strictly lower positive ranks. Its exposure stops at blocks containing a pivot. The [robust specification](../DesignThresholds/Robust.lean) fixes tolerances and a cutoff before the complex, demands and prohibitions.
2. [Section 8](../paper/design-threshold-sharp.pdf#page=26) combines [ordinary repairs](../DesignThresholds/DynamicHistory.lean) and [partite repairs](../DesignThresholds/PartiteClosureRepair.lean) with the service and damage estimates. Each role needs a single witness for all requests. See the [ordinary](../DesignThresholds/PhysicalSwitchAbsorber.lean) and [partite](../DesignThresholds/PartiteSwitchHistory.lean) activation proofs. The sample comparison includes unused tagged draws. The final packing consumes the remaining main indicators.
3. Proposition 11 supplies the static input to the partite proof at every rank. Its [coloured absorber](../DesignThresholds/PartiteRootedAbsorber.lean) precedes the induction. The [padded-host corollary](../DesignThresholds/PartitePadding.lean) follows from Theorem 2. The [indexed tower](../DesignThresholds/GabberTower.lean) supplies the box and routing estimates. The [simple graph](../DesignThresholds/SimpleTower.lean) is a separate consequence.
4. The [uniform-order target](../DesignThresholds/Process.lean) tests every prefix. [Finite bands](../DesignThresholds/ArrivalBands.lean) and an independent tie-breaking permutation produce this order. A [low-face history](../DesignThresholds/HistoryDisintegration.lean) fixes the common repair. Remaining star tests condition the core. The [dependent theorem](../DesignThresholds/DependentInput.lean) uses independent auxiliary bits. [Finite transfer](../DesignThresholds/FiniteHitting.lean) charges the early degree event after the history argument.

## Priority and related work

Dong Yeap Kang, Jaehoon Kim, Hyunwoo Lee and Abhishek Methuku first proved the general hitting-time theorem for ordinary (non-partite) designs, together with the sharp threshold and critical-window law. No priority is claimed here for any result in the ordinary case.

See [*Hitting times for designs in random hypergraphs*](https://github.com/methuku-git-hub/ordinary-designs-lean) ([Palomar 196, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000196&version=1)) and the same authors’ [*Hitting times for resolvable designs in random hypergraphs*](https://github.com/methuku-git-hub/resolvable-designs-lean) ([Palomar 197, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000197&version=1)). In a resolvable design the blocks split into classes, each covering every vertex once. In a transversal design each block takes one vertex from each prescribed part.

## Acknowledgments

Generated by AI at the request of Michael Simkin.

Michael Simkin is affiliated with the Einstein Institute of Mathematics and the Rachel and Selim Benin School of Computer Science and Engineering at the Hebrew University of Jerusalem, Israel.

Michael Simkin’s research is supported by the Israel Science Foundation (ISF), Beresheet grant 4287/26.

AI generated the mathematical manuscript and was used to develop the Lean proofs, compare the exposition with the declarations and run the checks. Michael Simkin requested the work. The acknowledgments identify the requester and his research support. The manuscript has no author byline. Lean checks the formal declarations. The mathematical exposition and the translation into Lean require separate review.
