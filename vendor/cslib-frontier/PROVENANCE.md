# Gabber–Galil proof provenance

The Lean modules in `DesignThresholds/GabberGalil` adapt the Apache-2.0 proofs at commit `f94cbdcf742ad773666384ac98f30f0ee19763e7` of [cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier/tree/f94cbdcf742ad773666384ac98f30f0ee19763e7). The upstream toolchain is Lean 4.37.0. Each adapted module retains its upstream copyright and contributor credits. This directory includes the upstream [license](LICENSE) and [notice](NOTICE).

The [earlier DesignThresholds revision](https://github.com/mmsimkin/design-thresholds/tree/dccb2dd7f1af21475c385099757abf8ca9fa4429/DesignThresholds/GabberGalil) ported selected proofs to Lean and Mathlib 4.28.0. The update to 4.37.1 keeps these adaptations and puts `Fourier`, `DFT` and `Energy` in Lean's module system with public imports and exposed public sections. Their headers record both stages of the port.

The source paths below are relative to `CslibFrontier/Foundations/`. The hashes identify the original, unmodified files.

| Upstream source | SHA-256 | Local module |
| --- | --- | --- |
| `Algebra/Shear.lean` | `586291b3880a965d160fa85f07124780f0fefaae19f8a66743993ebc2432ddb7` | `DesignThresholds.GabberGalil.DFT` |
| `Analysis/Fourier/FiniteAbelian.lean` | `af1d4f640bdd5d94ec95ea2f2debae6800521279cb869ec840f8407758204f3b` | `DesignThresholds.GabberGalil.Fourier` |
| `Analysis/Fourier/ZModProd.lean` | `6fd98fda35146b03ba2d03434f4b458ecea44f56ef66471e757b6ad4f0f84aa2` | `DesignThresholds.GabberGalil.DFT` |
| `Combinatorics/Expander/GabberGalil.lean` | `5487b8583167c7574c31483458db8ebc5fcc4fbb3d2b1088fa1423ea242caa83` | `DesignThresholds.GabberGalil.Energy` |

The port retains the finite Fourier transform, inversion, Parseval, both shear identities, and the continuous-torus proof of the bound `23/3` on the unnormalized adjacency form. The local neighbor function indexes the four forward and inverse moves by `Fin 4 × Bool`. Expanding the squared differences directly gives the real Poincaré inequality. Applying it to the real and imaginary parts recovers the precise upstream endpoint `Cslib.RotationMap.sum_norm_sq_le_gabberGalil`, with coefficient 3 and every nonzero modulus allowed.

The separate local module `DesignThresholds.GabberGalil.Cut` applies the real bound to the centered indicator of a set and counts each forward move with its vertex and label. Its theorem `DesignThresholds.PartiteBox.gabberGalil_cut` gives an edge expansion constant of 1/6 for the project's `Tower.moveEnds` convention.
