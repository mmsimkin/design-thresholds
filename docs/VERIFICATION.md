# Verifying the design thresholds

## What the comparison checks

[Challenge](../Challenge.lean) imports Mathlib alone. It defines the finite
hosts, events and probability laws explicitly. Its eight `sorry` proofs
are placeholders for the comparison. [Solution](../Solution.lean) imports
[the development](../DesignThresholds.lean) and proves all eight statements
by direct application of the corresponding results in the [proof map](PAPER_MAP.md).
The two roots use the same declaration names and must be elaborated separately.

The [configuration](../comparator.json) lists all eight theorems under
`DesignThresholds.Registered`. The two joint statements retain both
conjuncts. Comparing only the threshold and hitting theorems would omit
the six more precise conclusions.

| Theorems | Meaning of the quantifiers |
| --- | --- |
| `hitting_theorem` | Fix $q>r\ge1$ and $\lambda\ge1$. Count bijections from the full block set to its ranks uniformly. With probability tending to one, at **every** prefix including the empty and full prefixes, minimum face degree at least $\lambda$ implies a design. |
| `main_theorem` | For every $0<\psi<r$ and every error $\varepsilon>0$, eventually the success probability is at most $\varepsilon$ for all $0\le p\le c(r-\psi)\log n/n^s$ and at least $1-\varepsilon$ for all $c(r+\psi)\log n/n^s\le p\le1$. |
| Both `*_threshold_level` results | For every fixed $u\in(0,1)$, the least $p\in[0,1]$ with success probability **equal** to $u$ eventually exists and its ratio to $cr\log n/n^s$ tends to one. |
| Both `*_sharp_window` results | For each fixed real $x$ at the window probability below, success probability tends to $e^{-\mu}$. |
| Both `*_deficient_count` results | For each fixed real $x$ and natural number $t$, the probability of exactly $t$ faces with degree below $\lambda$ tends to $e^{-\mu}\mu^t/t!$. |

Here $s=q-r$, $k=\lambda-1$, and the window parameters are

$$
p=\frac{c(r\log n+k\log\log n+x)}{n^s},
\qquad
\mu=\frac{A r^k e^{-x}}{k!}.
$$

* For transversal designs $n$ counts vertices **in each part**. All
  $\binom qr$ choices of parts for a face are required. Use $c=1$ and
  $A=\binom qr$, with no divisibility restriction.
* For ordinary designs $n$ counts all vertices. Use $c=s!$ and $A=1/r!$.
  The design results require $\binom{q-i}{r-i}\mid\lambda\binom{n-i}{r-i}$
  for every $0\le i<r$, including zero. The admissible orders include
  $n=q+tq!$ for every natural $t$. The deficient-count limit holds
  along **all** orders.

Each design selects distinct blocks and covers each face exactly $\lambda$
times. This implies the necessary degree bound. The full host eventually
attains that bound, so the prefix condition is equivalent to equality of
the first times by [monotonicity](../DesignThresholds/HittingSemantics.lean).
For independent sampling the probability sums the product weights over
all labelled subsets exactly once. This polynomial is defined for all
real inputs. Window probabilities lie in $[0,1]$ for all sufficiently
large $n$. The Latin-square interpretation in the [README](../README.md)
uses $(q,r,\lambda)=(3,2,1)$, hence $A=3$ and $k=0$. There is no separate
Lean encoding of Latin squares.

## Reproduce locally

Use the pinned toolchain, Git, Elan and the checked-in manifest. Mathlib
is the only direct Lake dependency. Its eight transitive pins match its
own manifest. The other proof inputs are tracked source files with
[separate provenance records](EXTERNAL_INPUTS.md).

For sandboxed Comparator, use a **separate fresh Linux checkout** as an
unprivileged user with bubblewrap and Linux namespaces available. Run
this before creating `.lake` in that checkout.

```sh
env PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --json
```

In a normal build checkout, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
sed '1d' Audit.lean | lake env lean --stdin
lake env leanchecker -v Solution
LEAN_NUM_THREADS=2 lake env leanchecker -v DesignThresholds RefinedAbsorption
```

The second audit omits the initial `module` line in memory to load private
declarations too. Both check all 851 local proof modules, reject any import
of Challenge and allow only `propext`, `Classical.choice` and `Quot.sound`.
The audit disables the heartbeat limit for its traversal. The vendored
library's elaboration budgets are in [lakefile.toml](../lakefile.toml).

For a **trusted local checkout only**, Python 3.11 or later can also run
the [export check](../scripts/check_exports.py) on macOS or Linux.

```sh
checks="$(mktemp -d)"
python3 scripts/check_exports.py --challenge-only "$checks/independent"
python3 scripts/check_exports.py --trusted-local "$checks/compared"
```

The second command includes the first check. The script compiles the
original Challenge under a fresh module name with only the toolchain,
Mathlib and its pinned dependencies on the import path. It exports the
eight theorems, standard axioms, quotient operations and all 26 primitive
targets for Lean 4.37.1. It runs Lake Comparator and the Lean kernel on
the precomputed exports, then runs con-ron in verified mode and NanoDa
separately on the same Solution export. Inspect `compared/report.json`
and the terminal output. The script uses no Linux sandbox and provides
no guarantee about the isolation of the local build.

## Palomar preflight

The [read-only workflow](../.github/workflows/palomar-preflight.yml) calls
[PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
in full mode for the pushed SHA when the maintainer `mmsimkin` pushes
`palomar/design-thresholds` to the public repository. It uses the standard
profile for GitHub-hosted runners. It has no registration step. Check the
mechanical report for that exact commit before submission. Protected
verification, Verso rendering and editorial review remain with Palomar.
