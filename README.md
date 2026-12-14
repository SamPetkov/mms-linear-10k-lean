# Nonnegative subset sums when n ≥ 10k

**Samuil Petkov** · [Hexagon 2612.01626v1](https://hexagonmath.org/2612.01626v1) · [Lean sources](MMS10k/) · [Arithmetic checks](anc/)

Suppose $n$ real numbers have nonnegative total. If $k\ge1$ and $n\ge10k$, the result gives at least $\binom{n-1}{k-1}$ subsets of size $k$ with nonnegative sum.

[Periodicity](MMS10k/PeriodicityAndSetup.lean) reduces the count to a short range of sizes. [Quartic moment estimates](MMS10k/QuarticMomentsAndWeakMMS.lean) give an initial bound, and [double counting](MMS10k/JohnsonAndAbelCounting.lean) sharpens it. See [the final module](MMS10k/RationalCertsAndMain.lean) for `manickam_miklos_singhi_ten_k` and the finite-type version.

## What the proof covers

The theorem covers the stated range $n\ge10k$ for every positive $k$. The interval $4k\le n\lt 10k$ of the classical conjecture is outside the advertised theorem.

## Rebuild and inspect the proof

Install Git and [Elan](https://github.com/leanprover/elan). Run the following in a fresh checkout. A short checkout path helps on Windows. The toolchain is Lean 4.36.0 and the [dependency manifest](lake-manifest.json) pins [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

~~~sh
lake exe cache get
lake build Solution
lake env lean MMS10k/VerifyAxioms.lean
~~~

[Solution.lean](Solution.lean) imports the proof library. The [audit](MMS10k/VerifyAxioms.lean) has 49 probes. Check each report for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The exported statements can have substantive mathematical hypotheses even when the reports contain only standard axioms.

## Reproduce the supporting calculations

Use a fresh Python 3 environment with assertions enabled. Some checks are computationally intensive.

~~~sh
python -m pip install numpy sympy scipy
python -I anc/verify_mms_10k.py
~~~

The Python program recomputes supporting inequalities and numerical diagnostics. Lean uses its own rational certificates.

## Errata and deviations

[The coverage note](docs/ERRATA-AND-DEVIATIONS.md) records one scope comparison and no verified source errata.

## Attribution and reuse

Cite Samuil Petkov, [the preprint and its disclosure](https://hexagonmath.org/2612.01626v1) and the commit used. This public snapshot contains the proof sources and excludes the separate exercise statements with proof holes. The Lean project retains its [Apache 2.0 license](LICENSE). The deposited ancillary material is reproduced under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The paper reports substantial AI assistance.
