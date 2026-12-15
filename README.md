# Nonnegative subset sums when n ≥ 10k

**Samuil Petkov** · [Hexagon 2612.01626v1](https://hexagonmath.org/2612.01626v1) · [Lean sources](MMS10k/) · [Arithmetic checks](anc/)

Suppose $n$ real numbers have nonnegative total. If $k\ge1$ and $n\ge10k$, the result gives at least $\binom{n-1}{k-1}$ subsets of size $k$ with nonnegative sum.

[Periodicity](MMS10k/PeriodicityAndSetup.lean) reduces the count to a short range of sizes. [Quartic moment estimates](MMS10k/QuarticMomentsAndWeakMMS.lean) give an initial bound, and [double counting](MMS10k/JohnsonAndAbelCounting.lean) sharpens it. See [the final module](MMS10k/RationalCertsAndMain.lean) for `manickam_miklos_singhi_ten_k` and the finite-type version.

<!-- mathematical-illustration -->
## How can 90% of all pairs be negative when the total is zero?

Take one $19$ and nineteen copies of $-1$. Choose two **positions**, so even two equal numbers can form a pair. Only the 19 pairs containing the $19$ have a nonnegative sum. Each sums to $18$, enough to balance nine of the $171$ remaining pairs, each worth $-2$.

That exceptional position explains the bound in the Manickam–Miklós–Singhi problem. Among $k$-element subsets of $n$ positions, exactly $\binom{n-1}{k-1}$ contain a given position. For $n\ge 10k$, the paper proves that **at least that many** subsets have nonnegative sum whenever the total is nonnegative. The list $(n-1,-1,\ldots,-1)$ attains the bound. The conjecture asks for the same guarantee starting at $4k$.

![Nineteen points labeled minus one form 171 negative pairs around a central 19. The 19 spokes are the only positive pairs.](docs/intuition/motion.gif)

Each line counts one unordered pair of positions in the equality example with $n=20$ and $k=2$. [Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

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
