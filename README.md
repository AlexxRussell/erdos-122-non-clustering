# Non-clustering for the totient, divisor sums and bounded divisor convolutions

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · [Paper](https://doi.org/10.5281/zenodo.25758109) · [Lean 4.33.1 release](https://github.com/AlexxRussell/erdos-122-non-clustering/tree/v1.0.0)

How many values of $n+f(n)$ can fit in one interval? For Euler's totient and the sum of divisors, a single nondecreasing threshold $F_\uparrow$ works at every integer start $x\ge48$. **Every** real width $h\ge F_\uparrow(x)$ satisfies

$$
\#\{n\ge1:x\le n+f(n)\le x+h\}\le28h.
$$

This covers the negative cases for $\varphi$ and $\sigma$ in [Erdős problem 122](https://www.erdosproblems.com/122). The classification of all arithmetic functions with the clustering property remains open.

## How wide is the interval?

The three [definitions](Challenge.lean) are

$$
M(x)=\max\{2,\lfloor(\lfloor\log_2(x)\rfloor/2)^{1/4}\rfloor\},\quad
F_0(x)=\lfloor x/M(x)\rfloor,\quad
F_\uparrow(x)=\max_{0\le t\le x} F_0(t).
$$

The threshold diverges. Relative to the totient it tends to zero on a set of natural density one. Relative to the sum of divisors, Dedekind's $\psi$ and $\sigma_k(n)/n^{k-1}$ for $k\ge1$, it tends to zero pointwise. The two clustering predicates ask for arbitrarily large ratios of count to width at arbitrarily large starts. They count in open intervals, allow index zero, and differ in whether the start is an integer or real. A real start uses the threshold at its floor.

## Why the bound holds

The [proof](WindowProofs/Erdos122.lean) begins with a nonnegative function satisfying $f(n)/n=\sum_{d\mid n}c(d)/d$ on positive integers, with $|c(d)|\le K$. Cutting the sum off at $M(x)^2$ leaves a periodic function whose period is at most the base width. A mean error estimate bounds the discarded indices. For each residue, at most twelve of the remaining blocks can meet the window. Together these bounds give $(25+3K)h$ already for $h\ge F_0(x)$.

* `master_window_bound` gives this general estimate. The totient uses the Möbius coefficients and the divisor sum uses constant coefficients. Both have $K=1$.
* `erdos_122_totient`, `erdos_122_sigma`, `erdos_122_dedekindPsi` and `erdos_122_sigma_k` give the four applications, including both open-interval tests.
* `erdos_122_inverted_totient` and `erdos_122_inverted_sigma` reverse the ratio. If $f(n)/F(n)$ tends to zero in density for a positive nondecreasing $F$, then $F(x)/x$ diverges and clustering again fails.

The [positive examples](https://doi.org/10.5281/zenodo.25455737) for the divisor count and the number of distinct prime factors concern other functions. The [density criterion](https://github.com/plasma-ai/erdos-122) and [signed perturbation analysis](https://github.com/Dragons382/erdos122-signed-minimax) address different conditions on the chosen widths.

## Verification

[Challenge.lean](Challenge.lean) states the results independently of the [proof library](WindowProofs.lean). [Solution.lean](Solution.lean) supplies the proofs and prints their axiom dependencies. Only the Challenge contains placeholders. The [comparator configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

With Elan, Git and bubblewrap on Linux, run the following commands at the repository root. The toolchain and manifest pin Lean and Mathlib to 4.37.1.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The [GitHub Actions workflow](.github/workflows/palomar.yml) runs Palomar's full mechanical preflight on pushes to `palomar`. [formalization.yaml](formalization.yaml) records provenance, scope, automated assistance and review. The [MIT licence](LICENSE) applies to my Lean code. The original paper retains its own licence.
