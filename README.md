# Non-Clustering of $n + \varphi(n)$, $n + \sigma(n)$, and Bounded-Convolution Arithmetic Functions (Erdős Problem #122)

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · Zenodo DOI: [10.5281/zenodo.25758109](https://doi.org/10.5281/zenodo.25758109)

[Paper (PDF)](paper/erdos122.pdf) · [LaTeX Source](paper/erdos122.tex) · [Lean 4 Formalization](lean/Erdos122.lean) · [Verification Receipt](lean/erdos122_receipt.json) · [Python Adversarial Checker](verify_122_complete.py) · [Zenodo Metadata](ZENODO_METADATA.json)

## Summary and Honest Scope

In connection with [Erdős Problem #122](https://www.erdosproblems.com/122), Erdős reported that Erdős, Pomerance, and Sárközy could show that $\tau(n)$ and $\omega(n)$ cluster in wide intervals, and stated that the analogous property probably fails for Euler's totient $\varphi(n)$ and the sum-of-divisors function $\sigma(n)$.

This release proves both negative conjectures unconditionally and establishes a general obstruction for every nonnegative arithmetic function $f$ admitting a bounded Dirichlet convolution representation $f(n)/n = \sum_{d \mid n} c(d)/d$ with $|c(d)| \le K$ (including $\varphi(n)$, $\sigma(n)$, Dedekind's $\psi(n)$, and normalized divisor power sums $\sigma_k(n)/n^{k-1}$ for $k \ge 1$). Using the explicit, monotone, diverging witness
$$M(x) = \max\bigl(2, \lfloor (\lfloor \log_2 x \rfloor / 2)^{1/4} \rfloor\bigr), \qquad F_0(x) = \lfloor x / M(x) \rfloor, \qquad F_\uparrow(x) = \max_{0 \le t \le x} F_0(t),$$
we prove by completely elementary methods (zero Prime Number Theorem, zero Chebyshev estimates, zero external analytic black boxes) that:

- $F_\uparrow$ is monotone non-decreasing and diverges to $+\infty$;
- $F_\uparrow(n)/\varphi(n) \to 0$ on natural density $1$, and $F_\uparrow(n)/f(n) \to 0$ pointwise for $\sigma$, $\psi$, and $\sigma_k/n^{k-1}$;
- for every integer $x \ge 48$ and every real width $h \ge F_\uparrow(x)$, at most $(25 + 3K)h$ positive integers $n$ satisfy $n + f(n) \in [x, x + h]$ (so at most $28h$ for $\varphi, \sigma, \psi, \sigma_k/n^{k-1}$);
- clustering fails for all widths $h \ge F_\uparrow(x)$ in both natural-number and real-interval formulations;
- under the inverted ratio convention $f(n)/F(n) \to 0$ on density $1$ for any monotone positive $F$, $F(x)/x \to \infty$ and clustering again fails for both $\varphi$ and $\sigma$.

**Scope and related work:** The broader open-ended classification question in Erdős Problem #122 ("For which arithmetic functions $f$...") remains open. Prior Lean 4 work covers positive clustering for $\tau(n)$ and $\omega(n)$ (`PALOMAR-2026-12-22-000106`, DOI `10.5281/zenodo.25455737`), and recent Lean 4 repositories (`plasma-ai/erdos-122` and `Dragons382/erdos122-signed-minimax`) study a non-monotone density-zero start-widening formulation with $h = F(x)$ only (which already yields non-clustering even for $\tau$ and $\omega$, leaving monotone widths unaddressed). Requiring a monotone diverging witness $F_\uparrow(x) \to \infty$ across all widths $h \ge F_\uparrow(x)$ removes that widening mechanism and directly establishes Erdős's distinction between slow divisor/prime-factor functions and linear-order functions.

## Formal Verification (Unmodified Stock Lean 4.33.1)

[lean/Erdos122.lean](lean/Erdos122.lean) (SHA-256 `125f1a533fcafc363d2189c442559be29fa0ce644c55cbab306dabd7e599c338`) compiles cleanly with unmodified stock Lean `4.33.1` (`-DwarningAsError=true`, Mathlib `v4.33.1`, zero `sorry`, zero custom axioms, zero `native_decide`) and passes independent `leanchecker` kernel replay. All seven main theorems depend strictly on `propext`, `Classical.choice`, and `Quot.sound`:

- `Erdos122.master_window_bound`
- `Erdos122.erdos_122_totient`
- `Erdos122.erdos_122_sigma`
- `Erdos122.erdos_122_dedekindPsi`
- `Erdos122.erdos_122_sigma_k`
- `Erdos122.erdos_122_inverted_totient`
- `Erdos122.erdos_122_inverted_sigma`

To run the optional independent Python adversarial checks:

```sh
python3 -B verify_122_complete.py
```

To verify file integrity from this directory:

```sh
shasum -a 256 -c SHA256SUMS
```

## Acknowledgements and Use of Automated Tools

Automated AI tools were used to assist with proof search, adversarial numerical checking, manuscript drafting, and Lean 4.33.1 formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. Every theorem reported as formally verified was independently checked by the unmodified stock Lean 4.33.1 kernel and `leanchecker` using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## License

Dual license: CC-BY-4.0 for the manuscript and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for the Lean 4 formalization and Python verification script.
