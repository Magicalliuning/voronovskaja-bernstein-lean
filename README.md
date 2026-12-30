# Classical Voronovskaja Theorem for Bernstein Operators (Lean 4)

Unconditional pure-Mathlib Lean 4 formalization of `VoronovskajaTypeFormula.voronovskaja_theorem.bernstein_operators` from `google-deepmind/formal-conjectures`:

> For every $f \in C^2([0, 1])$ and every $x \in [0, 1]$,
> $$\lim_{n \to \infty} n\bigl(B_{n,1} f(x) - f(x)\bigr) = \frac{1}{2} x(1 - x) f''(x).$$

## Proof Summary

1. Telescoping the Bernstein tails reduces `bezierBernstein n 1 f x` to the classical Bernstein sum $\sum_{k=0}^n f(k/n) p_{n,k}(x)$.
2. At the endpoints $x \in \{0, 1\}$, $B_{n,1} f(x) = f(x)$ identically (for $n \ge 1$).
3. Exact factorial-moment identities for $p_{n,k}(x)$ yield the 1st, 2nd, and 4th central moments, giving $\sum (k/n - x)^4 p_{n,k}(x) \le 1/n^2$ on $[0, 1]$.
4. For $x \in (0, 1)$, Lagrange's Taylor remainder (`taylor_mean_remainder_lagrange_iteratedDeriv`) together with continuity of $f''$ and boundedness of $f$ on $[0, 1]$ yields the universal remainder bound $|r(t)| \le \varepsilon (t - x)^2 + (C / \delta^4)(t - x)^4$, from which the limit follows directly.

## Verification

```bash
lake build
./scripts/verify-comparator.sh
```
