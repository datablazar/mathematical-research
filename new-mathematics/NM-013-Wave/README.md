# NM-013 · Wave

Directional maximal inequalities away from the wave cone

[PDF](../../papers/NM-013/13-Ahmed-Wave-v1.pdf) · [Evidence](../../papers/NM-013/EVIDENCE.md) · [Preprint v1](https://doi.org/10.5281/zenodo.25895346) · [Software v1.1](https://doi.org/10.5281/zenodo.25895348)

Take two real trigonometric polynomials on the two-torus whose Fourier coefficients satisfy the row constraint $(X^4,Y^2)$ at each nonzero frequency. Use the smooth product averages of Section 1.1, with side lengths $2^j$ and $2^{2j}$. Multiply the length of each average by a weight depending on its unit direction $v$, then take the supremum over scales.

The best $L^1$ bound at degree $N$ changes with the weight. Write $t=\max(v_1v_2,0)$.

| Weight | Growth of the best bound |
|---|---|
| No weighting | $\log N$ |
| Absolute product of the components | $\log N / \log\log N$ |
| $t$ | $\log\log N$ |
| $t/\log(e/t)$, zero at $t=0$ | $\log\log\log N$ |

The absolute product counts directions with opposite signs. Requiring the components to have the same sign removes every direction in the real wave cone of this row. Even so, the third bound still diverges.

For weights $t\,a(t)$ with $a$ bounded, nonnegative and nondecreasing, Theorem 1.3 gives a uniform bound exactly when $\int_0^{1/2} a(t)\,dt/t$ is finite. Section 10.1 explains how far the estimates can diverge for other nondecreasing weights. The optimal power in the general estimate of Theorem 1.1 remains open.
