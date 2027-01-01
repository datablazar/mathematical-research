# Recovering two subspaces from a maximum

This supplement gives a second proof of identification which allows **different known ranks**. It also checks a local source of ambiguity for two ordinary moments of a periodogram maximum. Throughout, the data for identification are exact population quantities.

## Gaussian coordinates and two balls

Let the two subspaces have ranks $p\le q$ in real dimension $d$, with squared projections measured on the same uniform unit vector $U$. Write $W$ for the larger projected squared length. The law of $W$ determines the law of $M=R W$ for an independent $R\sim\chi_d^2$. This is the corresponding maximum for a standard Gaussian in $\mathbb R^d$.

Choose principal directions and let $r$ be the dimension of the intersection. By Gaussian independence on orthogonal summands,

$$
 M=C+V,\qquad C\sim\chi^2_r,\qquad V=\max(\|X\|^2,\|Y\|^2).
$$

Here $C$ is independent of $(X,Y)$, with $C=0$ at $r=0$. The two vectors have standard normal margins of dimensions $m=p-r$ and $n=q-r$. Their $m\times n$ cross-covariance is diagonal in its first $m$ columns with entries the remaining principal cosines $c_i<1$, and zero elsewhere. Thus their joint covariance $\Sigma$ is nonsingular. This description also applies to a zero-dimensional vector.

As $t\downarrow0$,

$$
 \Pr(M\le t)\sim K t^{(p+q-r)/2},\qquad 0<K<\infty .
$$

Indeed, scale the $r+m+n$ independent-coordinate directions of the nonsingular Gaussian representation by $\sqrt t$. The remaining region $\|u\|^2+\max(\|x\|^2,\|y\|^2)\le1$ is bounded and has positive volume. The rescaled density factor converges uniformly to its positive value at zero. Thus the exponent determines $r$. If $m=0$ all $p$ cosines are one and the calculation stops. Otherwise divide the Laplace transform of $M$ by $(1+2s)^{-r/2}$ to recover the law of $V$.

Define $a_i=(1-c_i^2)^{-1}$ and

$$
 H(z)=\prod_{i=1}^m(1-a_i z)^{-1/2}=\sum_{j\ge0}H_j z^j,
 \qquad L(x,y)=(x,y)^\top\Sigma^{-1}(x,y).
$$

Let $D,E$ be independent uniform points in the unit balls of dimensions $m,n$. Integrating the Gaussian density over two balls of the same radius yields

$$
 \Pr(V\le t)=K_0 t^{(m+n)/2}\mathbb E\exp[-t L(D,E)/2].
$$

The leading constant $K_0$ is read from the distribution at zero. The remaining function is analytic there by boundedness of the balls. To recover its coefficients let $G_1,G_2$ be independent standard Gaussians of dimensions $m,n$. For small nonnegative $u,v$, Gaussian integration gives

$$
 \mathbb E\exp[L(\sqrt u G_1,\sqrt v G_2)/2]
   =\det(I-\Sigma^{-1}\operatorname{diag}(u I_m,v I_n))^{-1/2}
   =H(u+v-uv)(1-v)^{-(n-m)/2}.
$$

Each paired two-dimensional factor of the determinant is $1-a_i(u+v-uv)$. Each unpaired coordinate contributes $1-v$. Compare the joint energy transform in [Jensen, section 3](https://doi.org/10.1111/j.1467-842X.1970.tb00108.x). The matrix here is the precision matrix.

After the expectation, terms odd in either vector vanish by symmetry. A coefficient of $u^i v^j$ averages a polynomial of degrees $2i,2j$ in the two vectors separately. The directions are the same in a ball and in a Gaussian. In dimension $b$ the radial moment ratio for degree $2i$ is

$$
 w_{b,i}=\frac{b/(b+2i)}{2^i(b/2)_i}=\frac{1}{2^i(b/2+1)_i},
$$

where $(x)_i$ is the rising factorial and $(x)_0=1$. The coefficient of $(-t)^h$ in the normalised ball integral therefore equals

$$
 \sum_{i+j=h}w_{m,i}w_{n,j}[u^i v^j]H(u+v-uv)(1-v)^{-(n-m)/2}.
$$

Only $H_0,\ldots,H_h$ occur. The coefficient of $H_h$ is
$\sum_{i+j=h}\binom hi w_{m,i}w_{n,j}>0$ from $(u+v)^h$. Starting with $H_0=1$ we can successively recover $H_1,\ldots,H_m$. The series $H^{-2}$ through degree $m$ is then the exact polynomial $\prod_i(1-a_i z)$. The roots $1-c_i^2$ with multiplicity give the remaining cosines and hence the joint law. The variables and roots of this polynomial differ from those of the paper's Cauchy transform.

The [exact check](../../../papers/review/round10/inverse/check.py) compares this triangular calculation with direct monomial integration for 207 lists and 1,293 coefficients. For equal ranks the two transforms agree in 431 further rational coefficient comparisons. [Recorded output](../../../papers/review/round10/inverse/results.txt). This proof concerns known ranks. It gives no guarantee for estimating many derivatives of a distribution from a sample.

## A local calculation for nine visits

The eight-visit example in the article gives explicit moment-matched calendars. There is also a neighbourhood result with the frequencies and span of calendar C held fixed. Vary only the visits at times 1 and 3. Use the centred Gram blocks $G,B,H$ and the matrix $M=G^{-1}BH^{-1}B^\top$ of that example. Here $M$ denotes a matrix, independently of the Gaussian maximum above.

The Jacobian of $(\operatorname{tr}M,\det M)$ in the two dates, evaluated at C and divided by $\pi$, is

$$
 \begin{pmatrix}
 (33+62\sqrt3)/702 & (9+11\sqrt3)/117 \\
 (105+104\sqrt3)/9126 & 5/338+2\sqrt3/117
 \end{pmatrix}.
$$

To compute it, write $x_i$ for the four uncentred sinusoid values as a column vector, and $z_i=x_i-\bar x$. The derivative of the unscaled centred Gram matrix in $t_i$ equals $x_i' z_i^\top+z_i(x_i')^\top$. Differentiate the two inverses by $(A^{-1})'=-A^{-1} A' A^{-1}$. The determinant of the displayed matrix is $(89+12\sqrt3)/79092>0$.

Both eigenvalues at C lie strictly between zero and one and are distinct. Hence the inverse function theorem gives a nonempty open set of distinct squared sines in any sufficiently small neighbourhood of C, with unchanged span and strict date order. The first moment is a continuous real function on this open set and cannot be injective. For instance on a small circle, the difference between its values at opposite points is continuous and changes sign after a half-turn. The matched first moments force equal second moments. The rank-two theorem then forces unequal third moments. This local argument imposes no equality of window powers or gap counts.

[Wolfram Language](moments.wls) differentiates the centred matrices directly. [SymPy](jacobian.py) starts from pair differences and differentiates a determinant pencil by its columns. Both calculations verify that translating all the dates gives zero derivative of the two invariants.
