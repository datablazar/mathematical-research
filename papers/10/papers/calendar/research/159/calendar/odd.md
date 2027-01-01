# Identifying principal angles from finitely many odd moments

Let $P_1,P_2$ be orthogonal projections of the same known rank $k$ in a known real dimension $d$. For one uniform unit vector $U$ observe

$$
 W=\max(U^\top P_1 U,U^\top P_2 U).
$$

Write $m=\min(k,d-k)$. At least $k-m$ principal angles must be zero. Delete just these forced zeros and let $\lambda_i=\sin^2\theta_i$ for the remaining $m$ angles, including any further zeros.

**Theorem.** For $m\ge1$, the following $4m-2$ population moments determine the unordered list of principal angles, including all multiplicities.

$$
 \mathbb E W,\ \mathbb E W^3,\ \ldots,\ \mathbb E W^{8m-5}.
$$

All these statistics are bounded by one. The count is a sufficient bound. One moment suffices for $m=1$ and two suffice for $m=2$. For $m=0$ the angle list is fixed. The result concerns exact expectations and gives no sample size or conditioning guarantee.

## 1. From the maximum to half-integer moments

Let $G_i$ be independent gamma variables with shape $1/2$ and rate one. Set

$$
 R=\sum_{i=1}^m \lambda_i G_i,\qquad
 h_q=\frac{\mathbb E R^q}{\Gamma(q+1)},\qquad
 P(t)=\prod_{i=1}^m(1-\lambda_i t).
$$

The minus sign in $P$ is convenient for a recurrence. Its value at $-x$ is the reciprocal square of the Laplace transform of $R$ at $x\ge0$.

For $s>0$ define $z=s/\sqrt{1+2s}$ and

$$
 A(s)=(1+2s)^{k/2}\mathbb E(1+2sW)^{-d/2}.
$$

We first show that $A(s)=\mathbb E\,\operatorname{erfc}(z\sqrt R)$, where $\operatorname{erfc}(x)=2\pi^{-1/2}\int_x^\infty e^{-u^2}\,du$.

Multiply $W$ by an independent $\chi^2_d$ variable to obtain the larger of the two projected energies $X,Y$ of a standard Gaussian vector. Its Laplace transform is $\mathbb E(1+2sW)^{-d/2}$. Introduce a single independent standard Cauchy variable $V$. Its characteristic function $e^{-|u|}$ and $2\max(X,Y)=X+Y+|X-Y|$ give the same Laplace transform as

$$
 \mathbb E\exp\{-s(X+Y)/2+\mathrm i sV(X-Y)/2\}.
$$

In principal coordinates, the Gaussian pairs are independent across angles. For each cosine $c$, the sum and difference of the two coordinates divided by $\sqrt2$ have the laws of $\sqrt{1+c}\,\xi$ and $\sqrt{1-c}\,\eta$ for independent standard normals. This includes $c=1$. At $V=v$, integration first in $\eta$ and then in $\xi$ gives the factor

$$
 \left[(1+s(1-c))(1+s(1+c))+s^2 v^2(1-c^2)\right]^{-1/2}.
$$

The $k$ factors use the same $v$. After normalization this yields

$$
 A(s)=\mathbb E_V P(-z^2(1+V^2))^{-1/2}
     =\mathbb E_{V,R}\exp\{-z^2(1+V^2)R\}.
$$

Indeed $f(u)=\mathbb E_V e^{-u^2(1+V^2)}$ has $f(0)=1$. For $u>0$ differentiation under the Cauchy density cancels its denominator, giving $f'(u)=-(2u/\pi)\int_{\mathbb R}e^{-u^2(1+v^2)}dv=-2e^{-u^2}/\sqrt\pi$. Differentiation is dominated on compact subintervals of $u>0$ and continuity at zero follows by bounded convergence. This proves the formula for $A$.

For small positive $s$ we therefore have the convergent expansion

$$
 A(s)=1-\sum_{n\ge0}(-1)^n\frac{\binom{2n}{n}}{4^n}
                  h_{n+1/2} z^{2n+1}.                                    \tag{1}
$$

The absolute series for the nonconstant terms of $\operatorname{erfc}(z\sqrt R)$ is bounded by $2|z|\sqrt R\,e^{|z|^2R}/\sqrt\pi$, integrable for $|z|<1$ since $R\le\sum_iG_i$. The coefficient in (1) follows from $2\Gamma(n+3/2)/(\sqrt\pi\,n!(2n+1))=\binom{2n}{n}/4^n$.

In the defining formula for $A$, the coefficient of $s^j$ includes $\mathbb E W^j$ with nonzero multiplier $(-2)^j(d/2)_j/j!$, with $(a)_j=a(a+1)\cdots(a+j-1)$. The other terms involve lower moments. Since $z=s+O(s^2)$, every odd order $2n+1$ on the right of (1) introduces precisely one new $h_{n+1/2}$ with nonzero multiplier. The next even order introduces none. Comparing coefficients successively shows that the first $N$ odd moments of $W$ and the first $N$ half-integer moments of $R$ determine each other. They also determine all ordinary moments of $W$ through degree $2N$.

In particular,

$$
 d\mathbb E W=k+h_{1/2},\qquad
 d(d+2)\mathbb E W^2=k(k+2)+2(k+1)h_{1/2}.
$$

The first two ordinary moments can therefore coincide for different geometries. The lists $(1,0)$ and $(4/\pi^2,4/\pi^2)$ both give $\mathbb E\sqrt R=1/\sqrt\pi$. Their values of $\mathbb E R^{3/2}$ are $1/\sqrt\pi$ and $6/\pi^{5/2}$. Both examples allow additional zero entries. More generally, moments of all degrees through $2m-2$ cannot identify every list for $m\ge2$. They factor through $m-1$ continuous real coordinates, while $0<\lambda_1<\cdots<\lambda_m<1$ is a realizable open subset of $\mathbb R^m$. An injection would contradict invariance of domain after adjoining a zero coordinate.

## 2. A recurrence for the fractional moments

Write $P(t)=\sum_{j=0}^m p_j t^j$. For $q=n+1/2$ with $n\ge m$,

$$
 \sum_{j=0}^m p_j(q-j/2)h_{q-j}=0.                                      \tag{2}
$$

This is a specialization of the associated-function relation for Carlson's $R$ functions. We derive it directly to cover zero and repeated entries.

First take all $\lambda_i>0$. For $a\ge1/2$ write $b_i(a)=\mathbb E[G_i R^{a-1}]/\Gamma(a)$. The bound $G_i\le R/\lambda_i$ ensures integrability. We have $a h_a=\sum_i\lambda_i b_i(a)$. For $a\ge3/2$, gamma integration by parts gives

$$
 b_i(a)-\lambda_i b_i(a-1)=\tfrac12 h_{a-1}.
$$

Indeed $\mathbb E[G_i g(G_i)]=\tfrac12\mathbb E g(G_i)+\mathbb E[G_i g'(G_i)]$ conditional on the other variables, applied to $g(G_i)=R^{a-1}$. At zero the boundary term contains $G_i^{1/2}R^{a-1}$ and at infinity the gamma density decays exponentially.

Apply $P(S)$ to $q h_q=\sum_i\lambda_i b_i(q)$, where $S$ shifts $q$ down by one. In summand $i$ use $1-\lambda_i S$ first. The right side becomes $-S P'(S)h_q/2$. On the left, $S^j(q h_q)=(q-j)h_{q-j}$, proving (2). The smallest index on $h$ is $1/2$. Continuity under the bound $R\le\sum_iG_i$ extends (2) to the entire closed cube.

## 3. Why a finite initial segment suffices

Use the formal power series and differential operator

$$
 H_P(t)=\sum_{n\ge0}h_{n+1/2} t^n,\qquad
 L_P f=tP f'+\tfrac12(P+tP')f .
$$

Equation (2) says $L_P H_P=J_P$ for a polynomial $J_P$ of degree at most $m-1$. The operator preserves order of vanishing at zero, since the first nonzero coefficient in degree $n$ acquires multiplier $n+1/2$. In particular $L_P$ has zero kernel on formal power series.

Take a second list with polynomial $Q$ and assume the first $N=4m-2$ coefficients agree. Set $H=H_P$. Then $L_Q H=J_Q+O(t^N)$, where $O(t^N)$ denotes divisibility by $t^N$. Eliminating $H'$ gives

$$
 T=\tfrac t2(P'Q-Q'P),\qquad D=QJ_P-PJ_Q,\qquad
 B=TH-D=O(t^N).
$$

If $T=0$ then $P/Q$ is constant and $P(0)=Q(0)=1$. Otherwise let $a\ge1$ be the order of $T$ at zero. Both $T$ and $D$ have degree at most $2m-1$, since the terms of degree $2m-1$ in $P'Q-Q'P$ cancel. A second elimination gives

$$
 \begin{aligned}
 T L_P B-tPT'B
   &=T^2J_P-T L_P D+tPT'D\\
   &= P\left[\tfrac{tT}{2}(P'J_Q-Q'J_P)
                 -\tfrac12 TD-tTD'+tT'D\right].
 \end{aligned}\tag{3}
$$

For the last equality use $TJ_P-tP'D/2=tP(P'J_Q-Q'J_P)/2$. The bracket in (3) has degree at most $4m-2$. The left side vanishes to order at least $N+a\ge4m-1$. Since $P(0)=1$, the bracket must vanish identically.

If $B$ had leading term $b t^j$ and $T$ leading term $c t^a$, the left side of (3) would have leading coefficient $bc(j+1/2-a)\ne0$ in degree $j+a$. Thus $B=0$. Now $TH=QJ_P-P L_Q H$ implies $L_Q H=J_Q$. The zero kernel of $L_Q$ gives $H_P=H_Q$. This argument needs no assumption on the rank of a matrix of consecutive recurrence equations.

By (1) the ordinary moments of $W$ now agree to all orders. Polynomial approximation on $[0,1]$ gives equality of the laws, hence equality of $A(s)$ for every $s>0$. If $P\ne Q$, then $P(-x)-Q(-x)$ has one strict sign for all sufficiently large $x$. Both polynomials are positive there. As $s\to\infty$, every argument $x=z^2(1+V^2)$ exceeds any fixed bound. The two expectations of the reciprocal square roots must then differ, a contradiction. Consequently $P=Q$. Its positive roots give the reciprocals of the nonzero $\lambda_i$ with multiplicities, and $m-\deg P$ counts the remaining zeros. This proves the theorem.

## 4. One or two free angles

For $m=1$ the first moment yields a known positive multiple of $\sqrt{\lambda_1}$ after subtracting the fixed term. For $m=2$ order the entries so $\lambda_1=b(1+r)$ and $\lambda_2=b(1-r)$, with $b\ge0$ and $0\le r\le1$. When $\mathbb E\sqrt R=0$ both entries vanish. Otherwise $b>0$ and

$$
 R=b(G_1+G_2)(1+rZ),\qquad Z=\frac{G_1-G_2}{G_1+G_2}.
$$

The sum has gamma shape one and is independent of $Z$, whose distribution is symmetric and has no atom at zero. This follows by changing variables to the sum and the proportion $G_1/(G_1+G_2)$ in the two gamma densities. Pairing $Z$ and $-Z$ shows that $\mathbb E(1+rZ)^{1/2}$ decreases strictly and $\mathbb E(1+rZ)^{3/2}$ increases strictly with $r$ on $[0,1]$, by strict concavity and strict convexity. Hence $\mathbb E R^{3/2}/(\mathbb E\sqrt R)^3$ increases strictly with $r$, independently of $b$. The ratio determines $r$ and the first moment then determines $b$. Equation (1) therefore makes $\mathbb E W$ and $\mathbb E W^3$ sufficient.

## Related results

* For the Dirichlet representation of Gaussian quadratic-form moments, including semidefinite cases, see A. L. Rukhin, [§2.2, equations (6)–(7)](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=902054#page=4). In this notation $R/(\sum_i G_i)$ is the Dirichlet average's argument with parameters $1/2$.
* The associated-function identity appears in L. Brücher, J. Franzkowski and D. Kreimer, [Appendix, equations (A.3)–(A.5)](https://arxiv.org/pdf/hep-ph/9401252#page=11), following B. C. Carlson. Their $t=-q$, $b_i=1/2$ and $z_i=\lambda_i$ give (2) after the gamma normalization. The integration-by-parts proof avoids parameter restrictions in integral representations.
* D. Batenkov and G. Binyamini [study vanishing initial moments for piecewise solutions of linear differential equations](https://arxiv.org/pdf/1302.0991#page=10). Here the two polynomials defining the differential operators can differ. Equation (3) provides an explicit bound for this family.
* S. Myroshnychenko, K. Tatarko and V. Yaskin [recover centered ellipsoids from dual volumes](https://arxiv.org/pdf/2007.08079#page=8). For positive $\lambda_i$ the spherical factor in $\mathbb E R^q$ is proportional to the dual volume of order $-2q$ for semiaxes $\lambda_i^{-1/2}$. The range $(-2,m]$ discussed after their Theorem 1 includes $-1$. The subsequent orders $-3,-5,\ldots$ in (1) lie outside that interval.
