# Radial projection and a four-point Fermat–Weber inequality

We prove the endpoint $t=1$ of [Paradox's MathOverflow question 516643](https://mathoverflow.net/questions/516643/directional-cocoercivity-of-a-four-point-fermat-weber-functional), characterize equality and give a computable interval ending at $1$ on which the inequality holds. The key estimate compares the sum of four vectors to the sum of their unit directions. All vectors belong to a real inner product space.

## 1. Radial projection

Take four nonzero vectors $y_i$. Write $d_i=\|y_i\|$, $z_i=y_i/d_i$, and $S=\sum_i z_i$. Assume that opposite inner products agree,

$$
\langle y_1,y_2\rangle=\langle y_3,y_4\rangle,\quad
\langle y_1,y_3\rangle=\langle y_2,y_4\rangle,\quad
\langle y_1,y_4\rangle=\langle y_2,y_3\rangle.
$$

If $\langle y_1,S\rangle\le 0$, then

$$
\boxed{\left(\sum_i d_i^2\right)\|S\|^2\le 4\left\|\sum_i y_i\right\|^2.}
$$

**Equality holds exactly when all four lengths are equal.** This is [FourPointWeber.radial_projection](Solution.lean). By relabeling, any one nonpositive row sum in the Gram matrix of the $z_i$ suffices.

This hypothesis allows linearly independent vectors. For example, take the Gram matrix of the $y_i$ with diagonal $(1,4,4,4)$ and all off-diagonal entries $-4/5$. This matrix is $H-(4/5)\mathbf{1}\mathbf{1}^T$ with $H=\operatorname{diag}(9,24,24,24)/5$. It is positive definite by Cauchy–Schwarz since $(4/5)\mathbf{1}^TH^{-1}\mathbf{1}=17/18$. The first row sum after normalization is $1-3(2/5)=-1/5$.

## 2. Proof of the projection bound

Put $K=\sum_i d_i^2/4$, $P=\prod_i d_i$ and $D=K^2-P$. For each partition $1j\mid k\ell$ of the four indices into pairs, write

$$
A=d_1d_j,\qquad B=d_kd_\ell,\qquad
p=\langle z_1,z_j\rangle,\qquad q=\langle z_k,z_\ell\rangle.
$$

Then $Ap=Bq$, $AB=P$ and $A+B\le 2K$. The last inequality follows by adding the squares of two differences of lengths. Therefore

$$
D-(K-B)^2=B(2K-A-B)\ge0,
$$

and direct expansion gives

$$
K\big((K-A)p+(K-B)q\big)=Dp+(K-B)^2q.
$$

The three values of $p$ sum to $\langle z_1,S\rangle-1\le -1$. At most one is positive, since each is at least $-1$. Each $q$ has the same sign as its partner $p$ and satisfies $q\le 1$. Thus the sum of the three correction terms $(K-B)^2q$ is at most $D$. The three terms $Dp$ sum to at most $-D$. Adding the identities and dividing by $K>0$ gives

$$
K\sum_{i<j}\langle z_i,z_j\rangle \le
\sum_{i<j}\langle y_i,y_j\rangle.
$$

The diagonal terms satisfy $K\sum_i\|z_i\|^2=\sum_i\|y_i\|^2$. Expanding the squared norms proves the inequality.

For equality, if all $d_i$ coincide the result is immediate. Otherwise $D>0$ by strict arithmetic–geometric mean applied to the squared lengths. If all $p$ are nonpositive, all three correction terms are nonpositive and their sum is strictly below $D$. If one $p$ is positive, both others are strictly negative. Equality would force the positive correction term to reach $D$, which requires $A+B=2K$. This means $d_1=d_j=a$ and $d_k=d_\ell=b$, with $a\ne b$. In the other partitions $B=ab<K=(a^2+b^2)/2$, so their correction terms are strictly negative. This rules out equality.

## 3. Endpoint inequality

Suppose $\|x_i\|=1$ for $1\le i\le4$, $a_i\ge0$, $\sum_i a_i=1$ and $\sum_i a_ix_i=0$. Set $v=\sum_i x_i$ and assume $2x_i\ne v$ for every $i$. Define $y_i=2x_i-v$ and $S=\sum_i y_i/\|y_i\|$. Then [FourPointWeber.weber_endpoint](Solution.lean) gives

$$
\boxed{\|S\|\le\|v\|,\qquad \|S\|=\|v\|\iff v=0.}
$$

Indeed, expansion gives $\sum_i\|y_i\|^2=16$ and $\sum_i y_i=-2v$. For complementary pairs $ij$ and $k\ell$ both inner products equal

$$
2\langle x_i,x_j\rangle+2\langle x_k,x_\ell\rangle.
$$

To find a suitable row, observe that

$$
2a_i\le\sum_j a_j(1+\langle x_j,x_i\rangle)=1.
$$

The coefficients $b_i=1-2a_i$ are nonnegative, sum to two and satisfy $\sum_i b_i y_i=0$. Taking the inner product with $S$ gives at least one nonpositive row. Applying Section 1 proves the bound.

If equality holds, the four squared lengths are equal and hence all equal to $4$. Expanding $\|2x_i-v\|^2=4$ yields $4\langle x_i,v\rangle=\|v\|^2$. Averaging with the original weights $a_i$ gives $v=0$. The converse follows from the bound.

## 4. An explicit interval

Use the notation and assumptions of Section 3. Let

$$
M=2\|v\|\left(1+\sum_i\|2x_i-v\|^{-1}\right),
\qquad
\varepsilon=
\begin{cases}
1 & v=0,\\
(\|v\|-\|S\|)/M & v\ne0 .
\end{cases}
$$

Then $0<\varepsilon\le1$ and [FourPointWeber.weber_interval](Solution.lean) proves that whenever $1-\varepsilon\le t\le1$,

$$
\boxed{\left\|\sum_i\frac{2x_i-tv}{\|2x_i-tv\|}-(1-t)v\right\|\le t\|v\|.}
$$

The case $v=0$ follows directly. Otherwise Section 3 gives a positive numerator and $M\ge 2\|v\|$. All denominators are nonzero. Indeed $\sum_i b_ix_i=v$ gives $\|v\|\le 2$, so $\|tv\|<2$ for $0\le t<1$, and the endpoint is covered by hypothesis.

For the proof, put $N(u)=u/\|u\|$ for $u\ne0$ and $N(0)=0$. If $w\ne0$, then

$$
\|w\|(N(u)-N(w))=(u-w)+(\|w\|-\|u\|)N(u)
$$

gives $\|N(u)-N(w)\|\le 2\|u-w\|/\|w\|$. Use $u=2x_i-tv$, $w=2x_i-v$ and sum. The left side of the claimed inequality is at most

$$
\|S\|+(1-t)\|v\|\left(1+2\sum_i\|2x_i-v\|^{-1}\right).
$$

This is at most $t\|v\|$ precisely when $(1-t)M\le\|v\|-\|S\|$, as required.

For $F(y)=\sum_i\|2x_i-y\|$ in Euclidean space, the gradient increment is $\delta(t)=v-\sum_i N(2x_i-tv)$. The norm bound above is equivalent by squaring to $\|\delta(t)\|^2\le2\langle\delta(t),tv\rangle$. The original question asks for every $t\in[0,1]$. For $v\ne0$ the argument leaves the rest of the interval unresolved.

## 5. Verification and attribution

Run **lake build Solution Challenge** with Lean 4.35.0 and the pinned Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. [Solution.lean](Solution.lean) contains the three proofs. [Challenge.lean](Challenge.lean) contains the same statements with intentional proof holes for comparison. [comparator.json](comparator.json) lists the declarations and permitted axioms. Lean uses the total normalization function $N$ and assumes avoidance of collisions only at the endpoint. The Gram matrix example, the noncollision observation for earlier times and the gradient interpretation provide context outside the three formal statements.

Ranbaixin directs and maintains this project. OpenAI Codex with GPT-6.3 Astra developed the projection argument from earlier project notes, wrote the Lean proofs and drafted this text.

## Palomar review

This clarification refers to [the reviewed commit](https://github.com/Ranbaixin/four-point-weber/tree/5ce6e4c3fe9e27b7ef8ceaddb0006282b31584a1). The Lean proofs and submission metadata are unchanged.

## Offline verification before submission

The separate local Comparator run checked `FourPointWeber.radial_projection`, `FourPointWeber.weber_endpoint`, `FourPointWeber.weber_interval` in `Solution.lean` (SHA-256 `f2d3b3f76bab1b294f4e667635cad1cd86b55e2257737cbb1243b347d8c43f23`). All six kernels accepted the solution. Palomar’s own run recorded acceptance by Lean’s default kernel, con-ron and NanoDa.

| Local kernel | Result |
|---|---|
| Lean default | Accepted |
| Lean paranoid | Accepted |
| lean4lean | Accepted |
| nanoda | Accepted |
| con-leche | Accepted |
| con-ron | Accepted |

The retained pre-submission Comparator log has SHA-256 `41cc031e1ca2f34e10015cc3a05ea97d699e86d66ff385b759548fcf2409965c`. The exact [submitted source](https://github.com/Ranbaixin/four-point-weber/blob/5ce6e4c3fe9e27b7ef8ceaddb0006282b31584a1/Solution.lean) is pinned to commit `5ce6e4c3fe9e27b7ef8ceaddb0006282b31584a1`. The log digest identifies our local run. It is separate from the service verification record.
