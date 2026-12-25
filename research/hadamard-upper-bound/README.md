# A Hadamard upper bound for the quadratic sign minimum

Let $F_n$ be the unnormalized minimum in Ivanisvili’s question. Lean proves $F_m/m^{3/2}\le 1/2$ at every order $m=2^{a+1}12^b$ for $a,b\ge0$. The proof uses symmetric trace-zero sign matrices at orders 2 and 12. The order-12 matrix is the two-block construction from the symmetric conference matrix on six points. The matrix entries, symmetry, trace and orthogonality are checked by the kernel. Tensor products preserve the needed identities.

For each sign vector $x$, a symmetric trace-zero sign matrix $H$ gives $2\sum_{i<j}H_{ij}x_ix_j=x^{\mathsf T}Hx$. Orthogonality and Cauchy–Schwarz give $|x^{\mathsf T}Hx|\le m^{3/2}$. The Lean result applies this inequality in the exact finite minimax expression. [Original question](https://mathoverflow.net/questions/413935) · [Monotonicity and square subsequences](https://github.com/lean4human/L4H-20261224-230405-4079-QuadraticSignMinimaxLimit/issues/2)

## Consequence for the full sequence

An elementary argument using the verified finite bound gives $\limsup_n F_n/n^{3/2}\le1/2$. The fractional parts of $b\log_2 12$ are dense, since $\log_2 12$ is irrational. Given $\varepsilon>0$, finitely many of those fractional parts suffice to find a value in any circular interval of length $\varepsilon$. For all sufficiently large $n$, choose one of those finitely many exponents $b$ and a positive integer $a+1$ such that

$$
\log_2 n\le a+1+b\log_2 12 <\log_2 n+\varepsilon.
$$

The corresponding matrix order $m$ lies in $[n,2^\varepsilon n)$. The unnormalized minimum $F_n$ is monotone by restriction and averaging over the two signs of the removed coordinate, as in the linked issue. Hence $F_n/n^{3/2}\le 2^{3\varepsilon/2}/2$. Letting $\varepsilon$ decrease to zero proves the limsup bound. Convergence still requires a matching lower bound or another argument.

## Replay

Use the admitted target and the pinned Lean 4.35.0 and Mathlib environment. Put `lean/targets/proposition/Target.lean`, `SignMinimaxHadamard.lean` and `HadamardOrders.lean` in a clean directory on `LEAN_PATH`. Compile the files in that order with `lean --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean`. Run `leanchecker HadamardOrders`. The axiom audit reports `propext`, `Classical.choice` and `Quot.sound` for the endpoint theorem.

The original proof and explanation are available under CC BY 4.0.
