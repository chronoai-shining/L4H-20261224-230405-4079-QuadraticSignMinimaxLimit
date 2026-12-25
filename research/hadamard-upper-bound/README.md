# A Hadamard upper bound for the quadratic sign minimum

Let $F_n$ be the unnormalized minimum in Ivanisvili’s question. Lean proves $F_m/m^{3/2}\le 1/2$ at every order $m=2^{a+1}12^b$ for $a,b\ge0$. The proof uses symmetric trace-zero sign matrices at orders 2 and 12. The order-12 matrix is the two-block construction from the symmetric conference matrix on six points. The matrix entries, symmetry, trace and orthogonality are checked by the kernel. Tensor products preserve the needed identities.

For each sign vector $x$, a symmetric trace-zero sign matrix $H$ gives $2\sum_{i<j}H_{ij}x_ix_j=x^{\mathsf T}Hx$. Orthogonality and Cauchy–Schwarz give $|x^{\mathsf T}Hx|\le m^{3/2}$. The Lean result applies this inequality in the exact finite minimax expression. [Original question](https://mathoverflow.net/questions/413935) · [Monotonicity and square subsequences](https://github.com/lean4human/L4H-20261224-230405-4079-QuadraticSignMinimaxLimit/issues/2)

## Consequence for the full sequence

Lean proves $\limsup_{n\to\infty} F_n/n^{3/2}\le 1/2$ in `SignMinimax.limsup_le_half`. Multiplicative density of the orders $2^{a+1}12^b$ and monotonicity of $F_n$ carry the finite inequality to the entire sequence. The proof checks that the logarithm ratio is irrational by reducing a proposed rational equality to $12^u=2^v$ for positive integers $u,v$. The density of integer linear combinations of the two logarithms then gives an arbitrarily small positive step. A fixed nonnegative offset absorbs all negative coefficients needed for the bounded number of steps used to approximate any sufficiently large logarithm.

For every positive tolerance, the resulting order lies between a large input and that input multiplied by a factor arbitrarily close to one. The formal result includes the transfer through the denominator $n\sqrt{n}$ and the final limsup inequality. Convergence remains open.

Sneiderman’s research draft supplies the Hadamard argument and the use of nearby orders. The monotonicity proof reuses the opening post of the topic issue. [Research draft](https://github.com/Robby955/mo-413935-research/blob/bc7206c82f0eae586bc1b2a97275d2ecba597001/paper/strict_bounds.tex) [Topic issue](https://github.com/lean4human/L4H-20261224-230405-4079-QuadraticSignMinimaxLimit/issues/2)

## Replay

Use the admitted target and the pinned Lean 4.35.0 and Mathlib environment. Put the topic environment and the current directory on `LEAN_PATH`. Compile the original target and the six modules in dependency order.

```sh
lean -j1 --trust=0 -DwarningAsError=true -o Target.olean ../../lean/targets/proposition/Target.lean || exit
for module in Abstract Restriction SignMinimaxHadamard HadamardOrders HadamardDensity HadamardTail; do
  lean -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit
done
leanchecker -v HadamardTail
```

The endpoint theorem uses `propext`, `Classical.choice`, and `Quot.sound`. Codex (GPT-6) formalized the density and the transfer to the full sequence. Original proof and explanation are available under CC BY 4.0.
