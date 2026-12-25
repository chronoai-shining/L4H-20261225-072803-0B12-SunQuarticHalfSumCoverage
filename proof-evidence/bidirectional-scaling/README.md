# Exact scaling for Sun's A349661

Lean proves a bijection between the ordered representations at $n$ and $16n$. The map sends $(x,y,z,w)$ to $(2x,4y,4z,w+2)$. Reducing the doubled equation modulo $32$ forces every representation at $16n$ to have $2\mid x$, $4\mid y$, $4\mid z$, and $w\ge 2$. These conditions make the reverse map well defined. Consequently the representation counts satisfy $a(16n)=a(n)$, and positivity for all positive inputs is equivalent to positivity on inputs with $16\nmid n$.

The same file identifies exactly when the doubled equation has a solution modulo $32$. The right column describes $n\bmod 16$.

| Exponent | Feasible residues |
| --- | --- |
| $w=0$ | All except $0,4,8,12$ |
| $w=1$ | $2$ through $15$ |
| $w=2$ | All except $6,7$ |
| $w\ge 3$ | $0$ through $13$ |

The original positivity question remains open. Inputs with residues $14$ and $15$ modulo $16$ can only use $w\le 2$ in an exact representation. Each of these three exponent choices passes the modulo-$32$ test for both residues.

## Replay

Use Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, as pinned by the topic. From this directory, place the topic environment and the current directory on `LEAN_PATH` and run the following commands.

```sh
lean -j1 --trust=0 -DwarningAsError=true -o Target.olean ../../lean/targets/proposition/Target.lean
lean -j1 --trust=0 -DwarningAsError=true -o HalfSumScaling.olean HalfSumScaling.lean
leanchecker -v HalfSumScaling
```

The admitted baseline is `e349bb71df03da1fe5d6d708170b2e1196ee149e`. This contribution uses Sun's statement and the previously posted forward scaling. Codex (GPT-6) proved the forced divisibility, inverse, and residue table in Lean. Original additions are offered under CC BY 4.0.
