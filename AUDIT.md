# Proof audit

The [original question](https://arxiv.org/abs/2608.24245) (Marek Szykuła, *EPTCS* 451, 2026, Section 2.3, Conjecture 6) asks whether the compress-with-another threshold $\mu(M, q)$ is bounded by $O(n)$ across all strongly connected synchronizing $n$-state deterministic finite semiautomata. The [frozen formal target](Research/Question.lean) states the uniform linear bound `Research.Question` (definitionally equivalent to `Research.LinearCompressWithAnotherConjecture` in [`Research/Definitions.lean`](Research/Definitions.lean)) over all $n \ge 2$ and finite alphabet sizes $k$.

## What the checker establishes

The full build, exact-target typecheck, axiom audit, and kernel replay pass under pinned `leanprover/lean4:v4.29.1` (`Init`/`Std` only). `scripts/verify.py` verifies:

1. Exact SHA-256 hashes of `Research.lean` and all `14` modules under `Research/` against [`proof-manifest.json`](proof-manifest.json).
2. Zero `Mathlib` imports, zero custom `axiom` declarations, and zero occurrences of `sorry`, `sorryAx`, or `native_decide`.
3. `Research.not_question : ¬ _root_.Research.Question` and `Research.A0245_Epoch9TabuCountermodels61To70.corankOne_cwa_quarter_square` as genuine `.thmInfo` theorem declarations whose recursive axiom dependencies lie strictly within `[propext, Classical.choice, Quot.sound]`.
4. Standalone `leanchecker` kernel replay of `Research`.

[Verification summary](verification/result.json) · [Build log](verification/build.log) · [Exact target & axioms](verification/exact-target.log) · [Kernel replay](verification/kernel-replay.log)

## Scope separation between Lean theorems and paper proofs

- **Full automaton formalization (`M_d_star`, `A0242`–`A0244`):** The binary clock-and-spent-list family $M_d^*$ of order $n^*(d) = 12d^2 + 9d + 1$ is constructed explicitly as `M_d_star d hd : Automaton (nStar d) 2`, with kernel-verified strong connectivity (`M_d_star_stronglyConnected`) and synchronization (`M_d_star_synchronizing`) for all $d \ge 1$, sub-Bellman step inequality (`Psi_inv_step`) and lower bound $\mu(M_d^*, P) \ge 3d^3 + 3d^2 + 4d + 3$ (`not_mergesWithAnother_P_lt_muP`) for all $d \ge 3$, and unconditional refutation `Research.not_question` via $d = 4C + 3$. Sharpness of $d \ge 3$ ($\mu(M_1^*, P) = 12 < 13$, $\mu(M_2^*, P) = 45 < 47$) and matching upper-bound witness $w^* = b\,a^{m+1}\,(b\,a^{m-3d})^d\,b$ are checked in [`scripts/check_paper_counts.py`](scripts/check_paper_counts.py).
- **Trimmed-funnel $\frac{1}{8\sqrt{2}}\,n^{3/2}$ family (`M_d^{**}`, Section 4 & `A0244`):** The variational optimality argument showing $C(\alpha, \beta) \le \frac{1}{8\sqrt{2}}$ and the transition analysis of the trimmed-funnel family $M_d^{**}$ ($R = 2d+1, L = d+1, |I| = |E| = m - d$, $n^{**}(d) = 8d^2 + 8d + 4$, $\mu^{**}(d) = (m - d + 1) + (dW + 1) = 2d^3 + 3d^2 + 3d + 3$) are presented in Section 4 of the paper and verified by exact pair-automaton BFS in `scripts/check_paper_counts.py` (and across $294{,}329$ `Inv_d` pairs for $3 \le d \le 8$), while Lean formalizes the exact all-$d$ polynomial domination identity $128\,\mu^{**}(d)^2 = n^{**}(d)^3 + 384d^4 + 1792d^3 + 2304d^2 + 1920d + 1088 > n^{**}(d)^3$ (`trimmed_funnel_finite_d_domination`) together with the $6$-state, $3$-letter two-scale collapse witness `M_tabu70` (`tabu70_two_scale_clock_linear_collapse`).
- **Exact zero-error $\lfloor n^2 / 4 \rfloor$ corank-one bound (`A0244`–`A0245`):** Fully formalized in Lean for all $n \ge 2$, $k \ge 1$, and any strongly connected synchronizing `Automaton n k` satisfying `MaxCorankOneLetters M` (`maxCorankOne_cwa_quarter_square`) or `CorankOneLetters M` (`corankOne_cwa_quarter_square`).
