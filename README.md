# Superlinear compress-with-another threshold in binary synchronizing automata

**Zhuang Mengjin**, National University of Singapore · zhuang_mengjin@u.nus.edu

We refute Marek Szykuła's uniform linear *compress-with-another* conjecture (**Conjecture 6**) in pure-`Std` Lean 4.29.1 (`Research.not_question : ¬ Research.Question`), give a sharper $\frac{1}{8\sqrt{2}}\,n^{3/2}$ binary trimmed-funnel clock family, and prove an exact zero-error $\lfloor n^2 / 4 \rfloor$ upper bound across all strongly connected synchronizing automata whose letters have corank at most $1$.

[LaTeX manuscript](paper/compress_with_another.tex) · [Paper build instructions](paper/README.md) · [BibTeX](paper/references.bib) · [Formal question](Research/Question.lean) · [Refutation & quarter-square core](Research/A0244_QuestionRefutationAndQuarterSquare.lean) · [Corank-one theorem & master settlement](Research/A0245_Epoch9TabuCountermodels61To70.lean) · [Proof audit](AUDIT.md)

## Original question & contemporary context

Marek Szykuła, [*Synchronizing Automata: Open Problems*](https://arxiv.org/abs/2608.24245), *EPTCS* 451 (2026), pp. 33–47 (`arXiv:2608.24245v2`), Section 2.3, Conjecture 6, p. 36.

For a state $q$ in an $n$-state deterministic finite semiautomaton $M = (Q, \Sigma, \delta)$, the *compress-with-another threshold* $\mu(M, q)$ is the minimum length of a word $w \in \Sigma^*$ such that $\delta(p, w) = \delta(q, w)$ for some distinct initial state $p \neq q$. Conjecture 6 asked whether $\mu(M, q) \le O(n)$ holds uniformly across all strongly connected synchronizing automata.

On December 20, 2026, Seth Douglas and Nidhal Mghirbi ([Zenodo `10.5281/zenodo.25461657`](https://doi.org/10.5281/zenodo.25461657), *finite.works*, explicitly marked *"Lean: None"*) independently gave a written binary refutation of order $12d^2 + 9d + 1$ with threshold $3d^3 + 3d^2 + 4d + 3 \sim \frac{1}{8\sqrt{3}}\,n^{3/2}$. This repository provides:

1. **First machine-checked refutation in pure-`Std` Lean 4.29.1 (`685` lines across `A0242`–`A0245`, zero `Mathlib`):** Formalizes the binary clock-and-spent-list family `M_d_star` ($n^*(d) = 12d^2 + 9d + 1$), proves strong connectivity and synchronization for all $d \ge 1$, proves $\mu(M_d^*, P) \ge 3d^3 + 3d^2 + 4d + 3$ for all $d \ge 3$ via a forward-closed syntactic invariant `Inv_d` and a loop-free $O(1)$-branch sub-Bellman potential `Psi_inv`, and refutes every linear constant $C > 0$ at $d = 4C + 3$.
2. **Sharper $\frac{1}{8\sqrt{2}}\,n^{3/2}$ binary trimmed-funnel family (`+22.47%`) & variational ceiling:** Re-optimizing the clock aspect ratio to $(R, L) = (2d+1, d+1)$ with trimmed funnels $|I| = |E| = m - d$ yields $M_d^{**}$ of order $n^{**}(d) = 8d^2 + 8d + 4$ and threshold $\mu^{**}(d) = 2d^3 + 3d^2 + 3d + 3 > \frac{1}{8\sqrt{2}}(n^{**})^{3/2}$ for every $d \in \mathbb{N}$ (`trimmed_funnel_finite_d_domination`, smallest superlinear crossover $n^{**}(4) = 164, \mu^{**}(4) = 191$), matching the variational ceiling of single-cycle clock-and-spent-list automata, while `M_tabu70` formalizes $3$-letter two-scale clock collapse.
3. **Exact zero-error $\lfloor n^2 / 4 \rfloor$ theorem for `(Max)CorankOneLetters`:** Proves $\mu(M, q) \le \lfloor n^2 / 4 \rfloor$ for all $n \ge 2, k \ge 1$ strongly connected synchronizing automata whose letters have corank $\le 1$ (`maxCorankOne_cwa_quarter_square`), eliminating the $+ O(n^{5/3})$ cover error of Xinping Su's general $\frac{n^2}{4} + O(n^{5/3})$ bound (`hexagon:2612.02740v1`) in the corank-one regime of Szykuła's still-open Conjecture 8.

## Summary of machine-checked guarantees

| Guarantee | Bound / Statement | Lean source |
| --- | --- | --- |
| Refutation of Szykuła Conjecture 6 | `¬ Research.Question` & `¬ LinearCompressWithAnotherConjecture` | [`A0244`](Research/A0244_QuestionRefutationAndQuarterSquare.lean), [`A0245`](Research/A0245_Epoch9TabuCountermodels61To70.lean) |
| Binary family `M_d_star` ($n^* = 12d^2+9d+1$) | `StronglyConnected` & `Synchronizing` for all $d \ge 1$ | [`A0242`](Research/A0242_SharpRidgeClockAutomaton.lean) |
| Sub-Bellman lower bound on `M_d_star` | $\mu(M_d^*, P) \ge 3d^3 + 3d^2 + 4d + 3$ for all $d \ge 3$ (attained by $w^*$) | [`A0243`](Research/A0243_SubBellmanCoreInequalities.lean), [`A0244`](Research/A0244_QuestionRefutationAndQuarterSquare.lean) |
| Trimmed-funnel $\frac{1}{8\sqrt{2}}\,n^{3/2}$ domination | $128\,\mu^{**}(d)^2 = n^{**}(d)^3 + 384d^4 + 1792d^3 + 2304d^2 + 1920d + 1088 > n^{**}(d)^3$ | [`A0244`](Research/A0244_QuestionRefutationAndQuarterSquare.lean) |
| Exact corank-$\le 1$ upper bound ($\forall n \ge 2, k \ge 1$) | $\mu(M, q) \le \lfloor n^2 / 4 \rfloor$ (zero lower-order error, tight at $n = 2, 3$) | [`A0245`](Research/A0245_Epoch9TabuCountermodels61To70.lean) |
| $3$-letter two-scale clock collapse (`Tabu #70`) | Strongly connected synchronizing $6$-state, $3$-letter witness merging in $2$ steps | [`A0245`](Research/A0245_Epoch9TabuCountermodels61To70.lean) |

## Reproduce

Install `elan` and Python 3. The pinned Lean `v4.29.1` project uses only bundled `Init` and `Std` (zero external dependencies).

~~~sh
lake build
python scripts/verify.py
python scripts/check_paper_counts.py
~~~

The verifier checks the SHA-256 source manifest (`proof-manifest.json`), confirms zero `Mathlib` imports and zero forbidden tokens (`sorry`, `sorryAx`, `native_decide`, custom `axiom`), verifies the exact closed negated target `¬ Research.Question` and the corank-one quarter-square theorem against the frozen problem definitions, audits recursive axiom dependencies (allowing only `propext`, `Classical.choice`, and `Quot.sound`), and runs `leanchecker --fresh` over the import closure.

## Citation

~~~bibtex
@misc{zhuang2026superlinear,
  author = {Zhuang Mengjin},
  title  = {Pure-Std Lean 4.29.1 Refutation of the Linear Compress-With-Another Conjecture, a $\frac{1}{8\sqrt{2}}\,n^{3/2}$ Sharp-Ridge Clock Family, and an Exact $\lfloor n^2/4 \rfloor$ Corank-One Bound},
  year   = {2026},
  note   = {\url{https://github.com/LJT-TCS/superlinear-compress-with-another}}
}
~~~
