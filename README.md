# crx-erdos-881: Erdős Problem 881

Paper: [*Erdős Problem #881 has a negative answer at order 17*](paper/erdos-881-paper.pdf) ([TeX](paper/erdos-881-paper.tex)), Max Guillabert (CRX) and C. Camelo (University of Warwick), 4 December 2026. arXiv: [2612.07791](https://arxiv.org/abs/2612.07791).

Lean 4 proof that the answer to [Erdős Problem 881](https://www.erdosproblems.com/881) is no.

Author: Max Guillabert, Co-founder, [CRX](https://crxfx.com).

Two-page proof note: [`paper/erdos-881-note.pdf`](paper/erdos-881-note.pdf).

- `Challenge.lean`: the statements, over Mathlib alone.
- `Solution.lean`: their proofs. `Erdos881/`: the development.
- `erdos_881_counterexample`: a set `A` that contains `0`, is an asymptotic basis of order 17, and
  such that `A \ B` is not an asymptotic basis of order 18 for any infinite `B ⊆ A`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Prior work

- `k = 1`: yes (immediate). `k = 2`: yes, Bruce Lee, Lean, 08 Nov 2026 ([Formal Conjectures PR #7858](https://github.com/google-deepmind/formal-conjectures/pull/7858)).
- The question is formalised as `erdos_881` in Formal Conjectures (Srijan Roy, PR #1351).
- A post of 03 May 2026 in the erdosproblems.com thread (user Svyable) claims a negative answer for every `k ≥ 2`. Replies report major gaps, and the `k = 2` result contradicts it at `k = 2`. This development is independent of that post.

## Use of AI

The construction, the proof and the Lean code were found and written by AI systems (Claude models, Anthropic) in a research process run by [CRX](https://crxfx.com). On 3 December 2026 C. Camelo checked an earlier note of the proof and the Lean files by hand.
