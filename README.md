# Distinct unions of disjoint pairs for every n ≥ 2t + 1

This [Palomar](https://palomar-registry.org/) entry gives a Lean 4 proof of the exact maximum size
of a family of $t$-element sets whose disjoint pairs have distinct unions.

The original question in [Erdős problem #643](https://www.erdosproblems.com/643)
concerns each fixed $t \ge 4$ and all sufficiently large $n$.
[Huang, Ma and Yang](https://arxiv.org/abs/2609.37744) settled that question.
[Yilin Liu](https://github.com/icekylinx/jsp-000523-proof) did so independently.
The theorem here covers **every** $t \ge 4$ and **every** $n \ge 2t+1$.

The Lean proof establishes only the maximum size. It does not prove uniqueness
or classify the extremal families. **No human expert has checked the text.**

## Statement

Let $H$ be a family of $t$-element subsets of an $n$-element set. Suppose that
whenever $A,B,C,D \in H$ satisfy

$$A \cap B = C \cap D = \varnothing, \qquad A \cup B = C \cup D,$$

either $A=C$ and $B=D$, or $A=D$ and $B=C$. Call such a family admissible.
For $t \ge 4$ and $n \ge 2t+1$, the greatest possible value of $|H|$ is

$$\binom{n-1}{t-1}+\left\lfloor\frac{n-1}{t}\right\rfloor.$$

The forcing threshold on the problem page is one larger. It is the least
size that forces two different disjoint pairs with the same union. The
restriction on $t$ matters. For $t=3$ the displayed formula fails for
infinitely many $n$.

In Lean, `Erdos643.exact_formula` uses `Fin n` for the vertices and
`Finset (Finset (Fin n))` for the family. The two parts of `IsGreatest`
say that some admissible family has the displayed size and that every
admissible family has at most that size. Division in `ℕ` gives the floor.

## Construction and upper bound

Fix a point $x$. Take the full star of all $t$-sets through $x$ and add
as many pairwise disjoint $t$-sets avoiding $x$ as possible. The star
contributes the binomial term and the disjoint sets contribute the floor.
For example, with $t=4$ and $n=9$ the star has 56 members. Splitting the
other eight points into two blocks of four brings the total to 58.

To see why the construction works, consider a union of two disjoint members.
If the union omits $x$, both members are blocks of the matching. If the union
contains $x$, it contains one matching block and only $t-1$ other points
away from $x$. In either case the union determines the blocks it contains
and hence the pair. This construction gives the witness in `Furedi.lower`.

The upper bound uses induction on the size of the ground set. Write $M$
for the displayed number. A key step is to find, in any admissible family
of size $M$, a point through which at most one star member is missing.
A larger family contains an admissible subfamily of size $M$. The same
point still has at most one missing star member in the larger family.
The counting bound in `Furedi.small_missing_bound` then rules out a size
above $M$. The proof of the key step splits into ranges of $t$ and $n$.

## Layout

| Module | Role |
| --- | --- |
| `Challenge` | States the theorem using Mathlib and leaves its proof open. |
| `Solution` | Proves the same statement from `erdos643_all_n`. |
| `Erdos643Exact` | Imports the full development through `Erdos643Exact.Bridge`. |
| `Erdos643Exact.Basic` and `Erdos643Exact.Lower` | Define admissibility and prove the constructions. |
| `Erdos643Exact.Intersections` and `Erdos643Exact.Middle` | Reduce the upper bound to finding the point used in the induction. |
| `Erdos643Exact.Ge32`, `Ge10`, `Ge9` through `Ge4` | Prove the upper bound for successively wider ranges of $t$. |
| `Erdos643Exact.Bridge` | Applies `Furedi.lower` and `Furedi.upper_ge_4` to the full set of vertices. |

The internal predicate `Furedi.Admissible` only asks for $A=C$ or $A=D$.
Once one member of a disjoint pair is known, removing it from the union
recovers the other member. The bridge uses `Furedi.partner_eq` for this
step. Conversely, either alternative in the challenge gives the equality
needed for admissibility.

## Checking

The package uses Lean v4.35.0 and Mathlib v4.35.0. Run

```bash
lake exe cache get
lake build
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

The files depend on each other in a long chain, so the build takes about ten minutes. The challenge and solution are
separate targets with the same theorem name. The challenge has one
intentional proof placeholder. The solution imports only the proof
development and its Mathlib dependencies.

To inspect the axioms, compile a separate Lean file containing

```lean
import Solution
#print axioms Erdos643.exact_formula
```

The Comparator configuration lists one theorem and permits only
`propext`, `Classical.choice` and `Quot.sound`. Submissions to Palomar go through the form at
https://submit.palomar-registry.org/.

## Source and port

The [source repository](https://github.com/tunaovul/erdos643-uniform/tree/0e9edfd)
contains the written arguments, reports and the Lean v4.33.1 proof. The
numerical assertion here is the size formula in Theorem 3 of that work.
The source uses $k$ for the parameter called $t$ here.

The port adds Lean module headers and public imports. It updates 97 uses
of conditional lemmas and one Mathlib import for the real numbers. A new
bridge states the maximum directly with `IsGreatest`, so the package has
no dependency on formal-conjectures.

GPT-6.3 Astra found the proofs and wrote the original Lean development.
Claude sessions reviewed the written arguments, prepared the source text,
and connected the original Lean proof to formal-conjectures. GPT-6.3 Astra
also made this port and drafted its documentation, and Claude checked them. The reviews of the text were by AI models.

## References

- Z. Füredi, *Hypergraphs in which all disjoint pairs have distinct unions*,
  Combinatorica 4 (1984), 161–168.
- H. Huang, J. Ma and T. Yang, *Extremal hypergraphs without generalized
  4-cycles* (2026), [arXiv:2609.37744](https://arxiv.org/abs/2609.37744).
- Y. Liu, *Extremal uniform hypergraphs with distinct unions of disjoint
  edges*, manuscript of 27 September 2026
  ([Lean package](https://github.com/icekylinx/jsp-000523-proof)).
- L. Zhang, *Extremal 3-uniform hypergraphs without generalized 4-cycles*
  (2026), [arXiv:2610.34038](https://arxiv.org/abs/2610.34038).

## Licence

The code is available under the Apache License 2.0. See `LICENSE`.
