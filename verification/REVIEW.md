# Proof and verification crosswalk

## Source interpretation

The target is [ICALP 2026 article 142](https://doi.org/10.4230/LIPIcs.ICALP.2026.142), §5 Open Problem 2 on p. 142:21. The growth and cost model is in §2. There is a single universal existence question for ℓ-systems; it does not require a hardness assumption. We do not treat the preceding, separate matroid algorithm question here.

- **Rank ratio:** compare the largest size to the smallest in every restriction. The example holds for this substantive direction despite the inverse ratio printed in the prose. Empty restrictions present no division issue.
- **Growth:** constant nonnegative rational vectors are within the requested domain. A distribution on actual legal cuts certifies convex-hull membership. Neither a capacity relaxation nor an assumed marginal-frequency condition on the sought schedule is substituted.
- **Time:** after the first t cuts, age counts the most recent consecutive misses. The pre-cut height on day t+1 is (age + 1) times the rate. The displayed missed-run formula and operational pre-cut definition differ by one growth increment. Both optima diverge.
- **Quantifiers:** for a proposed f take B=f(2), k=2B+1. The same finite instance works against every infinite sequence, even after skipping an arbitrary prefix. The positive-integer domain in the source is sufficient: the proof only uses f(2). There is no requirement that a hypothetical schedule be periodic or deterministic.

## Crosswalk to the seven modules

| File | Checked role |
| --- | --- |
| [Plant](../lean/Plant.lean) | Nonempty finite hereditary systems, restriction maximality by arbitrary supersets, rational mixtures on the entire power set, product and omission rule. |
| [Locks](../lean/Locks.lean) | For each legal A, D times the number of blocked points plus a nonempty-set indicator is at most the size of A. This implies the restriction estimate. |
| [Colours](../lean/Colours.lean) | Any k legal cuts miss a point; k+1 cuts suffice. The child-cover construction has a spare index because the child size is at least k+1 at depth k. |
| [Deck](../lean/Deck.lean) | Point-indexed symmetric maximum cuts, common degree, nonnegative slack for the chosen rate. |
| [Mixing](../lean/Mixing.lean) | Actual weights including any leftover mass at the empty cut, plus the converse by averaging. |
| [Season](../lean/Season.lean) | Arbitrary starting blocks, periodic upper bound including the period boundary and the initial prefix. |
| [Unbounded](../lean/Unbounded.lean) | Full family, size estimates and exact heights. The universal negative answer is `Thicket.System.no_function`; `counter` covers both time conventions at once. |

The code directly proves the size bounds and the density inequality used in the construction. The PDF also evaluates the size and rank recurrences, derives the fractional covering interpretation and expresses the size asymptotics in logarithms. Those consequences are elementary deductions from the recurrences, not separately named kernel theorems.

## Independent checks

- A fresh build from only the seven sources and pinned dependency cache reproduced all 22 reports (21 using `propext`, `Classical.choice`, `Quot.sound`, one using only `propext` and `Quot.sound`). It did not reuse project build files. No placeholders or added axioms.
- [states.py](states.py) computes exact statistics over all 3^n labelled pairs I ⊆ S by disjoint state aggregation. It tracks occupancy, validity and the ability to add one legal point in S. The parent needs a second empty child only when starting a previously empty child. Counts and extremal slacks combine by addition across disjoint alternatives and by multiplication of counts and addition of slacks across independent factors. For ordered covers, it aggregates by the support of the tuple and checks that the intersection of child supports is empty. This counts all covers, allowing overlapping, empty and duplicate cuts. Direct enumeration cross-checks the first-level tables for D=2,3,4. The largest state-aggregated instance has 21,845 labelled points. Long counts are fingerprinted only at output.
- [literal.py](literal.py) independently enumerates actual tuple labels and all incidence entries (up to 3,280 × 3,280), tests the omission rule in every subtree, checks the rational mixture point by point, and simulates two full periods of the partition schedule, including the transition between them.
- The two scripts were replayed separately and their stdout matched the supplied logs byte for byte. Timing metadata in Lake output may differ on another machine. These are computational safeguards, not replacements for the universal proof or a claim of external peer review.
