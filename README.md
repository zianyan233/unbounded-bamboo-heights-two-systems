# Unbounded Bamboo Heights in 2-Systems

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25133659.svg)](https://doi.org/10.5281/zenodo.25133659)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Preprint, December 2026

[Read the paper](paper/main.pdf) · [TeX](paper/main.tex) · [Formal theorem](lean/Unbounded.lean) · [Verification notes](verification/REVIEW.md)

## Result

**No function of ℓ alone bounds the optimal height** in combinatorial bamboo garden trimming on ℓ-systems. This answers [Mendoza-Cadena, Merino, Nielsen and Schewior, ICALP 2026, §5, Open Problem 2](https://doi.org/10.4230/LIPIcs.ICALP.2026.142) ([full version, Open Problem 6.2](https://arxiv.org/abs/2602.11826v2)).

For each depth k, there is a **2-system** with all growth rates equal to 1/2 and optimal height exactly **(k + 1)/2**. The alternative convention counting only missed days gives k/2, still unbounded. For any integer D ≥ 2 the construction can even guarantee D|S| ≤ (D + 1)|I| for every inclusion-maximal independent subset I of every restriction S, with constant growth rate 1 − 1/D.

The construction starts from one point. Replace an n-point instance by Dn + 2 disjoint copies. A legal cut must be legal inside each copy and leave at least one whole copy untouched. This forces a new cut in any minimum cover. A separate bound on the points blocked by a partial cut prevents small maximal sets, even in arbitrary restrictions.

This is an existence counterexample for the class of ℓ-systems. It does not settle Open Problem 1 on implementing matroid schedules or determine the sharp worst-case growth in n for 2-systems.

## Reproduce

With Python 3.10+ (standard library only), from this directory:

```sh
python3 -B verification/states.py
python3 -B verification/literal.py
```

For the formal proof, use Lean 4.33.1 and Mathlib v4.33.1, pinned in [lean/](lean/):

```sh
cd lean
lake exe cache get
lake build Thicket
```

The seven Lean modules prove the universal statements, not just finite test cases. The [clean replay](verification/lean.log) has 22 axiom reports using only standard axioms. The [restriction and cover counts](verification/states.log) and [explicit incidence checks](verification/literal.log) are independent finite tests. The manifest covers all distributed files other than itself.

## Citation and status

This is a preprint, not a peer-reviewed publication. AI assistance was used for the arguments, formal proofs, checks and exposition. See [CITATION.cff](CITATION.cff) and the [MIT license](LICENSE).
