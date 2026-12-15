# Conjecture 199 (Written on the Wall II) for all split graphs

Proof that every connected split graph G with tree(G) ≤ κ(G) + 2 has a Hamiltonian path, for every connectivity κ(G) ≥ 1.
Here tree(G) is the order of a largest induced tree and κ(G) is the vertex connectivity.
This settles the split graph case of D. Torcivia's *Conjecture 199* (Open Problem 2 asked for κ ≥ 12; κ ≤ 11 was done there).

## Current version: all κ (`paper/`, `all-kappa/`)

- [`paper/w199split.pdf`](paper/w199split.pdf) / [`w199split.tex`](paper/w199split.tex): the paper (12 pages). Small c = 3, …, 11 are checked by [`verify.py`](all-kappa/verify.py) (standard library only, output in [`verify-output.txt`](all-kappa/verify-output.txt)); c ≥ 12 is eliminated analytically by the same inequalities; κ = 1, 2 and the one-vertex graph are handled directly.
- [`all-kappa/Lean/`](all-kappa/Lean): a Lean 4 / Mathlib formalization. The main theorem is `Split199.wow199_split` in [`Final.lean`](all-kappa/Lean/Final.lean); [`Audit.lean`](all-kappa/Lean/Audit.lean) prints its type and axiom dependencies.
- [`all-kappa/Statements-A.md`](all-kappa/Statements-A.md) … [`Statements-E.md`](all-kappa/Statements-E.md): every formalized statement, grouped by stage.
- [`all-kappa/README.md`](all-kappa/README.md) (Chinese): build instructions, the model used in Lean, and how the final theorem is assembled. [`CHANGES.md`](all-kappa/CHANGES.md) lists the changes from the earlier draft.

Reproduce:

```
cd paper && pdflatex w199split.tex && pdflatex w199split.tex && cd ..
cd all-kappa
python verify.py
cd Lean && lake update && lake exe cache get && lake env python3 check.py
```

Tested with Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.

## Earlier version: κ = 12, 13, 14

The first version of this repository gave a computer-assisted proof for κ ∈ {12, 13, 14} only. Its 20-page paper, scripts and reproduction steps are preserved in tag [`v1-kappa-12-14`](https://github.com/derek1403/Conjecture-199-split-graphs/tree/v1-kappa-12-14) (old paper: [`paper/w199split.pdf` at that tag](https://github.com/derek1403/Conjecture-199-split-graphs/blob/v1-kappa-12-14/paper/w199split.pdf)). Its LP scripts remain in [`scripts/`](scripts).

## Status

Not yet peer reviewed. Comments and independent checks are welcome.

## Credits

Pin-Chen Ye (National Taiwan University). Developed with the assistance of Claude (Anthropic). The structural argument relies on the framework of D. Torcivia, github.com/davidtorcivia/conjecture-199.
