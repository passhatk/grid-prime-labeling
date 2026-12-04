# Every planar grid graph admits a prime labeling

**Author:** Karim Serraj  
**Manuscript:** [`main.pdf`](main.pdf) (55 pages, 3 figures, 18 tables)

This repository contains the manuscript, LaTeX source, Lean 4 formal proof, and independent Python checkers proving the 2006 conjecture of Sundaram, Ponraj, and Somasundaram:

> **Theorem.** For all positive integers $m$ and $n$, the planar grid graph $P_m \square P_n$ admits a prime labeling: a bijection $f\colon V(P_m \square P_n) \to \{1, \dots, mn\}$ such that $\gcd(f(u), f(v)) = 1$ for every edge $uv$.

The complete proof is formalized and kernel-checked in Lean 4 with Mathlib (using only the standard classical axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorry`, `native_decide`, or compiler-trust axioms). All finite computations are additionally re-verified by standalone Python programs using only the standard library.

## Structure of the proof

By symmetry we assume $m \le n$. The case $m = 1$ (paths) is immediate by labeling vertices $1, 2, \dots, n$ in order. For $2 \le m \le n$ and $N = mn$, the proof splits into four overlapping regimes ($10^{25} < 2^{84}$):

| Range | Method | Section |
| :--- | :--- | :--- |
| $m = 2$ (ladders) | Explicit periodic construction modulo $210$ with transition blocks near multiples of $105$ | Section 3, Appendix A |
| $m \ge 3,\; N < 25{,}000$ | Explicit snake-order labelings from Hamiltonian paths (plus direct labelings for $4\times 5$ and $11\times 11$) | Section 4, Appendix B |
| $m \ge 3,\; 25{,}000 \le N \le 2^{84}$ | Hall's theorem via a deterministic flow reduction modulo $30$ and $1{,}831$ integer-checked certificate steps | Section 5, Appendix C |
| $m \ge 3,\; N \ge 10^{25}$ | Hall's theorem via random placement modulo $210$, a truncated sieve, and a 16th-moment bound | Section 6 |

## Repository layout

```text
main.pdf                      Compiled manuscript (55 pages)
main.tex                      Main LaTeX source
main.bbl                      Pre-compiled bibliography
references.bib                BibTeX bibliography source
artifact-facts.tex            Generated version, size, checksum, and timing macros
sections/                     LaTeX source for Sections 1–8 and Appendices A–C
generated/                    Auto-generated LaTeX tables
anc/                          Self-contained verification bundle (identical to arXiv ancillary files)
  README.txt                  Detailed verification instructions and expected outputs
  SHA256SUMS                  SHA-256 checksums for all 20 files in anc/
  measurement.json            Recorded build and checker timings
  lean/                       Self-contained Lake project (Lean 4.33.1 + Mathlib 0df444a)
    OMAStatements/S_grid_prime_labeling.lean   Formal theorem statement (1,388 bytes)
    GridPrimeLabeling.lean                     Complete formal proof (6,268 lines, 672,100 bytes)
    Check.lean                                 Statement guard and axiom audit
    LICENSE, NOTICE                            Apache License 2.0 and statement provenance
  checkers/                   Four standalone Python checkers (standard library only)
  data/                       JSON certificates for Sections 4 and 5
  tools/                      Extraction and table-generation scripts
```

## Verification

### 1. Check file integrity

```bash
cd anc
shasum -a 256 -c SHA256SUMS
```

All 20 files should report `OK`.

### 2. Verify the Lean 4 proof

Install [`elan`](https://github.com/leanprover/elan), which reads `anc/lean/lean-toolchain` and installs Lean `4.33.1`. Then run:

```bash
cd anc/lean
lake exe cache get
lake build
```

`Check.lean` verifies that `OMA.solution` has the exact type of `OMA.S_grid_prime_labeling.main` (also checked with `gridAdj` unfolded so no project-local definition needs to be trusted) and prints:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully
```

On an Apple M3 laptop (16 GB RAM) with Mathlib cached, `lake build` completes in about 5 minutes with peak memory around 5.2 GB. See [`anc/README.txt`](anc/README.txt) and Section 7 of [`main.pdf`](main.pdf) for details.

### 3. Run the independent Python checkers

Requires Python 3.8+ (standard library only). From `anc/`:

```bash
cd anc
python3 checkers/check_ladders.py
python3 checkers/check_small.py
python3 checkers/check_intermediate.py
python3 checkers/check_large.py
```

Together the four scripts run in under one minute (~33 s on an Apple M3) and exit with status `0` if and only if every assertion passes.

### 4. Compile the manuscript from source

From the repository root:

```bash
pdflatex main.tex
pdflatex main.tex
```

## AI statement and provenance

This work was produced with extensive AI assistance (proof search, Lean 4 formalization, independent cross-review, and manuscript exposition); full attribution and workflow details are stated transparently in Section 1.3 of [`main.pdf`](main.pdf). No step of the proof rests on the authority of any AI system.

The formal statement file [`anc/lean/OMAStatements/S_grid_prime_labeling.lean`](anc/lean/OMAStatements/S_grid_prime_labeling.lean) is reproduced unchanged under the Apache License 2.0; see [`anc/lean/NOTICE`](anc/lean/NOTICE) and [`anc/lean/LICENSE`](anc/lean/LICENSE) for full attribution and license details.

## License

- **Lean 4 proof, Python checkers, scripts, and data:** Copyright 2026 Karim Serraj, licensed under the [Apache License 2.0](LICENSE).
- **Third-party statement file (`anc/lean/OMAStatements/S_grid_prime_labeling.lean`):** Licensed under the Apache License 2.0 by its original authors; see [`anc/lean/NOTICE`](anc/lean/NOTICE) and [`anc/lean/LICENSE`](anc/lean/LICENSE).
- **Manuscript (`main.pdf`, `main.tex`, `sections/`, `generated/`):** Copyright 2026 Karim Serraj, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
