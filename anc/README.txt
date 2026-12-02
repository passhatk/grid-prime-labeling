Ancillary files for the paper

    Every planar grid graph admits a prime labeling


This directory contains

  * the formal proof of the main theorem (Theorem 1.2) in Lean 4;
  * four Python programs that repeat, independently of Lean, the finite
    verifications on which the proofs of the paper rely;
  * the data read by these programs;
  * the scripts that produced the data and the tables of the paper.

Section 7 of the paper explains what has been verified and how the formal
proof is related to the text.  This file gives the commands, the expected
output, and the measured running times.


1. Contents
-----------

  README.txt                  this file
  SHA256SUMS                  SHA-256 checksums of all other files
  measurement.json            the measured runs quoted below and in the paper

  lean/                       the formal proof (a Lake project)
    lean-toolchain            selects Lean 4.33.1
    lakefile.toml             pins Mathlib at the commit
                              0df444a360eaa60ab8c11dca51a86af692955474
    lake-manifest.json        pins the libraries on which Mathlib depends
    OMAStatements/S_grid_prime_labeling.lean
                              the formal statement (1,388 bytes)
    GridPrimeLabeling.lean    the formal proof (672,100 bytes, 6,268 lines)
    Check.lean                statement guard and axiom audit
    LICENSE, NOTICE           license and origin of the statement file

  checkers/
    check_ladders.py          Section 3 and Appendix A   (m = 2)
    check_small.py            Section 4 and Appendix B   (mn < 25,000)
    check_intermediate.py     Section 5 and Appendix C   (25,000 <= mn <= 2^84)
    check_large.py            the numerical inequalities of Section 6
                                                         (mn >= 10^25)

  data/
    small_grid_certificates.json      read by check_small.py
    intermediate_certificates.json    read by check_intermediate.py

  tools/
    extract_small.py          writes data/small_grid_certificates.json
    extract_intermediate.py   writes data/intermediate_certificates.json
    tables_intermediate.py    writes the tables of Section 5 and Appendix C
    artifact_facts.py         writes the versions, sizes, checksums and
                              timings that Section 7 quotes

The Python programs use only the standard library.  They were run with
Python 3.15; math.isqrt and math.comb require Python 3.8 or later.


2. The formal proof
-------------------

The statement.  The file lean/OMAStatements/S_grid_prime_labeling.lean defines
the adjacency relation gridAdj of the m x n grid and states the theorem

    main : for all natural numbers m and n there is a bijection
           f : Fin m x Fin n -> Fin (m * n) such that f p + 1 and f q + 1
           are coprime whenever gridAdj m n p q holds.

Section 7.1 of the paper reproduces the Lean text.  In this file the theorem
carries the placeholder proof `sorry`; the file only fixes the statement.  It
is the statement file against which the proof was written, included here
without any change.  The comment at its head is not part of the statement.
The statement file is not the work of the author of the paper: it was
published on 28 November 2026 in a public repository of open problems with
formal statements, under the Apache License 2.0.  The files lean/NOTICE and
lean/LICENSE give its origin and the license.

The proof.  The file lean/GridPrimeLabeling.lean imports the statement file
and ends with

    theorem OMA.solution : type_of% @OMA.S_grid_prime_labeling.main := ...

so that the type of OMA.solution is, by construction, the type of the theorem
`main`.  The file contains no `sorry`, no `axiom` and no `native_decide`.  All
finite verifications are instances of `decide +kernel` (74 of them), that is,
they are evaluated by the Lean kernel itself.

The proof file was prepared to be checked, not to be read: it is the result
of merging and compacting the development, and most auxiliary declarations
carry short generated names.  The paper is the exposition of the proof.
Section 4 of this file lists the declarations that correspond to the main
statements of the paper.

The check.  The file lean/Check.lean imports the proof and

  (1) checks that OMA.solution has the type of the stated theorem, with all
      names resolved from the root namespace;
  (2) checks that OMA.solution proves the statement written out in full,
      with gridAdj replaced by its definition;
  (3) prints the axioms on which OMA.solution depends.

Repeating the verification.  Install elan, the Lean version manager; it reads
lean/lean-toolchain and installs Lean 4.33.1.  Then run, in the directory
lean/,

    lake exe cache get
    lake build

The first command fetches Mathlib and the libraries it depends on, at the
pinned commits, and downloads compiled files for them.  The second command
checks the statement file, the proof file and Check.lean.  Its output is

    warning: OMAStatements/S_grid_prime_labeling.lean:23:8: declaration uses `sorry`
    warning: GridPrimeLabeling.lean:960:69: exponent 17334 exceeds the threshold 256, ...
    warning: GridPrimeLabeling.lean:2640:228: Unused tactic linter: ... does nothing
    info: Check.lean:40:0: 'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
    Build completed successfully (8711 jobs).

apart from progress lines; the number of jobs may differ.  The three warnings
are expected and harmless: the first is the placeholder proof in the statement
file, the second says that the elaborator does not expand the number 2^17334
that occurs in an intermediate step, and the third is a style remark about a
tactic that has no effect.  The decisive line is the fourth one.  The axioms
propext, Classical.choice and Quot.sound are the three standard axioms of
classical reasoning in Lean.  A proof that used `sorry`, directly or through
the placeholder of the statement file, would depend on sorryAx; a proof that
relied on compiled code (`native_decide`) would depend on Lean.ofReduceBool
and Lean.trustCompiler.

Time and memory.  One run of `lake build` on a laptop with an Apple M3
processor (8 cores) and 16 GB of memory, with Mathlib already compiled and no
build products of this project present, gave

    wall-clock time                  311 s   (statement file 36 s, proof
                                              file 238 s, Check.lean 32 s)
    maximum resident set size        5.19 GB (5,186,420,736 bytes)

In two other runs on the same machine the proof file took 203 s and 217 s,
and the maximum resident set size was between 4.7 GB and 5.7 GB.  The details
are recorded in measurement.json.  The download step (`lake exe cache get`) is
not part of these measurements.


3. The checkers
---------------

Run from this directory:

    python3 checkers/check_ladders.py
    python3 checkers/check_small.py
    python3 checkers/check_intermediate.py
    python3 checkers/check_large.py

Each program prints what it verifies and exits with status 0 if and only if
every check has passed.  On the machine described above they took 6.1 s,
25.5 s, less than 0.1 s and 1.1 s.  Many of the checks are `assert`
statements; the programs therefore refuse to run under `python3 -O`, which
would skip them.

check_ladders.py builds the list L(n) of Section 3.2 from its definition and
verifies

  (1) the description of the sets W and J by congruences (Section 3.2);
  (2) the seam conditions of Lemma 3.4, for k < 5000;
  (3) the facts (R1)-(R5) used in the proof of Proposition 3.7;
  (4) Lemma 3.6(a)-(c) for the pairs that do not belong to a chain: the
      conditions listed in Appendix A (Tables A.1 and A.2 and the three
      congruences) and, directly, the parities and all greatest common
      divisors for all blocks with s < 400;
  (5) Lemma 3.6(d),(e), and that no entry of a block exceeds N, for s < 400;
  (6) Lemma 3.5, for all multiples c < 84,000 of 105 that are not divisible
      by 11 and all t <= 4;
  (7) that the lists of Theorem 3.8 for n <= 3 and the lists L(n) for
      4 <= n <= 3000 are valid cross lists, and that L(n) is a valid cross
      list for 378 further values of n <= 139,762, near which the chains
      change;
  (8) that Tables 3.1 and 3.2, as printed in the paper, define the blocks
      with which the program works.

For (8) the program reads the LaTeX source of Section 3.  It looks for the
file sections/ladders.tex two directories above checkers/, which is where
that file is in the source of the arXiv submission; `--paper FILE` names
another location.  If the file is not found, check (8) is skipped and the
program says so.  The last three lines of the output are

    Tables 3.1 and 3.2 as printed in the paper define the blocks used here (s < 60): True
    the lists of Theorem 3.8 (n <= 3) and L(n) (4 <= n <= 3000) are valid cross lists: True []
    L(n) is a valid cross list at 378 further values of n near which the chains change (n up to 139762): True []

Options: `--max B` extends the direct test (7) to n <= B, `--show n` prints
L(n), `--paper FILE` is explained above, and `--tex DIR` writes the rows of
Table 3.3 and of Tables A.1 and A.2.

check_small.py treats the 91,088 pairs (m, n) with 3 <= m <= n and
mn < 25,000 as in the proof of Theorem 4.7.  For each pair except (4, 5) and
(11, 11) it constructs a Hamiltonian path of the graph Gamma_m (or of
Gamma_n, for the transposed grid) and verifies that it is a permutation
with the required prime sums; by Theorem 4.2 this gives a prime labeling.
The path comes

  * from the rule and the parameters recorded in
    data/small_grid_certificates.json, for the 2,551 pairs that this file
    lists with one of the rules 1-6 of Proposition 4.6;
  * from rule 1, applied to (m, n) with parameters found by search, for the
    88,498 pairs that the file does not list;
  * from the file itself, for 37 pairs (Table B.2).

For (4, 5) and (11, 11) the file contains a prime labeling (Table B.1),
which is checked edge by edge.  For all pairs with mn <= 2500 and for the 37
explicit paths the program also builds the labeling of Theorem 4.2 and tests
every edge of the grid.  Finally it verifies the statements of Remark 4.8:
by an exhaustive search over all parameters, none of the six rules applies
to any of the 39 pairs without a rule, in either orientation, and Gamma has
no Hamiltonian path for (4, 5) and (11, 11); it also counts the pairs to
which rule 1 applies.  The program prints the number of pairs settled by
each method (Table 4.1) and ends with

    rule 1 applies to (m, n) for 88707 pairs, and to (m, n) or (n, m) for 89920 pairs
    Remark 4.8: no rule applies to the 39 pairs without a rule, in either orientation: True
                (control: the same search finds the recorded rule for the listed pairs with at most 80 columns: True)
    Remark 4.8: no Hamiltonian path for (4,5) and (11,11), in either orientation: True
    labelings built and verified edge by edge (mn <= 2500, and the 37 explicit paths): 6258
    Hamiltonian paths verified for 91086 pairs, explicit labelings for 2 pairs: True []

Options: `--data FILE`, `--full B` (edge-by-edge test for mn <= B),
`--tex DIR` (rows of Tables 4.1, B.1 and B.2).

check_intermediate.py recomputes the moment table (Table 5.2), checks that
the fifteen intervals form a chain from 25,000 to 2^84, and evaluates the
fifteen certificates of Proposition 5.14 in integer arithmetic, as specified
in Appendix C.  A certificate file that does not have the format described
in Appendix C.1 is rejected.  The program prints one line per interval and
ends with

    ALL CHECKS PASSED

An optional argument names a certificate file other than
data/intermediate_certificates.json.

check_large.py recomputes the numerical inequalities that are used in
Section 6, in the order of the text: the two finite products in the proof of
Lemma 6.6 in exact rational arithmetic, all others in decimal arithmetic
with 60 digits.  An inequality that depends on N is evaluated at N = 10^25;
that it then holds for all larger N is shown in the paper.  For Lemma 6.4
the script also evaluates both sides for N = 10^k, 25 <= k <= 3000, as a
plausibility check.  It ends with

    All checks passed.


4. The paper and the formal proof
---------------------------------

Declarations of lean/GridPrimeLabeling.lean that correspond to statements of
the paper (see also Table 7.1):

    Theorem 1.2                        OMA.solution
    the cases m <= 1; symmetry         gridPrime_zero_left, gridPrime_one_left,
                                       gridPrime_symm, gridPrime_le   (private)
    Theorem 3.8 (ladders)              GridPrimeT1.tier1_main
    Theorem 4.7 (small grids)          GridPrimeT4.tier4_main
    Lemma 2.1 and inequality (2.1)     Sh.grid_labeling_of_hall,
                                       Sh.two_hop_card_le_sixteen
    Lemma 2.2 (a)-(c)                  Tier3.gridAdj_colIdx_diff_le,
                                       Tier3.card_U_slice_sub_V_slice,
                                       Tier3.nbrs_cross_le_two
    Corollary 2.5                      Tier3.global_flow_hall_reduction4
    Corollary 2.6                      GridPrimeT2.b9
    Lemma 5.3, conditions (5.4)-(5.6)  Tier3.checkPrimeBounds,
                                       Tier3.prime_bounds_sound
    Lemma 5.10                         Tier3.exactCoverR3_sound
    Proposition 5.14                   Tier3.r1, ..., Tier3.r15 (the data),
                                       Tier3.r1_ok, ..., Tier3.r15_ok (private)
    Theorem 5.1 (intermediate grids)   Tier3.tier3_main
    Theorem 6.1 (large grids)          GridPrimeT2.tier2_main

The namespaces follow the sections of the paper: Sh (Section 2), GridPrimeT1
(Section 3), GridPrimeT4 (Section 4), Tier3 (Section 5), GridPrimeT2
(Section 6); the final section of the file, Tier0, treats m <= 1 and the
symmetry in m and n and combines the four theorems.

The bounds for the prime counting function (Lemma 5.2), Hall's theorem and
the bounds for log 2 are not proved in the proof file; they are theorems of
Mathlib (Chebyshev.pi_ge, Chebyshev.pi_le_log4_mul_div,
Finset.all_card_le_biUnion_card_iff_existsInjective', Real.log_two_gt_d9,
Real.log_two_lt_d9).  Section 7.3 of the paper lists the differences between
the text and the formal proof.


5. Data and tables
------------------

The two files in data/ were extracted from the proof file:

    python3 tools/extract_small.py lean/GridPrimeLabeling.lean data/small_grid_certificates.json
    python3 tools/extract_intermediate.py lean/GridPrimeLabeling.lean data/intermediate_certificates.json

Running these commands again reproduces the two files exactly.  The checkers
do not use the proof file; they read only the data.

The tables of the paper were produced by

    python3 checkers/check_ladders.py --tex DIR      (Tables 3.3, A.1, A.2 and the list of pairs in Appendix A)
    python3 checkers/check_small.py --tex DIR        (Tables 4.1, B.1, B.2)
    python3 tools/tables_intermediate.py data/intermediate_certificates.json DIR
                                                     (Tables 5.1, C.1-C.5)

and the file artifact-facts.tex, from which Section 7 takes all versions,
sizes, checksums and timings, by

    python3 tools/artifact_facts.py > artifact-facts.tex


6. Checksums
------------

SHA-256 checksums of the statement file and of the proof file:

    5bec17a0cf1547e3cb128e7e7fbd9d7fd0232a2d220414fd1c32a51229652e03  lean/OMAStatements/S_grid_prime_labeling.lean
    79d43f25b719d81630d0de948ff2f70ab5f3fa2c023c81d1cc69e9f8eb4aeb94  lean/GridPrimeLabeling.lean

The file SHA256SUMS lists the checksums of all files; `shasum -a 256 -c
SHA256SUMS` (or `sha256sum -c SHA256SUMS`), run in this directory, verifies
them.
