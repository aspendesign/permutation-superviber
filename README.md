# permutation superviber

Three research notes on ordinary superpermutations and an exact extremal problem for group walks. Each permutation must occur as a contiguous substring.

## Note III · Exact local replacements and verifiable strings

[Eight-page preprint](Superpermutation-Switches.pdf) · [Typesetting source](Superpermutation-Switches.typ) · [Generator, CPU and GPU searches, verification instructions](search/) · [Reproduction logs](search/evidence/)

For each of the 98 catalogued seven-symbol classes of length 5,905, replacing any interval of up to **300 letters** by a shorter string destroys coverage. At equal length, changes spanning up to 200 letters give precisely 308 edges across eight connected components. The first possible nontrivial change spans 83 letters.

For every n ≥ 5, a specified local covering problem has minimum length 2n²+n+3 and exactly five optimal spellings. Applying independent replacements to existing short words gives the following counts, even up to reversal and symbol renaming.

| Symbols | Length | Classes constructed | Repeat-free classes in this family |
| ---: | ---: | ---: | ---: |
| 7 | 5,905 | 98 | 18 |
| 8 | 46,173 | 5²⁴ × 2⁸ | 2²⁴ |
| 9 | 408,689 | 5¹⁷⁸ × 2²¹ | 2¹⁷⁸ |
| 10 | 4,034,853 | 5¹¹⁷² | 2¹¹⁷² |

These lengths and the seven-symbol catalogue are prior work. The counts give lower bounds at fixed lengths. Global minimality remains open for n = 7–10. See [data credits](search/NOTICE). Note III uses written proofs and reproducible finite searches. The Lean results below concern notes I and II.

```sh
cd search
python3 families.py 10 --repeats 1000 --out ten.txt
python3 audit.py ten.txt
```

## Note II · Sharp group bound

Read [the five-page proof](Superpermutation-Descent.pdf), [its source](Superpermutation-Descent.typ), [the group theorem](Window.lean) and [the word theorem](WindowBound.lean). For m ≥ 6 except m = 7, put s = 3m and n = s + 1. With L from note I, the refined bound satisfies

    S(n) ≥ L★(n) ≥ L(n) + ceil(s! / (r R² s⁶)) ≥ L(n) + ceil(64 s! / s¹²).

The 23-position table on page 4 gives r. Keep note I at n = 22.

| Symbols | Refined lower bound | Additional gain over note I |
| ---: | ---: | ---: |
| 19 | 128,405,663,872,118,245 | 3,399 |
| 25 | 16,157,609,068,779,159,060,331,688 | 19,178,162,492 |
| 28 | 316,181,706,933,664,775,314,617,207,782 | 31,139,642,519,828 |

An exact auxiliary result holds in every group with Xʳ = Yᑫ = 1 for r,q ≥ 3. Use steps XˣYʸ with integers x ≥ 1 and y ≥ 2(x−1), allowing no identity product on a nonempty interval of whole steps. For fixed V = ∑y, the largest possible ∑x over all such groups and walks is **r(V+1) − max(1, ceil(V/(q−1)))**. Finite permutation actions attain it. Attainment for the group problem leaves the ordinary superpermutation minimum open.

Lean proves the integer inequality in `Descent.window` and the word bound in `Descent.window_lower`. The paper proves the attainability, cycle table and rounded gain by hand. The Return modules preserve an intermediate continued-fraction argument valid at every finite depth. The matching depths in [the examples](verification/descent-examples.csv) refer to its limit, a separate column from the sharper window formula. The exact limit calculator uses the positive large root of α = r − 1/(R − 1/α). Starting from r and R the two alternating iterates decrease and stay above r−1 and R−1, so they converge to that solution.

Run `python3 continued.py 500` for the 494 applicable sizes through m = 500, `python3 continued.py --n 19` for one size and `python3 sharp_examples.py` for 5,184 finite group witnesses. The first 24 sizes include explicit finite-depth matches to the rounded limit. After `lake build`, run `bash check-return.sh` to export the new results and their dependencies, check them in NanoDa, and replay them in a fresh Lean kernel. See [the combined audit log](verification/descent-replay.log).

## Note I · Three exclusions


**Research preprint · 16 December 2026.** The main theorem is for ordinary superpermutations with contiguous occurrences. Read [the seven-page proof](Superpermutation-Bound.pdf) or [the Lean statement](AlmanacSolution.lean). [The paper source](Superpermutation-Bound.typ) is included.

For every integer m ≥ 6 let s = 3m, n = s + 1, and let B₆₅(n) denote [Bucciotti’s three-branch lower bound](https://superpermutations.com/b/65). Every covering word has length at least

    B₆₅(n) + ceil(s! / (R² s⁶)) ≥ B₆₅(n) + ceil(16 s! / s¹⁰).

Here R = 2s/7 when 7 divides s. Otherwise R = u(s−u), where 1 ≤ u < s and 7u ≡ 1 modulo s. The actual new bound L(n) on page 1 is stronger and can be evaluated directly without B₆₅. For example L(19) = 128405663872114846. The gain is a difference of lower bounds. No corresponding upper bound, exact value of S(n), or global priority is asserted.

| Symbols | New lower bound | Gain over bound 65 |
| ---: | ---: | ---: |
| 19 | 128,405,663,872,114,846 | 228,370 |
| 22 | 1,177,536,880,740,074,185,137 | 52,783,792,213 |
| 25 | 16,157,609,068,779,139,882,169,196 | 984,714,677,195 |
| 28 | 316,181,706,933,664,744,174,974,687,954 | 16,246,268,612,897,918 |

The proof rules out three patterns that would repeat a permutation along an overlap path. A second result on page 6 gives the exact maximum length in a related binary model. The main inequality and its rounded improvement were checked in Lean and NanoDa. [Verification logs](verification/) are included.

## Run the inexpensive checks

Python 3.9 or newer suffices. No third-party modules are needed. Keep assertions enabled.

```sh
python3 verify.py 500
python3 local_max.py
```

The first command tests all m from 6 through 500 and prints seven sample rows. Add `--all` after 500 for all 495 rows. It computes permutation orders by cycle decomposition, calculates the three collisions using inverse maps in chronological order, tests the display formulas on page 3 and evaluates the rational bound in two algebraic forms. The second command tests Theorem 2 by dynamic programming and constructs a literal binary witness in each of 3,000 cases. These finite tests supplement the proofs.

## Rebuild and audit the formal proof

Use Lean 4.35.0 as pinned in `lean-toolchain`. With Elan, Git and network access for the first build, run these commands from the extracted project root, preferably on Linux or WSL. The cache saves time when compiling Mathlib.

```sh
lake exe cache get
lake build
lake env lean CheckProof.lean
bash replay.sh
bash independent.sh
```

An optional extra Linux check, `bash export-replay.sh`, replays the entire export into an empty Lean kernel. The recorded run passed this export through lossless gzip compression and decompression before replay. The final two checks use tools bundled with the Linux Lean release. `replay.sh` replays the new and replaced modules in Lean’s kernel. `independent.sh` exports the listed theorems and their dependencies directly to NanoDa with an explicit axiom allowlist. This script requests a 256 MiB process stack for the large combined export. The default 8 MiB stack overflowed here. No external solver, special proof axiom or precompiled local project object is required. The full export is created on demand to keep the archive small.

The toolchain used for the recorded run was Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` on x86-64 Linux. Mathlib was pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`. In this environment the Git transport was unavailable for the dependency fetch. Each package was obtained as a GitHub archive of the commit in `lake-manifest.json` and loaded as a local path, with the matching Mathlib cache. This explains the source-kind warning in the raw logs. The distribution includes the original Git-backed manifest with the same pins. A fresh network checkout of that manifest was not attempted again. The actual upstream Lean files in `source/` and `AlmanacDefs.lean` are byte-identical to the cited upstream archive.

## Where to read the proof

- `AlmanacSolution.lean` is the revised entry point. `AlmanacSubmission.strengthened_lower` proves the all-size statement, `AlmanacSubmission.quantitative` directly gives the rounded gain over the old bound for any covering word and `AlmanacSubmission.uniform_gain` gives the simpler comparison.
- `FlankResult.lean` combines the new result with `GeneralThree.secondBound` on the remaining sizes from 13 onward and the inherited `GeneralAlt.publishedBaseline` below 13. That fallback uses Pantone from 8 through 12 and the elementary alphabet bound below 8. The wrapper makes no claim of sharpness for the other sizes.
- `FlankBound.lean` defines `Flank.lower` and proves `Flank.word_lower` for every covered alphabet. `AlmanacDefs.lean` specifies the ordinary word problem.
- `FlankGeometry.lean` proves the three exclusions and `FlankCoordinates.lean` gives the coordinate identities for arbitrary dimensions by arithmetic cases. `FlankCount.lean` and `FlankLedger.lean` count the pieces and handle the endpoints.
- `FlankCompare.lean` proves a gain for every old repetition cap r ≥ 2, including the cap in the actual previous bound. `FlankExamples.lean` certifies the four new lower bounds on page 1 and evaluates the older transfer at the specified parameters. At n = 28 the prior cap 27 follows from the cycle calculation on page 5 and is checked separately in Python.
- The asymptotic calculation and the exact finite extremal problem on page 6 have written proofs. They are separate from the formal certificate. The local binary model omits other geometric restrictions and does not claim all extremizers occur on actual paths.

## Evidence and provenance

The `verification/` directory includes the Lean statement and axiom audit, kernel and NanoDa output, CPU check results, and the inherited provenance table. `SHA256SUMS` records every other tracked file. Run `sha256sum -c SHA256SUMS` from this directory to verify the listed files.

The upstream project is [Bruno Bucciotti, Haruhi_problem, revision d02b43b](https://github.com/Whov/Haruhi_problem/tree/d02b43bac4d60f4e546e176a00d728bef137ea7a), as checked for Almanac entry 65. It builds on work by Jaehun Jung, Jay Pantone, Jakub Halfar and contributors. All 192 files under `source/` are unchanged. See `NOTICE`, `LICENSE`, `licenses/` and `verification/source-provenance.tsv`. This package changes the entry point and Lake targets and adds the Flank, Return and Window modules, audit scripts, tests and notes. The displayed upstream attribution refers to the earlier work. The new argument and draft were developed with OpenAI ChatGPT at Ava’s request. This is an independent research preprint. It has not been submitted to or reviewed by the Superpermutation Almanac.
