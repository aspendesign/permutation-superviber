# Superpermutation search and certificates

Read [note III](../Superpermutation-Switches.pdf) and [data credits](NOTICE). Run these commands in this directory with Python 3.11 and assertions enabled. Standard Python and a C11 compiler suffice for all proofs. GPU support is optional.

## Generate actual words

```sh
python3 families.py 7 --all --out seven.txt
python3 families.py 8 --index 2026 --out eight.txt
python3 families.py 9 --repeats 123 --out nine.txt
python3 families.py 10 --repeats 1000 --out ten.txt
python3 audit.py ten.txt
```

Each symbol is one digit. Indices start at zero. A repeat is an occurrence of an already covered permutation. The generator varies independent sites in mixed radix, first site changing fastest. The seven-symbol output matches the 98 [known classes](https://github.com/jhalfar/superpermutations/tree/507371d10375cd0906c3b0c0033f22a81136dd7b/ties). The larger families are constructive lower bounds on class counts at the given lengths. Their global minimum lengths are unknown.

For n ≤ 5 use the same --all command with the desired n. For n = 6 run `python3 catalog.py --canonical` to download the pinned archive, check the decompressed hash and verify the 45,116 existing representatives. They cover 32,483,520 labeled words. The function `catalog.labelled` streams them. Allow about 28 GB if writing all of them. This checks coverage and the published list, leaving the original completeness proof to the [upstream project](https://github.com/jhalfar/superpermutations/tree/507371d10375cd0906c3b0c0033f22a81136dd7b/words/n6).

## Verify the families

```sh
cc -std=c11 -O3 -march=native replay.c -o replay
python3 five.py --replay ./replay
python3 families.py --check --replay ./replay
./replay 5 | sort -u
```

The first two Python commands compare independent searches in opposite directions, including all required small cases. The final command solves the unrestricted five-symbol instance up to length 153. The C program prints representative paths, so remove duplicate strings. The checks can be run offline. Files under data are XZ-compressed JSON where indicated. Each block gives a zero-based offset and a key into its template table. Each template supplies the normalized optimal strings. The checker recomputes coverage, all optima at the given cost, repeat polynomials, non-overlap and reversal witnesses. Discovery of the sites is unnecessary for verification.

## Reproduce the seven-symbol result

```sh
cc -std=c11 -O3 -march=native -DENUMERATE seven.c -o seven_all
cc -std=c11 -O3 -march=native seven.c -o seven
python3 intervals.py 200 32 >jobs200
./seven_all <jobs200 >enum200.log
python3 closure.py 200 32 enum200.log --ties --csv moves.csv
cmp moves.csv evidence/moves.csv
python3 threshold.py
python3 intervals.py 300 24 >jobs300
./seven <jobs300 >width300.log
python3 closure.py 300 24 width300.log
```

For parallelism run `./seven 0 6` through `./seven 5 6` on the same input and pass all six output paths to closure.py. Never interpret an interrupted search as exhaustive. To inspect saved results faster, decompress evidence/enum200.log.xz and use evidence/width300.log. These logs need a fresh enumeration for independent verification. There are 308 undirected edges and eight components. Each oriented row in evidence/moves.csv indexes the words in seven.txt, starting at zero.

## Explore beyond contiguous edits

```sh
python3 fetch.py
cc -std=c11 -O3 -march=native exchange.c -o exchange
./exchange 7 seeds/0021.txt 3 11 0 0 0 6 1 0 0 50000 >example.log
python3 audit.py example.log --hit 0 --save trial.txt
python3 runner.py --workers 16 --until 2027-01-01T00:00:00-06:00 --out run
```

Replace the example deadline with the intended end time. The fetch step uses the Almanac and Halfar's pinned repository. Run with a fresh output path or resume an existing queue. Place an empty STOP file in that output directory to stop early. Progress, completions, interruptions and verified candidates are recorded separately. CPU searches rotate through n = 7–10, then deepen n = 7. Individual jobs have time, output and memory limits.

The C arguments after the seed specify maximum new edge cost, maximum cycle length, endpoint mobility (0 fixed, 1 movable end, 2 both), reversal flag, occurrence choice (0 first, 1 last, larger for seeded sampling), paired cycle cap, positive budget, low and high root indices (0 0 for full), and tie output cap. Exchange cycles reassign successors. Prefix cost bounds and reverse distances prune paths. Contracting uncut intervals rules out disconnected cycles. Logs contain cuts in the selected occurrence order. For the discovery pass on W-0080, W-0270 and W-0381 use parameters `3 5 0 0 0 0 0 0 0 50000`. Cluster overlapping changed intervals, then solve the fixed-end problems exactly.

For a separate NVIDIA worker, install numpy and pyopencl in the Python environment and run `python3 gpu.py --until 2027-01-01T00:00:00-06:00 --out gpu-run` with an appropriate deadline. The OpenCL kernel samples fixed-end single exchanges up to 39 cuts on seven and eight symbols. It records improvements and samples deep ties starting at nine cuts. Buffers cap both kinds of hits per batch. The Python verifier reconstructs unique retained words. STOP works in the GPU directory as well. Both workers pause on battery on Windows. Neither exploratory search establishes global optimality.
