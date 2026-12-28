# Long intervals in the edge spectrum of C4-saturated graphs

[Typeset manuscript](../output/pdf/saturation-intervals.pdf) · [Standalone TeX](saturation-intervals.tex) · [Project overview](../README.md) · [Audit](../lean/Audit.lean) · [Recorded rebuild](../verification/full.txt) · [Sources and attribution](../references/README.md)

This is a private working draft dated 27 December 2026. No authors or affiliations have been assigned. AI tools assisted with the research, formalization, programs and writing. The work has not been submitted or externally reviewed. Before any public use, check attribution, the current literature, the mathematical arguments and the disclosure requirements of the intended venue.

## Results and scope

The finite interval beginning at order 3393, the classical minimum, the universal bound on successive sizes, the recursion, the split threshold, the complete split spectrum in Section 9 and the two-field construction are formalized in Lean. The asymptotic statements use the prime number theorem. Section 11 uses external extremal and stability results of He, Ma and Yang, Sun, and Yang and Yu. The full spectrum of unrestricted saturated graphs remains undetermined. At order 4177 the split class gives precisely 135224 through 135308 edges. The unrestricted interval begins at 6263 and reaches at least 135308.

## Rebuild the proof

Run the commands from the project directory containing `lean/`, `paper/` and `tools/`. The recorded run used Lean 4.36.0, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Python 3.12. The package contains the toolchain selector, dependency manifest and local proof sources. The compiler, dependencies and build caches are external.

For an existing checkout, set `C4_PROJECT` to the directory containing `.lake/packages` for the pinned project. Optionally set `C4_LEAN` to the Lean binary. Run the following command, or use `& .\verify.ps1` on Windows.

~~~text
python -B -X utf8 tools/verify.py
~~~

This checks the toolchain and all nine Git revisions, compiles each project module with warnings as errors, and inspects the output from `#print axioms`. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. Use `--lean-only` to skip the finite Python checks. On a newly provisioned machine, the alternative Lake route is to enter `lean/`, retain the pinned manifest and run `lake exe cache get`, `lake build` and `lake env lean Audit.lean`. Provisioning may require network access.

## Reproduce the finite examples

~~~text
python -B tools/check.py
python -B tools/check_poles.py
python -B tools/check_gaps.py
python -B tools/check_extend.py
python -B tools/check_runway.py
python -B tools/check_split.py
python -B tools/check_triples.py
python -B tools/triples.py 64 16 24
python -B tools/runway.py 4177 135308 --check
python -B tools/runway.py 4218 135666
python -B tools/runway.py 4225 135725 --check
~~~

The last four commands construct actual graphs and check every vertex pair. For large examples, use `python -B tools/runway.py 281487861809153 562975723618302 --compact` to obtain a compact description. The older single-field and grouped constructions remain independently reproducible in `tools/spectrum.py` and `tools/poles.py`.

## Typeset the paper

The TeX source contains its own references. With a populated local Tectonic bundle and an existing `output/pdf/` directory, run

~~~text
tectonic -C --untrusted -o output/pdf paper/saturation-intervals.tex
~~~

The `-C` flag restricts Tectonic to cached resources. Alternatively run XeLaTeX twice. The PDF is supplied for reading without a TeX installation.
