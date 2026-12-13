# Two obstructions to global existence for self-adjoint equations on time scales

John M. Davis · December 12, 2026

[PDF](paper/reciprocal-regularity-45.pdf) · [LaTeX](paper/reciprocal-regularity-45.tex) · [Lean source](Reciprocal45.lean) · [Axiom audit](audit.txt)

Two counterexamples to Bohner and Peterson’s Theorem 4.5 use the time scale [−1,0] ∪ [1,∞) and an interior initial point. In the first example a positive rd-continuous coefficient has a reciprocal with no finite left limit, and the prescribed initial data admit no global solution. In the second example the reciprocal is rd-continuous and a global solution exists in the AFTS quasi-derivative domain. Its delta derivative jumps at zero, and no solution for those data belongs to the printed domain.

## Build the Lean proof

Install elan and Git. From the repository root, run

```sh
lake exe cache get
lake build
lake env lean Reciprocal45.lean
```

The toolchain selects Lean 4.36.0. The manifest pins [AFTS](https://github.com/timescales-lean/TimeScales/tree/28a1f47482f58a00d91088b7914eacc8bb51e6c1) and its dependencies. The last command prints the dependencies of the eight audited declarations. Compare them with [audit.txt](audit.txt). Each reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Compile the PDF

With pdfLaTeX and the amsart, amssymb, geometry, and hyperref packages installed, run

```sh
cd paper
pdflatex -halt-on-error reciprocal-regularity-45.tex
pdflatex -halt-on-error reciprocal-regularity-45.tex
```

## Licenses

The Lean source is licensed under [Apache-2.0](LICENSES/Apache-2.0.txt). The paper and LaTeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
