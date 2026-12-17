# Omitting a word from a two-valued circuit

Jiachen Ren · Southwest Petroleum University, China

[ORCID](https://orcid.org/0009-0003-6606-5413)

From the extracted root, run the following command three times to typeset the article and resolve its cross-references.

    pdflatex -halt-on-error outputs/omission/omission.tex

The arXiv bundle places the TeX file at the top level and the rest in anc/. Keep the directory tree intact. In the supplement root or in anc/ run the following commands with Python 3.9 or later, Lean 4.12.0 and built mathlib4 v4.12.0.

    python -B -X utf8 outputs/omission/verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
    python -B -X utf8 outputs/omission/check_roots.py

The [proof guide](outputs/omission/README.md) explains the statements, their hypotheses and the written arguments for running time and class consequences.

The author's text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The author's Lean sources and other code are licensed under the [Apache License 2.0](LICENSE). Third-party material retains its original notices and terms.
