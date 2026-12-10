# leanleggi

Italian law, formalized in Lean 4, to find logical errors: references to articles or commi that do not exist or were repealed, and numbering faults. The first corpus is tax law (16 acts, including the eight testi unici that apply from 1 January 2027).

**Results:**
- [COVERAGE.md](COVERAGE.md): every comma in force of the 8 testi unici is encoded in `LeanLeggi/Codice/`.
- [ANOMALIE.md](ANOMALIE.md): anomalies found while encoding them.
- [FINDINGS.md](FINDINGS.md): 19 confirmed reference errors.
- [SISTEMA.md](SISTEMA.md): system-level theorems on IRPEF and sanctions.

## Layout

- `LeanLeggi/Basic.lean`: the model (`Atto`, `Articolo`, `Comma`, `Rinvio`) and the `check` function.
- `LeanLeggi/Corpus/`: generated Lean data, one file per act, plus all references (`Rinvii.lean`).
- `LeanLeggi/Findings.lean`: one theorem per faulty reference, proved by `decide`.
- `Main.lean`: the `lint` executable.
- `scripts/`: Python pipeline from Normattiva to Lean.
- `data/acts.txt`: the corpus (slug and URN). `data/akn/`: raw Normattiva XML. `data/model/`: parsed acts. `data/findings.json`: curated findings.

## Running

```sh
# Lean 4 v4.26.0 via elan
lake build               # checks all theorems (~20 s)
lake exe lint            # prints every unresolved reference

# Regenerate from Normattiva (needs access to www.normattiva.it)
python3 scripts/fetch_normattiva.py data/acts.txt data/akn 20261209
python3 scripts/akn_extract.py data/akn data/model
python3 scripts/extract_refs.py data/model data/refs.json
python3 scripts/gen_lean.py .            # -> LeanLeggi/Corpus/
python3 scripts/report.py .              # -> LeanLeggi/Findings.lean, data/findings_body.md
```

Inspired by [Logical errors in US law](https://lexifina.com/blog/logical-errors-in-us-law).
