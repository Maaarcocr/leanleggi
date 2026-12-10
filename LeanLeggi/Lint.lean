import LeanLeggi.Corpus

/-!
# Lint: resolve every extracted reference against the corpus

`faults` is the list of references that do not resolve.  These are
*candidates*: the extractor finds patterns, not errors, so each one is read
against the official text before it is reported in `FINDINGS.md`.
-/
namespace LeanLeggi
open Corpus

def faults : List (Rinvio × Fault) :=
  rinvii.filterMap fun r => (check corpus r).map (r, ·)

/-- Every act in the corpus has unique article numbers and unique comma
numbers inside each article. -/
def numerazione : List (String × Bool) :=
  corpus.map fun a => (a.slug, a.numerazioneUnivoca)

/-- Articles whose plain commi are not numbered 1..n. -/
def lacune : List (String × List String) :=
  (corpus.map fun a => (a.slug, a.lacuneNumerazione)).filter (·.2 ≠ [])

end LeanLeggi
