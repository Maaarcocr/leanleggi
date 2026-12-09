import LeanLeggi

open LeanLeggi

def showFault : Fault → String
  | .articoloInesistente => "articoloInesistente"
  | .articoloAbrogato => "articoloAbrogato"
  | .commaInesistente => "commaInesistente"
  | .commaAbrogato => "commaAbrogato"

def main : IO Unit := do
  IO.println s!"references: {Corpus.rinvii.length}"
  IO.println s!"unresolved: {faults.length}"
  for (slug, ok) in numerazione do
    unless ok do IO.println s!"numbering fault in {slug}"
  for (slug, arts) in lacune do
    IO.println s!"numbering gap in {slug}: articles {arts}"
  for (r, f) in faults do
    let c := match r.comma with | some c => s!", comma {c}" | none => ""
    IO.println s!"{showFault f}\t{r.sito.atto} art. {r.sito.art} c. {r.sito.comma}\t-> {r.atto} art. {r.art}{c}"
