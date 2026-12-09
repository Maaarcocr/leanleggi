import LeanLeggi.Codice.Iva.Art078_085
/-!
# TU IVA (D.Lgs. 10/2026), artt. 1–85: anomalies checked against the text

Each theorem states, over the encodings, an anomaly listed in `ANOMALIE.md`
(or found in review) and confirmed on the Normattiva text of 9 Dec 2026.
-/
namespace LeanLeggi.Codice.Iva.AnomalieA
open LeanLeggi.Codice LeanLeggi.Codice.Iva

/-! ## Artt. 61 c. 1 c) and 63 c. 3: «rettifica della detrazione di cui all'articolo 57» -/

/-- Subjects of the articles on deduction (artt. 56–60), from their headings:
56 «Detrazione», 57 «Percentuale di detrazione», 58 «Esclusione o riduzione
della detrazione per alcuni beni e servizi», 59 «Rettifica della detrazione»,
60 «Detrazione per gli enti non commerciali». -/
inductive TemaDetrazione
  | detrazione | percentualeDetrazione | esclusioneRiduzione | rettificaDetrazione
  | entiNonCommerciali
  deriving DecidableEq, Repr

/-- What each of artt. 56–60 regulates. -/
def temaArticolo : Nat → Option TemaDetrazione
  | 56 => some .detrazione
  | 57 => some .percentualeDetrazione
  | 58 => some .esclusioneRiduzione
  | 59 => some .rettificaDetrazione
  | 60 => some .entiNonCommerciali
  | _ => none

/-- Article cited by art. 61 c. 1 c): «le disposizioni concernenti la rettifica
della detrazione, di cui all'articolo 57, continuano ad applicarsi nei
confronti della società beneficiaria». -/
def rinvioArt61c1c : Nat := 57

/-- Article cited by art. 63 c. 3: «la revoca non è ammessa fino al termine del
periodo di rettifica della detrazione di cui all'articolo 57». -/
def rinvioArt63c3 : Nat := 57

/-- Art. 61 c. 1 c) and art. 63 c. 3 send the reader to art. 57 for the
adjustment of the deduction (and its adjustment period), but art. 57 only sets
the pro-rata percentage («La percentuale di detrazione di cui all'articolo 56,
comma 5, è determinata in base al rapporto …»); the adjustment and its five- or
ten-year period are in art. 59 («La detrazione … è rettificata in aumento o in
diminuzione …», cc. 2 and 7; encoded as `rettificaProRata`, `periodoRettifica`). -/
theorem rinvio_rettifica_art57_errato :
    temaArticolo rinvioArt61c1c ≠ some .rettificaDetrazione ∧
    temaArticolo rinvioArt63c3 ≠ some .rettificaDetrazione ∧
    temaArticolo 59 = some .rettificaDetrazione := by decide

/-- The adjustment period the reference needs exists only in the art. 59
encoding (5 years, 10 for buildings), while the art. 57 encoding is a
percentage of a year's operations. -/
theorem periodo_rettifica_in_art59 :
    periodoRettifica false = 5 ∧ periodoRettifica true = 10 ∧
    percentualeDetrazione { conDiritto := 75, esenti := 25 } = 75 := by decide

/-! ## Artt. 45 c. 2 (with 39 c. 6) vs 47 c. 1: two bases for the export plafond -/

/-- The plafond of art. 45 c. 2, extended by art. 39 c. 6: purchases without
tax «ai soggetti indicati nel comma 1, lettera a), se residenti, ed ai soggetti
che effettuano le cessioni di cui al comma 1, lettera b) … nei limiti
dell'ammontare complessivo dei corrispettivi delle cessioni di cui alle stesse
lettere … fatte nel corso dell'anno solare precedente», plus the intra-EU
supplies that art. 39 c. 6 makes «computabili» for «comma 2 degli articoli 45,
48 e 49». Exports under 45 c. 1 c) (humanitarian) are not among «le stesse
lettere». -/
def plafondArt45c2 (residente : Bool) (esportA esportB _esportC cessioniIntra : Euro) : Euro :=
  (if residente then esportA else 0) + esportB + cessioniIntra

/-- Art. 47 c. 1 sets the limit at «l'ammontare complessivo delle cessioni e delle
prestazioni di cui agli articoli 45, comma 1, lettere a), b) e c), 48 e 49,
nonché delle cessioni intraunionali registrate … per l'anno solare precedente»
(`plafondArt47`), while art. 45 c. 2 counts only lettere a) (for residents)
and b). For the same exporter whose previous-year operations are 1,000 euro of
humanitarian exports (45 c. 1 c)), the art. 45 c. 2 plafond is 0 and the art.
47 one is 1,000 euro; a non-resident with 1,000 euro of direct exports has no
art. 45 c. 2 plafond but 1,000 euro under art. 47. -/
theorem plafond_basi_divergenti :
    plafondArt45c2 true 0 0 100000 0 = 0 ∧ plafondArt47 100000 0 0 0 = 100000 ∧
    plafondArt45c2 false 100000 0 0 0 = 0 ∧ plafondArt47 100000 0 0 0 = 100000 := by decide

/-- Art. 46 c. 1 a) also counts «le cessioni all'esportazione di cui all'articolo
45, comma 1, lettere a), b) e c)» for the habitual-exporter status, so an
exporter with only humanitarian exports qualifies as habitual exporter yet has a
zero plafond under art. 45 c. 2. -/
theorem esportatore_abituale_senza_plafond_45 :
    esportatoreAbituale ⟨100000, 100000, 0, 0, false, false⟩ = true ∧
    plafondArt45c2 true 0 0 100000 0 = 0 := by decide

end LeanLeggi.Codice.Iva.AnomalieA
