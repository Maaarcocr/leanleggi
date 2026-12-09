import LeanLeggi.Codice.Sanzioni.Art027_032
import LeanLeggi.Codice.Sanzioni.Art038_057
import LeanLeggi.Codice.Sanzioni.Art069bis_069triciester
import LeanLeggi.Corpus.TuAdempimenti
import LeanLeggi.Corpus.Rinvii
/-!
# TU sanzioni tributarie (D.Lgs. 173/2024): anomalies

Anomalies of the text in force on 9 December 2026 (Normattiva), each stated
as a theorem over the encodings of `LeanLeggi/Codice/Sanzioni/` or over the
corpus model (`LeanLeggi/Corpus/`), proved by `decide`/`rfl`. The docstring of
each theorem quotes the provisions involved.
-/
namespace LeanLeggi.Codice.Sanzioni.AnomalieA
open LeanLeggi LeanLeggi.Codice LeanLeggi.Codice.Sanzioni LeanLeggi.Corpus

/-! ## Leads from `ANOMALIE.md` -/

/-- **Art. 42 c. 1 vs art. 48 c. 2: the one-quarter tolerance is measured on
different bases.**

Art. 42 c. 1 (registration tax): «Se il valore definitivamente accertato …,
ridotto di un quarto, supera quello dichiarato, si applica la sanzione
amministrativa pari al 70 per cento della maggiore imposta dovuta»: the
quarter is taken on the *assessed* value.

Art. 48 c. 2 (inheritance tax): «La sanzione di cui al comma 1 non si applica
… se il valore accertato non supera di un quarto quello dichiarato»: the
quarter is taken on the *declared* value.

Declared 79, assessed 100: art. 42 tolerates the gap (75 ≤ 79), art. 48 does
not (100 > 79 + 79/4 = 98.75), so the same undervaluation is sanctioned under
one tax and not the other. -/
theorem tolleranza_quarto_art42_vs_art48 :
    insufficienteValore 100 79 (euro 10) false = 0 ∧
    infedeltaValore 100 79 (euro 10) false ≠ 0 := by decide

/-- **Art. 30 c. 2 vs c. 4: two sanctions for the same late VAT return with no
tax due.**

Art. 30 c. 2: «Se la dichiarazione omessa e' presentata con ritardo superiore
a novanta giorni ma non oltre i termini … si applica … la sanzione prevista
dall'articolo 38, comma 1, aumentata al triplo. Se non sono dovute imposte si
applica la sanzione minima di cui al comma 1, primo periodo» (250 euro).

Art. 30 c. 4: «… ed in ogni altro caso nel quale non vi e' debito d'imposta.
Se la dichiarazione omessa e' presentata con ritardo superiore a novanta
giorni ma non oltre i termini … si applica la sanzione amministrativa da euro
150 a euro 1.000.»

For a return filed 120 days late within the terms, before any control, with
no tax due, c. 2 gives a fixed 250 euro, c. 4 a range of 150–1,000 euro: the
two outcomes differ (and 250 is not even the floor of the c. 4 range). -/
theorem dichiarazione_iva_tardiva_senza_debito :
    let t : Tardivita := ⟨some 120, true, false⟩
    dichiarazioneIvaTardiva 0 t false = euro 250 ∧
    omessaDichiarazioneSenzaDebito t = Forbice.euri 150 1000 ∧
    Forbice.fissa (dichiarazioneIvaTardiva 0 t false) ≠ omessaDichiarazioneSenzaDebito t := by
  decide

/-- **Art. 69-quaterdecies c. 1: a transmission failure punished on a base
that need not exist.**

Art. 69-quaterdecies c. 1: «Nel caso di omessa, tardiva o errata trasmissione
dei dati di cui all'articolo 67, comma 5, primo periodo, del testo unico …
adempimenti … si applica la sanzione prevista dall'articolo 69-bis.»

Art. 69-bis c. 1: «… la sanzione amministrativa dal cento al duecento per cento
dell'ammontare della maggiore imposta sostitutiva dovuta.»

The sanction for a *data transmission* failure is a percentage of a «maggiore
imposta sostitutiva» that the omission of a communication does not by itself
produce: when no higher substitute tax results, the omitted, late or wrong
transmission costs nothing. -/
theorem trasmissione_omessa_sanzione_nulla :
    datiArt67c5 0 = ⟨0, 0⟩ := by decide

/-- **Art. 69-triciester c. 1: reference to a comma that does not exist.**

Art. 69-triciester c. 1: «… in esecuzione della risposta dell'Agenzia delle
entrate, ai sensi degli articoli 146, comma 5, e 149, comma 2-quinquies, del
testo unico … adempimenti e accertamento …».

Art. 149 of the TU adempimenti (D.Lgs. 141/2026) has commi 1, 2, 2-bis, 2-ter,
2-quater and 3: there is no comma 2-quinquies. (Same as `Findings.e01_a`,
here stated on the corpus model of the TU adempimenti.) -/
theorem triciester_comma_inesistente :
    ((TuAdempimenti.articolo? "149").map (·.commi.map (·.num))
      = some ["1", "2", "2-bis", "2-ter", "2-quater", "3"]) ∧
    (TuAdempimenti.articolo? "149").bind (·.comma? "2-quinquies") = none := by
  decide

/-- **Art. 69-viciessexies c. 1: the article refers to itself.**

Art. 69-viciessexies c. 1 («Sanzioni applicabili in caso di adesione ai
verbali di constatazione»): «la misura delle sanzioni applicabili, indicata
nell'articolo 69-viciessexies e nell'articolo 69-viciessepties, e' ridotta
alla meta'».

The measure to be halved is defined by reference to the very article that
halves it; the only operative target is art. 69-viciessepties (definition by
adhesion: one third of the minimum), which is how `sanzioneAdesioneVerbale`
reads it (marked `@parziale`). The extracted reference graph of the corpus
contains the self-loop. -/
theorem viciessexies_autorinvio :
    rinvii46.contains
      ⟨⟨"tu_sanzioni", "69-viciessexies", "1"⟩, "tu_sanzioni", "69-viciessexies", none, .testuale⟩
      = true := by
  decide

/-! ## New anomalies found in the review -/

set_option maxRecDepth 100000

/-- Naive substring test on character lists. -/
def infisso (p s : List Char) : Bool :=
  match s with
  | [] => p.isEmpty
  | c :: r => p.isPrefixOf (c :: r) || infisso p r

/-- **Art. 30 (note «AGGIORNAMENTO (5)»): the amending text quotes a decree
that the article does not cite.**

D.Lgs. 5 agosto 2026, n. 141, art. 8 c. 1 h), as recorded under art. 30,
replaces in c. 1 «le parole: «articoli 70.1 e da 74-quinquies a 74-septies del
decreto del Presidente della Repubblica 26 ottobre 1973, n. 633»» (and, in
cc. 2, 4, 6, «articolo 57 del decreto del Presidente della Repubblica 26
ottobre 1973, n. 633»).

Art. 30 c. 1 actually reads «… articoli 70.1 e da 74-quinquies a 74-septies
del decreto del Presidente della Repubblica 26 ottobre 1972, n. 633 …» (the
VAT decree is of 1972). The words to be replaced do not occur in the text, so
the textual amendment cannot operate as written. -/
theorem art30_novella_1973_non_trova_il_testo :
    let testo := "Nel caso di omessa presentazione della dichiarazione cui sono tenuti i soggetti che applicano i regimi speciali di cui agli articoli 70.1 e da 74-quinquies a 74-septies del decreto del Presidente della Repubblica 26 ottobre 1972, n. 633, la sanzione di cui al primo periodo e' commisurata all'ammontare dell'imposta dovuta nel territorio dello Stato"
    let daSostituire := "articoli 70.1 e da 74-quinquies a 74-septies del decreto del Presidente della Repubblica 26 ottobre 1973, n. 633"
    infisso daSostituire.toList testo.toList = false ∧
    infisso "articoli 70.1 e da 74-quinquies a 74-septies del decreto del Presidente della Repubblica 26 ottobre 1972, n. 633".toList testo.toList = true := by
  decide

/-- **Art. 36 c. 15: «medesimo decreto» with no decree previously named, and
an amendment that does not match.**

Art. 36 c. 15: «Nei confronti del rappresentante fiscale, nominato ai sensi
dell'articolo 64, comma 3, del testo unico … imposta sul valore aggiunto, di
cui al decreto legislativo 19 gennaio 2026, n. 10, che non adempie agli
obblighi di cui all'articolo 35, comma 7-quater, terzo periodo, del medesimo
decreto del Presidente della Repubblica n. 633 del 1972 …»: «medesimo»
points back to a d.P.R. 633/1972 that the comma has not mentioned (the only
act named before is the TU IVA, a legislative decree).

The amendment recorded under the article (D.Lgs. 141/2026 art. 8 c. 1 r))
replaces «articolo 35, comma 7-quater, terzo periodo, del decreto del
Presidente della Repubblica 26 ottobre 1972, n. 633», words that do not occur
in the comma either. -/
theorem art36c15_novella_non_trova_il_testo :
    let testo := "che non adempie agli obblighi di cui all'articolo 35, comma 7-quater, terzo periodo, del medesimo decreto del Presidente della Repubblica n. 633 del 1972, e' irrogata la sanzione amministrativa da euro 3.000 a euro 50.000"
    infisso "articolo 35, comma 7-quater, terzo periodo, del decreto del Presidente della Repubblica 26 ottobre 1972, n. 633".toList
      testo.toList = false := by
  decide

/-- **Art. 41-bis c. 2 vs art. 48-bis c. 1: «ridotto di un terzo» and
«ridotta a un terzo» for the same kind of timely payment.**

Art. 41-bis c. 2 (liquidation of higher registration tax, art. 45 c. 3 TU
registro): «se il pagamento delle somme dovute e' effettuato entro il termine
… l'ammontare della sanzione amministrativa e' ridotto di un terzo» (two
thirds remain).

Art. 48-bis c. 1 (liquidation of higher inheritance tax, art. 118 c. 3 TU
registro): «Se il pagamento delle somme dovute … e' effettuato entro il
termine ivi indicato, l'ammontare della sanzione dovuta e' ridotta a un terzo»
(one third remains).

Both apply the art. 38 c. 1 sanction to a liquidation of higher tax paid in
time; on 1,000 euro unpaid the first leaves 166.67 euro, the second 83.33
euro. Whether this is intended or a drafting slip («di»/«a») is not decidable
from the text; the divergence is. -/
theorem riduzione_di_vs_a_un_terzo :
    liquidazioneArt45 (euro 1000) true = 16667 ∧
    liquidazioneArt118 (euro 1000) true = 8333 := by
  decide

end LeanLeggi.Codice.Sanzioni.AnomalieA
