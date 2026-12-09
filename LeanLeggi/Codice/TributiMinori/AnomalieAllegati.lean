import LeanLeggi.Codice.TributiMinori.Allegato1
import LeanLeggi.Codice.TributiMinori.Allegato2
import LeanLeggi.Codice.TributiMinori.Allegato3
import LeanLeggi.Codice.TributiMinori.Allegato4
import LeanLeggi.Codice.TributiMinori.Allegato5
/-!
# TU tributi erariali minori: anomalies of the annexes, as theorems

Text: Normattiva, vigenza 9 Dec 2026. Beyond what is proved here: tabelle
A–C of allegato 1, allegato 3 and tabelle A–B of allegato 5 are «Parte di
provvedimento in formato grafico» in the source, so the references into them
(art. 1 c. 5 «articolo 2, lettera A)» of tabella A; A.19 «artt. 4, 5, 6, 7,
15, 17 e 24»; the notes to tabella B «servizi veterinari di cui al n. 3»)
cannot be checked.
-/
namespace LeanLeggi.Codice.TributiMinori.AnomalieAllegati
open LeanLeggi.Codice LeanLeggi.Codice.TributiMinori LeanLeggi.Codice.TributiMinori.Allegati

/-! ## Allegato 2: punto 2 and nota 3 give two rates to the same device -/

/-- Punto 2: «qualsiasi tipo di apparecchio e congegno a gettone, a moneta o a
scheda, da divertimento o trattenimento … 8 per cento»; nota 3: «Per
l'utilizzazione degli apparecchi da divertimento e intrattenimento di cui
all'articolo 28-ter, comma 1 … l'aliquota e' fissata al 6 per cento». Art.
28-ter c. 1 covers every device «per il gioco lecito di cui all'articolo 110»
TULPS, i.e. the coin-operated amusement devices of punto 2: the same device
falls in a punto at 8 % and in a note at 6 %. The encoding lets the note
prevail (special rule). -/
theorem punto2_nota3 :
    (puntoDi (.punto2 .apparecchioAGettone true true)).map aliquotaPunto = some 800 ∧
    aliquotaAllegato2 (.punto2 .apparecchioAGettone true true) = some 600 := by decide

/-! ## Allegato 4, art. 15 n. 9: «presente legge» -/

/-- Art. 15 n. 9: «La tassa e' dovuta per le iscrizioni successive alla data
di entrata in vigore della presente legge.» Copied from the law that added
the item; in the testo unico (a legislative decree applying from 1 January
2027, art. 100) «presente legge» has no referent, and the date that decides
whether the tax is due is undetermined: two candidate dates (the testo
unico's start, 1 Jan 2027, and an earlier law's) give different results for
the same registration. -/
theorem presente_legge_indeterminata :
    tassa15_9 ⟨2020, 6, 1⟩ ⟨2027, 1, 1⟩ ≠ tassa15_9 ⟨2020, 6, 1⟩ ⟨2001, 1, 1⟩ := by decide

/-! ## Allegato 5, tabella D n. 1: «esclusione … il cui importo e' ridotto» -/

/-- The other reading of D.1: both the line ships and the fishing ships are
«excluded» from the tonnage adjustments and pay 5,17. -/
def tributoD1LetturaB (n : NaveD) : Euro :=
  if n.lineaPiuCorseGiornaliere || n.pesca then 517 else adeguaStazza n 6200

/-- D.1 covers «iscrizione di navi, unita' da pesca e da diporto»; the
annotation then says «esclusione delle navi di linea che effettuano piu' di
una corsa giornaliera e di quelle da pesca, il cui importo e' ridotto ad
euro 5,17». An «esclusione» with an «importo ridotto» is self-contradictory,
and the relative «il cui» may refer to the fishing ships alone or to both:
for a line ship the two readings give 0 or 5,17 €, and for a fishing ship
the «excluded» ship still pays. -/
theorem D1_esclusione_ambigua :
    tributoD1 { stazzaLorda := 1000, lineaPiuCorseGiornaliere := true } = 0 ∧
    tributoD1LetturaB { stazzaLorda := 1000, lineaPiuCorseGiornaliere := true } = 517 ∧
    tributoD1 { stazzaLorda := 1000, pesca := true } ≠ 0 := by decide

/-! ## Allegato 5, tabella C vs art. 93 -/

/-- Art. 93 c. 1: the fees kept by art. 92 «assumono la denominazione di
tributi speciali e sono versati entro trenta giorni dalla loro riscossione
in appositi capitoli del bilancio dello Stato»; tabella C: «Il 50 per cento
e' devoluto al personale delle segreterie degli Istituti e delle Scuole
d'arte». Art. 92 abolishes fees «per essere erogati ai dipendenti» except
those of the tables, but art. 93 leaves no room for a share to the staff:
half of the tabella C fee does not reach the budget. -/
theorem tabellaC_quota_personale :
    let (tributo, quotaPersonale) := tributoC1 100
    quotaPersonale ≠ 0 ∧ tributo - quotaPersonale < tributo := by decide

end LeanLeggi.Codice.TributiMinori.AnomalieAllegati
