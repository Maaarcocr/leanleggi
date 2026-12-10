import LeanLeggi.Codice.ImposteRedditi.AllegatoB
/-!
# Anomalies in the annexes of TU imposte sui redditi

Each theorem states, over the encodings, a defect of an annex or of the link
between an annex and the articles. Docstrings quote both sides (Normattiva
text as of 9 Dec 2026).

## Allegato B (Pillar Two definitions)

Proved below: the permanent establishment cited as «numero 52» (artt. 312
c. 3, 325 cc. 1–3); the real-estate vehicle cited as «numero 56)» in n. 15;
the overlap of «soggetti terzi» and «parti correlate» in n. 7 d); the
impossible condition of n. 3 c); the numbering of n. 14 c) 4)–5).

Textual only (not stated as theorems):
* n. 37 «impresa dichiarante»: «impresa che presenta la comunicazione sulle
  imposte di cui all'articolo 309 secondo quanto disposto nell'articolo 351»;
  art. 309 («Oggetto») contains no return; the return is the «comunicazione
  rilevante» of art. 351.
* n. 37-ter cites the cap «di cui all'articolo 339-bis), comma 4, lettera
  a)»; the cap operates in art. 339-bis c. 5 («aumentate del minore tra
  l'importo dell'incentivo fiscale qualificato utilizzato e il limite massimo
  basato sulla sostanza»); c. 4 a) only refers back to c. 5.
* n. 16 defines «entita' designata» for the obligations «di cui all'articolo
  351», but art. 351 cc. 3–4 call it «impresa designata».
* nn. 21 and 30 restart their lettering (a), b), then a), b), c) / a)–d))
  within the same definition; n. 7 e) 2) «massino»; n. 57 ends with a stray
  closing «»».
-/
namespace LeanLeggi.Codice.ImposteRedditi.AnomalieAllegati
open LeanLeggi.Codice
open LeanLeggi.Codice.ImposteRedditi.ParteD
open LeanLeggi.Codice.ImposteRedditi.ParteD.AllegatoB

/-! ## Artt. 312 c. 3, 325 cc. 1–3 → allegato B «numero 52» -/

/-- Art. 312 c. 3: «Una stabile organizzazione di cui all'allegato B, numero
52, lettera a), si considera localizzata …» (and lettere b), c), d)); art. 325
c. 1: «stabile organizzazione di cui all'allegato B, numero 52) lettere a), b)
e c)», cc. 2–3 likewise. In the annex n. 52 is «regime fiscale delle societa'
controllate estere», a definition without lettere; the permanent
establishment, with lettere a)–d), is n. 53. -/
theorem stabile_organizzazione_citata_come_52 :
    voce "52" = some ⟨"52", "regime fiscale delle societa' controllate estere", 0⟩ ∧
    voce "53" = some ⟨"53", "stabile organizzazione", 4⟩ := by decide

/-! ## n. 15 → «numero 56)» -/

/-- N. 15: «una entita' che soddisferebbe la definizione di fondo di
investimento di cui al numero 23) o di veicolo di investimento immobiliare di
cui al numero 56)». N. 56 is «valore contabile netto dei beni tangibili»; the
real-estate vehicle is n. 58. (Arts. 348 c. 7 and 350 c. 10 cite n. 15
correctly.) -/
theorem veicolo_immobiliare_citato_come_56 :
    (voce "56").map (·.termine) = some "valore contabile netto dei beni tangibili" ∧
    (voce "58").map (·.termine) = some "veicolo di investimento immobiliare" ∧
    (voce "23").map (·.termine) = some "fondo d'investimento" := by decide

/-! ## n. 7 d): third parties and related parties overlap -/

/-- N. 7 d) 1): «soggetti terzi» are those where one holds «meno del 50 per
cento del diritto agli utili e, nei casi di societa', anche dei diritti di
voto» in the other; d) 2): «parti correlate» are «i soggetti diversi dai
soggetti terzi ed in ogni caso i soggetti nei quali uno ha il controllo, anche
di fatto, dell'altro». A company controlled de facto with a 40 % stake is
both: and n. 7 b) 1) gives two different tests for a transfer to it
(«ceduto a un soggetto terzo» vs «ceduto a favore di parti correlate»). -/
theorem terzo_e_parte_correlata :
    let r : RelazioneSoggetti := ⟨40, 40, true, true⟩
    soggettiTerzi r = true ∧ partiCorrelate r = true := by decide

/-! ## n. 3 c): impossible condition -/

/-- N. 3 c): «il bilancio di cui alle lettere a) o b) della controllante
capogruppo che non e' redatto secondo un principio contabile conforme». But
a) and b) are by definition statements «predisposto … secondo un principio
contabile conforme»: an a) or b) statement never fails that test, so c)
read literally is empty. The encoding reads c) as a statement with the a)/b)
structure under non-accepted standards (art. 322 c. 3 relies on c) being
possible: «Se la controllante capogruppo non redige il bilancio consolidato
sulla base dei principi contabili conformi, come indicato nell'allegato B,
numero 3), lettera c)»). -/
theorem lettere_a_b_solo_conformi (f : FattiBilancio)
    (h : (tipoBilancioConsolidato f == .letteraA || tipoBilancioConsolidato f == .letteraB) = true) :
    f.principioConforme = true := by
  cases f with
  | mk r p g u c =>
    cases r <;> cases p <;> cases g <;> cases u <;> cases c <;> simp_all [tipoBilancioConsolidato]

/-! ## n. 14 c) 4)–5): exclusions numbered as conditions -/

/-- The literal reading of n. 14 c): «una entita' la cui partecipazione e'
detenuta direttamente da una entita' esclusa … e che: 1) …; o 2) …; o 3) …;
4) una entita' che e' detenuta da un gruppo … composto esclusivamente da
entita' escluse; 5) una entita' sussidiaria a controllo congiunto», i.e. 4)
and 5) as further conditions of c) (requiring direct holding by an excluded
entity). -/
def esclusaLetteraCLetterale (f : FattiControlloCongiunto) : Bool :=
  f.detenutaDirettamenteDaEsclusa &&
    (f.soloDetenzioneOInvestimento || f.attivitaAccessorieAEsclusa || f.redditoEscluso323
      || f.detenutaDaGruppoDiSoleEscluse || f.sussidiariaControlloCongiunto)

/-- Items 4) and 5) of n. 14 c) are numbered as sub-conditions of c) («e che:
1) opera … 2) esercita … 3) il suo reddito …») but are worded as entities
(«4) una entita' che e' detenuta da …», «5) una entita' sussidiaria a
controllo congiunto»), i.e. as exclusions d) and e) parallel to a)–c). The
readings differ: a JV subsidiary not held directly by an excluded entity is
excluded from n. 14 under the structural reading (the encoding) and not
under the literal one. -/
theorem jv_sussidiaria_due_letture :
    let f : FattiControlloCongiunto :=
      { metodoPatrimonioNetto := true, quotaCapogruppoPct := 60, sussidiariaControlloCongiunto := true }
    entitaControlloCongiunto f = false ∧ esclusaLetteraCLetterale f = false := by decide

end LeanLeggi.Codice.ImposteRedditi.AnomalieAllegati
