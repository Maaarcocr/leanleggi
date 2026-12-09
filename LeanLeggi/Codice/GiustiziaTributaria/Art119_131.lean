import LeanLeggi.Codice.GiustiziaTributaria.Art103_118
/-!
# TU giustizia tributaria (D.Lgs. 175/2024), artt. 119–131
Sentenze penali, revocazione, esecuzione, ottemperanza, norme finali.

@nonnormativo tu_giustizia_trib 129 1 delegation: technical rules and models of the telematic process by MEF decree; the decree lists the earlier rules it repeals
@nonnormativo tu_giustizia_trib 129 2 delegation: technical rules for remote hearings in the same decree
@nonnormativo tu_giustizia_trib 130 1 list of repealed provisions
@nonnormativo tu_giustizia_trib 130 2 list of provisions that stay repealed
@nonnormativo tu_giustizia_trib 130 3 renvoi clause: references to repealed provisions mean the corresponding TU provisions
-/
namespace LeanLeggi.Codice.GiustiziaTributaria
open LeanLeggi.Codice

/-! ## Art. 119 — Sentenze penali -/

/-- Kind of criminal acquittal. -/
inductive Assoluzione
  | fattoNonSussiste | nonLoHaCommesso | altra
  deriving DecidableEq, Repr

/-- Relationship between the person tried and the tax party. -/
inductive Relazione
  | stessoSoggetto
  /-- the natural person, entity or company in whose interest the employee,
  representative or (de facto) director acted, and their partners/members -/
  | rappresentatoOEnteOSoci
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 119 1
A final acquittal after trial «perche' il fatto non sussiste o l'imputato non
lo ha commesso», for the same person and the same material facts, is res
judicata in the tax process, at every stage and degree, as to those facts.
@fonte tu_giustizia_trib 119 3
For acquittal «perche' il fatto non sussiste» only, also towards the
represented person, entity or company and its partners. -/
def efficaciaGiudicatoPenale (a : Assoluzione) (irrevocabile dibattimento stessiFatti : Bool) (r : Relazione) : Bool :=
  irrevocabile && dibattimento && stessiFatti &&
  match r, a with
  | .stessoSoggetto, .fattoNonSussiste | .stessoSoggetto, .nonLoHaCommesso => true
  | .rappresentatoOEnteOSoci, .fattoNonSussiste => true
  | _, _ => false

/-- @fonte tu_giustizia_trib 119 2
It may be filed also in cassation up to fifteen days before the hearing or
chamber session. -/
def depositoSentenzaPenaleInCassazione (deposito udienza : Giorno) : Bool := decide (deposito + 15 ≤ udienza)

/-! ## Artt. 120–123 — Revocazione -/

/-- @fonte tu_giustizia_trib 120 1
Judgments given on appeal or in a single degree may be challenged under art.
395 c.p.c. (any ground).
@fonte tu_giustizia_trib 120 2
Judgments whose appeal term expired: only for grounds nn. 1, 2, 3, 6, if the
discovery/declaration/recovery/finality came after that term. -/
def revocazioneAmmessa (appelloScaduto inAppelloOUnicoGrado : Bool) (motivo : MotivoRevocazione)
    (scadenzaAppello fattoRivelatore : Giorno) : Bool :=
  (inAppelloOUnicoGrado && decide (1 ≤ motivo) && decide (motivo ≤ 6)) ||
  (appelloScaduto && motivo ∈ [1, 2, 3, 6] && decide (fattoRivelatore > scadenzaAppello))

/-- @fonte tu_giustizia_trib 120 3
If such facts occur during the appeal term, the term is extended from the
event so as to reach sixty days from it. -/
def termineAppelloProrogato (scadenza evento : Giorno) : Giorno :=
  if evento ≤ scadenza then max scadenza (evento + 60) else scadenza

/-- @fonte tu_giustizia_trib 121 1
Competent for revocazione is the court that issued the judgment. -/
def corteRevocazione (g : Grado) : Organo := .corte g

/-- @fonte tu_giustizia_trib 121 2
On pain of inadmissibility: the art. 107 c. 1 elements, the specific ground,
proof of the facts for nn. 1, 2, 3, 6 and the day of discovery; the judgment
on the judge's fraud by certified copy. -/
def ricorsoRevocazioneAmmissibile (a : Appello) (motivo : MotivoRevocazione)
    (motivoIndicato provaFatti giornoScoperta copiaAutenticaSentenzaDolo : Bool) : Bool :=
  appelloAmmissibileForma a && motivoIndicato &&
  (!(motivo ∈ [1, 2, 3, 6]) || (provaFatti && giornoScoperta)) &&
  (motivo != 6 || copiaAutenticaSentenzaDolo)

/-- @fonte tu_giustizia_trib 121 3
Brought and filed under art. 107 c. 2. -/
def ricorsoRevocazioneRegolare (parti destinatari : List String) (proposizione deposito : Giorno) : Bool :=
  appelloRegolare parti destinatari proposizione deposito

/-- @fonte tu_giustizia_trib 121 4
Interim requests under artt. 96 and 106 as compatible. -/
def cautelareRevocazione (graviMotivi : Bool) : Bool := sospensioneSentenzaAppelloAmmessa graviMotivi

/-- @fonte tu_giustizia_trib 122 1
The ordinary procedure of that court applies unless derogated. -/
def normaProcedimentoRevocazione (derogata : Bool) : Bool := !derogata

/-- @fonte tu_giustizia_trib 123 1
If the grounds exist, the court decides the merits and all consequential
measures. -/
def decideMeritoRevocazione (motivoSussiste : Bool) : Bool := motivoSussiste

/-- @fonte tu_giustizia_trib 123 2
The judgment on revocazione is subject to the remedies the revoked judgment
was originally subject to. -/
def mezziControRevocazione (originari : List MezzoImpugnazione) : List MezzoImpugnazione := originari

/-! ## Art. 124 — Cumulo di sanzioni -/

/-- @fonte tu_giustizia_trib 124 1
When a criminal or administrative sanction has already been definitively
applied for the same fact, the judge or authority «tiene conto» of it to
reduce its own sanction.
@parziale the measure of the reduction is discretionary; modelled as
deduction of the sanction already imposed, floor zero -/
def sanzioneRidotta (propria giaIrrogataDefinitiva : Euro) (stessoFatto : Bool) : Euro :=
  if stessoFatto then max 0 (propria - giaIrrogataDefinitiva) else propria

/-! ## Art. 125 — Esecuzione provvisoria -/

/-- @fonte tu_giustizia_trib 125 1
Tax court judgments are enforceable as provided in this chapter (artt.
126–128). -/
def esecutivaSecondoCapo (previstaDagliArt126_128 : Bool) : Bool := previstaDagliArt126_128

/-! ## Art. 126 — Riscossione frazionata in pendenza di giudizio -/

/-- Stage of the dispute for provisional collection. -/
inductive Fase
  | pendentePrimo
  | rigettoPrimo
  | accoglimentoParzialePrimo (dovutoSentenza : Euro)
  | sentenzaSecondo (dovutoSentenza : Euro)
  | rinvioCassazione (riassunto : Bool)
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 126 1
Fractional collection, also in derogation of the single tax laws:
a) two thirds after a first degree rejection; b) the amount of a partly
favourable first degree judgment, no more than two thirds; c) the residual
amount of the second degree judgment; d) after cassation with remand, the
amount due pending first degree, or the whole amount if not resumed; «in ogni
caso diminuiti di quanto gia' corrisposto».
@fonte tu_giustizia_trib 126 5
The same applies to sanctions, also without fractional collection.
`dovutoPendenzaPrimo` = amount due pending first degree under the tax law
(input). Returns the amount to pay now (with interest added by the caller). -/
def importoDaVersare (totaleAtto dovutoPendenzaPrimo giaVersato : Euro) (f : Fase) : Euro :=
  let dovuto := match f with
    | .pendentePrimo => dovutoPendenzaPrimo
    | .rigettoPrimo => totaleAtto * 2 / 3
    | .accoglimentoParzialePrimo d => min d (totaleAtto * 2 / 3)
    | .sentenzaSecondo d => d
    | .rinvioCassazione true => dovutoPendenzaPrimo
    | .rinvioCassazione false => totaleAtto
  max 0 (dovuto - giaVersato)

theorem due_terzi : importoDaVersare 90000 30000 30000 .rigettoPrimo = 30000 := by decide
theorem parziale_cap : importoDaVersare 90000 30000 0 (.accoglimentoParzialePrimo 80000) = 60000 := by decide

/-- @fonte tu_giustizia_trib 126 2
If the appeal is upheld, the excess paid, with interest, is refunded ex
officio «entro novanta giorni dalla notificazione della sentenza»; otherwise
ottemperanza before the first degree court, or the second if pending later.
@fonte tu_giustizia_trib 126 8
Same when after the first or second degree judgment the sum paid exceeds what
is due. -/
def rimborsoDovuto (versato dovuto interessi : Euro) : Euro :=
  if versato > dovuto then versato - dovuto + interessi else 0

/-- @fonte tu_giustizia_trib 126 2 -/
def rimborsoTempestivo (notificaSentenza rimborso : Giorno) : Bool := decide (rimborso ≤ notificaSentenza + 90)

/-- @fonte tu_giustizia_trib 126 2
Court for ottemperanza on refunds. -/
def corteOttemperanzaRimborso (pendenteGradiSuccessivi : Bool) : Grado :=
  if pendenteGradiSuccessivi then .secondo else .primo

/-- @fonte tu_giustizia_trib 126 3
Supplementary taxes are due after the last judgment not challenged or
challengeable only in cassation. -/
def impostaSuppletivaEsigibile (ultimaSentenzaDefinitivaOSoloCassazione : Bool) : Bool :=
  ultimaSentenzaDefinitivaOSoloCassazione

/-- @fonte tu_giustizia_trib 126 4
Traditional own resources (customs) and import VAT stay under Reg. (EU)
952/2013: the fractional regime of c. 1 does not apply. -/
def frazionamentoApplicabile (risorseProprieOIvaImportazione : Bool) : Bool :=
  !risorseProprieOIvaImportazione

/-- @fonte tu_giustizia_trib 126 6
The second degree court may suspend execution under art. 106.
@fonte tu_giustizia_trib 126 7
Suspension «deve essere concessa» if the art. 127 guarantee is given. -/
def sospensioneEsecuzione (graviEFondatiMotivi garanziaPrestata : Bool) : Bool :=
  garanziaPrestata || graviEFondatiMotivi

/-- @fonte tu_giustizia_trib 126 9
Accessory sanctions are executed when the measure becomes final. -/
def sanzioneAccessoriaEseguibile (definitivo : Bool) : Bool := definitivo

/-! ## Art. 127 — Sentenze di condanna in favore del contribuente -/

/-- @fonte tu_giustizia_trib 127 1
Judgments ordering payment to the taxpayer, and cadastral judgments, «sono
immediatamente esecutive»; payments above 10,000 euro, other than costs, may
be made conditional on a guarantee. -/
def garanziaSubordinabile (importo : Euro) (speseLite : Bool) : Bool :=
  !speseLite && decide (importo > 1000000)

/-- @fonte tu_giustizia_trib 127 1 -/
def immediatamenteEsecutiva (condannaFavoreContribuente catastale : Bool) : Bool :=
  condannaFavoreContribuente || catastale

/-- @fonte tu_giustizia_trib 127 2
Guarantee content by MEF decree (on the art. 116 c. 5 TU IVA model); it may
be enforced after the taxpayer fails to repay the guaranteed sums for three
months. -/
def garanziaEscutibile (obbligoRestituzione inerzia : Mese) : Bool :=
  decide (inerzia.indice ≥ (obbligoRestituzione.piu 3).indice)

/-- @fonte tu_giustizia_trib 127 3
Guarantee costs, advanced by the taxpayer, are borne by the party finally
defeated. -/
def costiGaranziaACarico (contribuenteSoccombente : Bool) : String :=
  if contribuenteSoccombente then "contribuente" else "ente impositore"

/-- @fonte tu_giustizia_trib 127 4
Payment within ninety days of service of the judgment or of the guarantee,
if due. -/
def pagamentoSentenzaTempestivo (notifica pagamento : Giorno) (garanzia : Option Giorno) : Bool :=
  decide (pagamento ≤ (garanzia.getD notifica) + 90)

/-- @fonte tu_giustizia_trib 127 5
On non-execution, ottemperanza before the first degree court, or the second
if the case pends in later degrees. -/
def corteOttemperanzaCondanna (pendenteGradiSuccessivi : Bool) : Grado :=
  corteOttemperanzaRimborso pendenteGradiSuccessivi

/-! ## Art. 128 — Giudizio di ottemperanza -/

/-- @fonte tu_giustizia_trib 128 1
Appeal filed in two originals with the first degree court if it issued the
judgment, otherwise with the second degree court. -/
def corteOttemperanza (sentenzaDelPrimo : Bool) : Grado := if sentenzaDelPrimo then .primo else .secondo

/-- @fonte tu_giustizia_trib 128 2
Admissible only after the legal term for compliance or, failing one, thirty
days after formal notice (by bailiff or PEC), and until the obligation is
extinguished. -/
def ottemperanzaProponibile (termineLegale : Option Giorno) (messaInMora : Option Giorno)
    (deposito : Giorno) (obbligoEstinto : Bool) : Bool :=
  !obbligoEstinto &&
  match termineLegale with
  | some t => decide (deposito > t)
  | none => match messaInMora with
    | some m => decide (deposito > m + 30)
    | none => false

/-- @fonte tu_giustizia_trib 128 3
The appeal states the facts and precisely the judgment (on pain of
inadmissibility), produced in copy with the formal notice if needed. -/
def ricorsoOttemperanzaAmmissibile (sentenzaIndicataEProdotta messaInMoraProdotta messaInMoraNecessaria : Bool) : Bool :=
  sentenzaIndicataEProdotta && (!messaInMoraNecessaria || messaInMoraProdotta)

/-- @fonte tu_giustizia_trib 128 4
One original is communicated by the secretariat to the obliged party.
@fonte tu_giustizia_trib 128 5
The office may send observations within twenty days of communication. -/
def osservazioniTempestive (comunicazione osservazioni : Giorno) : Bool := decide (osservazioni ≤ comunicazione + 20)

/-- @fonte tu_giustizia_trib 128 6
After that term, assignment to the section that issued the judgment; chamber
hearing «non oltre novanta giorni dal deposito», notice «almeno dieci giorni
liberi prima». -/
def trattazioneOttemperanzaRegolare (deposito camera avviso : Giorno) : Bool :=
  decide (camera ≤ deposito + 90) && decide (giorniLiberi avviso camera ≥ 10)

/-- @fonte tu_giustizia_trib 128 7
By judgment the court adopts the measures in place of the office, within the
obligations stated in the operative part, read with the reasoning; it may
delegate a member or appoint a commissioner with a term and a fee under
D.P.R. 115/2002. -/
def provvedimentoOttemperanzaLegittimo (entroObblighiDispositivo : Bool) : Bool := entroObblighiDispositivo

/-- @fonte tu_giustizia_trib 128 8
Once the measures are executed, the court closes the procedure by order. -/
def chiusuraOttemperanza (provvedimentiEseguiti : Bool) : Option FormaProvvedimento :=
  if provvedimentiEseguiti then some .ordinanza else none

/-- @fonte tu_giustizia_trib 128 9
All measures under this article are immediately enforceable. -/
def ottemperanzaEsecutiva : Bool := true

/-- @fonte tu_giustizia_trib 128 10
Against the c. 7 judgment only cassation «per inosservanza delle norme sul
procedimento». -/
def ricorsoControOttemperanza (m : MezzoImpugnazione) (vizioProcedimento : Bool) : Bool :=
  m == .cassazione && vizioProcedimento

/-- @fonte tu_giustizia_trib 128 11
Single judge for payments up to 20,000 euro and in any case for costs. -/
def ottemperanzaMonocratica (importo : Euro) (soloSpese : Bool) : Bool :=
  soloSpese || decide (importo ≤ 2000000)

/-! ## Art. 129 c. 3 — Modalità cartacea -/

/-- @fonte tu_giustizia_trib 129 3
Paper service, filing and communications only in the exceptional cases of
the technical rules and, until they are identified, with express
authorisation of the court president or, during the case, the section
president. -/
def modalitaCartaceaAmmessa (casoNormeTecniche normeTecnicheIndividuate autorizzazione : Bool) : Bool :=
  if normeTecnicheIndividuate then casoNormeTecniche else autorizzazione

/-! ## Art. 131 — Decorrenza -/

/-- @fonte tu_giustizia_trib 131 1
«Le disposizioni del presente testo unico si applicano dal 1° gennaio 2027.»
A date as (year, month, day): the TU applies on and after 1 January 2027,
which is the same as the year being 2027 or later. -/
def testoUnicoApplicabile (anno _mese _giorno : Nat) : Bool := decide (anno ≥ 2027)

theorem non_applicabile_oggi : testoUnicoApplicabile 2026 12 9 = false := by decide
theorem applicabile_2027 : testoUnicoApplicabile 2027 1 1 = true := by decide

end LeanLeggi.Codice.GiustiziaTributaria
