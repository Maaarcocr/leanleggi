import LeanLeggi.Codice.Versamenti.Art056_071
/-!
# TU versamenti e riscossione (D.Lgs. 33/2025), artt. 72–88
Acconti d'imposta, eccedenze, rimborsi (ritenute, versamenti diretti,
d'ufficio, procedura automatizzata, conto fiscale), recupero, interessi,
cessione dei crediti, anatocismo, interessi sui tributi indiretti.

Non-normative commi in this file:

@nonnormativo tu_versamenti 80 7 the automated procedures between Agenzia, Banca d'Italia and Poste follow a DM
@nonnormativo tu_versamenti 81 5 pure delegation to a DM on implementation of the conto fiscale
-/
namespace LeanLeggi.Codice.Versamenti
open LeanLeggi.Codice

/-! ## Art. 72 — Acconto -/

/-- @fonte tu_versamenti 72 1
IRPEF taxpayers (from 2013) and IRES taxpayers (from 2015) pay on account
«un importo pari al 100 per cento dell'imposta relativa al periodo
precedente», net of credits and withholdings, as declared; if no return was
filed, 100% of the tax on the income that should have been declared. -/
def accontoStorico (impostaNettaDichiarata : Option Euro) (impostaNettaDovutaSeOmessa : Euro) : Euro :=
  max 0 (impostaNettaDichiarata.getD impostaNettaDovutaSeOmessa)

/-- @fonte tu_versamenti 72 2
Spouses with a joint return may pay separately, each 100% of their own net
tax from it, exempt if «non superiore a euro 51,65». -/
def accontoConiugeSeparato (impostaNettaPropria : Euro) : Euro :=
  if impostaNettaPropria ≤ 5165 then 0 else impostaNettaPropria

/-- @fonte tu_versamenti 72 3
If the succession opened during the period in progress at the acconto date,
the heirs «non sono tenuti al versamento». -/
def accontoEredi (successioneNelPeriodo : Bool) (acconto : Euro) : Euro :=
  if successioneNelPeriodo then 0 else acconto

/-- @fonte tu_versamenti 72 4
From 27 October 2019, for ISA activities with revenues within the DM limit,
IRPEF, IRES and IRAP accounts are paid in two instalments of 50% each. -/
def rateAccontoISA (acconto : Euro) (soggettoISA : Bool) : Option (Euro × Euro) :=
  if soggettoISA then some (pct acconto 50 100, acconto - pct acconto 50 100) else none

/-- @fonte tu_versamenti 72 5
c. 4 also applies to partners and members of art. 5, 124, 125 entities that
meet its requirements. -/
def soggettoISAPerPartecipazione (entitaArt5_124_125ConRequisiti : Bool) : Bool := entitaArt5_124_125ConRequisiti

/-- @fonte tu_versamenti 72 6
From 2013, those applying the art. 304 substitute tax under art. 306 c. 4
pay by 16 December an acconto of 100% of the payments due in the first
eleven months, usable from 1 January next year against the same tax. -/
def accontoSostitutiva304 (versamentiPrimiUndiciMesi : Euro) : Euro := versamentiPrimiUndiciMesi

/-- @fonte tu_versamenti 72 7
Financial intermediaries: for the period at 31 Dec 2024, previous tax
recomputed without 1% of the art. 362 cc. 2, 4 negative items; at 31 Dec
2026, without 3%; at 31 Dec 2027 and 2028 ignore art. 362 cc. 8–9. The
recomputed tax is an input; returns which adjustment applies (percent of
negative components ignored, or `none`). No rule is given for the period
at 31 Dec 2025. -/
def rettificaAccontoIntermediari (annoPeriodo : Nat) : Option Nat :=
  match annoPeriodo with
  | 2024 => some 1
  | 2026 => some 3
  | _ => none

def ignoraArt362c8_9 (annoPeriodo : Nat) : Bool := annoPeriodo == 2027 || annoPeriodo == 2028

/-! ## Art. 73 — Acconto sulla tassazione separata -/

/-- @fonte tu_versamenti 73 1
Separately taxed income (TU redditi art. 19 cc. 1–3) declared and not
subject to withholding: acconto «nella misura del 20 per cento», paid with
the income-tax balance. -/
def accontoTassazioneSeparata (reddito : Euro) (soggettoARitenuta : Bool) : Euro :=
  if soggettoARitenuta then 0 else pct reddito 20 100

/-! ## Art. 74 — Eccedenze e irregolarità -/

/-- @fonte tu_versamenti 74 1
Acconto above the net tax of the year is refunded (artt. 77, 80) with
interest (artt. 83, 84). -/
def eccedenzaAcconto (accontoVersato impostaNetta : Euro) : Euro := max 0 (accontoVersato - impostaNetta)

/-- @fonte tu_versamenti 74 2
Omitted, late or short acconto: TU sanzioni art. 10 c. 2 applies (penalty
under art. 38). Returns the shortfall subject to it. -/
def carenzaAcconto (dovuto versato : Euro) : Euro := max 0 (dovuto - versato)

/-- Facts for the penalty exemptions of art. 74 c. 3. -/
structure AccontoVersato where
  irpef : Bool          -- false = IRES or IRAP
  impostaNettaAnno : Euro
  accontoDovutoAnno : Euro
  primaRata : Euro
  totaleVersato : Euro
  /-- d): joint-return case followed by separate returns for death,
  separation or tax-assistance reasons -/
  casoConiugi : Bool

/-- Which instalment is short. -/
inductive Carenza | entrambe | prima | seconda
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 74 3
No penalty: a) net tax for the year not above 51.65 euro (IRPEF) or 20.66
(IRES, IRAP); b) first instalment short but at least 40% of the acconto due
on the current year; c) second instalment short but first or total at least
the acconto due on the current year; d) spouses' case.
Letter a) covers only «omesso versamento di una o di entrambe le rate»
(`omesso`), not a short payment. -/
def sanzioneAccontoEsclusa (a : AccontoVersato) (c : Carenza) (omesso : Bool := true) : Bool :=
  let sogliaA : Euro := if a.irpef then 5165 else 2066
  (omesso && a.impostaNettaAnno ≤ sogliaA) ||
  (c == .prima && 100 * a.primaRata ≥ 40 * a.accontoDovutoAnno) ||
  (c == .seconda && (a.primaRata ≥ a.accontoDovutoAnno || a.totaleVersato ≥ a.accontoDovutoAnno)) ||
  a.casoConiugi

/-- @fonte tu_versamenti 74 4
Excess tax from the return may reduce, tax by tax, the first acconto
instalment and then the second. Returns (first, second) to pay. -/
def accontoAlNettoEccedenze (prima seconda eccedenza : Euro) : Euro × Euro :=
  let u1 := min prima eccedenza
  let u2 := min seconda (eccedenza - u1)
  (prima - u1, seconda - u2)

theorem art74_esempio : accontoAlNettoEccedenze 400 600 500 = (0, 500) := by decide

/-! ## Art. 75 — Rimborso di ritenute dirette -/

/-- Grounds for refund (artt. 75–76). -/
inductive Motivo | erroreMateriale | duplicazione | inesistenzaObbligazione | altro
  deriving DecidableEq, Repr

/-- Months between two days (30-day months, for 48-month deadlines). -/
def entroMesi (dal al : Giorno) (mesi : Nat) : Bool := al - dal ≤ (mesi : Int) * 30

/-- @fonte tu_versamenti 75 1
A taxpayer subject to direct withholding may claim a refund for material
error, duplication or non-existence of the obligation «entro il termine di
decadenza di quarantotto mesi».
@parziale the starting day of the 48 months is not stated in c. 1; the withholding day is used -/
def istanzaRitenutaDirettaAmmissibile (m : Motivo) (ritenuta istanza : Giorno) : Bool :=
  m != .altro && entroMesi ritenuta istanza 48

/-- @fonte tu_versamenti 75 2
Appeal to the first-instance tax court against the decision, or after 90
days of silence. -/
def ricorribile (decisioneEmessa : Bool) (istanza oggi : Giorno) : Bool :=
  decisioneEmessa || oggi ≥ istanza + 90

/-- @fonte tu_versamenti 75 3
If the appeal succeeds, the office refunds by payment order under TU
giustizia tributaria art. 127. -/
def rimborsoDopoRicorso (accolto : Bool) (importo : Euro) : Euro := if accolto then importo else 0

/-! ## Art. 76 — Rimborso di versamenti diretti -/

/-- @fonte tu_versamenti 76 1
Whoever paid directly may claim within 48 months of the payment, for
material error, duplication, non-existence of the obligation. -/
def istanzaVersamentoDirettoAmmissibile (m : Motivo) (versamento istanza : Giorno) : Bool :=
  m != .altro && entroMesi versamento istanza 48

/-- @fonte tu_versamenti 76 2
The payee of withheld sums may also claim within 48 months «dalla data in
cui la ritenuta e' stata operata». -/
def istanzaPercipienteAmmissibile (m : Motivo) (ritenuta istanza : Giorno) : Bool :=
  m != .altro && entroMesi ritenuta istanza 48

/-- @fonte tu_versamenti 76 3
«L'ufficio provvede al rimborso mediante ordinativo di pagamento.» -/
inductive ModalitaRimborso | ordinativoPagamento | elencoAgente | procedureAutomatizzata | contoFiscale
  deriving DecidableEq, Repr

def modalitaRimborsoArt76 : ModalitaRimborso := .ordinativoPagamento

/-- @fonte tu_versamenti 76 4
Art. 75 cc. 2–3 apply (appeal after 90 days; refund on success). -/
def ricorribile76 (decisioneEmessa : Bool) (istanza oggi : Giorno) : Bool := ricorribile decisioneEmessa istanza oggi

/-- @fonte tu_versamenti 76 5
If the art. 3 payment exceeds the tax assessed under TU adempimenti art.
243, the office refunds the difference by payment order. -/
def rimborsoDaLiquidazione (versato impostaLiquidata : Euro) : Euro := max 0 (versato - impostaLiquidata)

/-- @fonte tu_versamenti 76 6
Refunds of tax not due under art. 53 to qualifying EU companies or PEs are
made within one year of the documented request (or of later information). -/
def scadenzaRimborsoArt53 (richiesta acquisizioneElementi : Giorno) : Giorno :=
  max richiesta acquisizioneElementi + 365

/-- @fonte tu_versamenti 76 7
If not paid within that year, art. 83 c. 1 interest applies. -/
def interessiArt53Dovuti (scadenza pagamento : Giorno) : Bool := pagamento > scadenza

/-! ## Art. 77 — Rimborso d'ufficio -/

/-- @fonte tu_versamenti 77 1
For material errors or duplications due to the office, it refunds the
excess put on the roll. -/
def rimborsoErroreUfficio (iscritto dovuto : Euro) (erroreUfficio : Bool) : Euro :=
  if erroreUfficio then max 0 (iscritto - dovuto) else 0

/-- @fonte tu_versamenti 77 2
Same when certified withholdings exceed the tax assessed (art. 243), and for
credits from that assessment. -/
def rimborsoRitenuteEccedenti (ritenuteCertificate impostaLiquidata creditiLiquidazione : Euro) : Euro :=
  max 0 (ritenuteCertificate - impostaLiquidata) + creditiLiquidazione

/-- @fonte tu_versamenti 77 3
In the c. 2 case the office refunds by payment order. -/
def modalitaRimborsoArt77c2 : ModalitaRimborso := .ordinativoPagamento

/-! ## Art. 78 — Separazione e divorzio -/

/-- @fonte tu_versamenti 78 1
After separation or divorce, the IRPEF refund from a joint return may be
paid to each spouse for their share, on written notice to the office.
Returns (to this spouse, to the declarant). -/
def rimborsoConiugeSeparato (rimborso quotaPropria : Euro) (separatoODivorziato comunicazione : Bool) : Euro × Euro :=
  if separatoODivorziato && comunicazione then (quotaPropria, rimborso - quotaPropria) else (0, rimborso)

/-! ## Art. 79 — Esecuzione del rimborso -/

/-- @fonte tu_versamenti 79 1
The office notifies the taxpayer, and the assignee in art. 85 cases. -/
def destinatariAvviso (ceduto : Bool) : List String :=
  if ceduto then ["contribuente", "cessionario"] else ["contribuente"]

/-- @fonte tu_versamenti 79 2
The agente must also refund default interest collected. -/
def rimborsoConMora (rimborso moraRiscossa : Euro) : Euro := rimborso + moraRiscossa

/-- Entry of a refund list (c. 3). -/
structure VoceElencoRimborso where
  nominativo : String
  importo : Euro
  causa : String
  documenti : List String

/-- @fonte tu_versamenti 79 3
Refunds are listed by name with cause and supporting documents. -/
def voceRegolare (v : VoceElencoRimborso) : Bool := v.causa != "" && !v.documenti.isEmpty

/-- @fonte tu_versamenti 79 4
On the list the agente returns sums collected or sets them against
instalments due and not yet collected. Returns (cash refunded, offset). -/
def esecuzioneElenco (rimborso rateScaduteNonRiscosse : Euro) : Euro × Euro :=
  let comp := min rimborso rateScaduteNonRiscosse
  (rimborso - comp, comp)

/-- @fonte tu_versamenti 79 5
If the refund concerns instalments not yet collected, the agente records
the offset in its systems. -/
def annotaCompensazione (rateNonRiscosse : Bool) : Bool := rateNonRiscosse

/-! ## Art. 80 — Procedura automatizzata -/

/-- @fonte tu_versamenti 80 1
Refunds under artt. 76 c. 5 and 77 c. 2 from the art. 243 assessment use the
automated procedure. -/
def modalitaRimborsoLiquidazione (daArt76c5o77c2 : Bool) : ModalitaRimborso :=
  if daArt76c5o77c2 then .procedureAutomatizzata else .ordinativoPagamento

/-- @fonte tu_versamenti 80 2
Within the calendar year after the filing deadline, offices form refund
lists per tax year (name, return number, amount) with signed summaries. -/
def scadenzaListe (annoScadenzaDichiarazione : Nat) : Data := ⟨annoScadenzaDichiarazione + 1, 12, 31⟩

/-- @fonte tu_versamenti 80 3
The application prepares the lists and computes the art. 84 interest per
item; the central director signs them. -/
def voceElencoConInteressi (imposta interessiArt84 : Euro) : Euro × Euro := (imposta, interessiArt84)

/-- @fonte tu_versamenti 80 4
The central structure issues collective direct payment orders, payable also
by Poste guaranteed instruments; the lists are part of the orders. -/
def importoOrdinativo (voci : List Euro) : Euro := somma voci

/-- @fonte tu_versamenti 80 5
On request in the return, orders may be paid by credit to a bank account
(DPR 21/1984 art. 1 b). -/
inductive Estinzione | titoloCopertura | accreditoConto
  deriving DecidableEq, Repr

def modalitaEstinzione (richiestaAccredito : Bool) : Estinzione :=
  if richiestaAccredito then .accreditoConto else .titoloCopertura

/-- @fonte tu_versamenti 80 6
«Non si fa luogo al rimborso di somme il cui importo non eccede 12 euro.» -/
def rimborsoAutomatizzato (importo : Euro) : Euro := if importo ≤ euro 12 then 0 else importo

theorem art80_soglia : rimborsoAutomatizzato 1200 = 0 ∧ rimborsoAutomatizzato 1201 = 1201 := by decide

/-! ## Art. 81 — Conto fiscale -/

/-- @fonte tu_versamenti 81 1
The conto fiscale is mandatory for VAT-number holders, except those filing
jointly with the spouse. -/
def contoFiscaleObbligatorio (titolarePartitaIva dichiarazioneCongiunta : Bool) : Bool :=
  titolarePartitaIva && !dichiarazioneCongiunta

/-- @fonte tu_versamenti 81 2
One account per taxpayer for income tax and IVA; the administration may
allow more for multiple establishments. -/
def numeroContiAmmesso (n : Nat) (autorizzazionePiuStabilimenti : Bool) : Bool :=
  n == 1 || (n > 1 && autorizzazionePiuStabilimenti)

/-- @fonte tu_versamenti 81 3
«Il conto fiscale e' tenuto presso l'agente della riscossione.» -/
def tenutarioContoFiscale : Riscuotitore := .agenteRiscossione

/-- @fonte tu_versamenti 81 4
Refunds are paid directly by the art. 13 structure from special account
1778. -/
def contabilitaRimborsi : Nat := 1778

/-- @fonte tu_versamenti 81 6
a) within 60 days of a signed request, or 20 days of the office's notice,
with interest; b) no guarantee if not above 10% of payments on the account
(excluding roll payments, net of refunds) in the two years before;
c) above that, a five-year guarantee (TU IVA art. 116 c. 2), not needed when
based on the office's notice. Returns (deadline, guarantee needed). -/
def erogazioneContoFiscale (dataRichiesta : Giorno) (daComunicazioneUfficio : Bool)
    (importo versamentiBiennio : Euro) : Giorno × Bool :=
  let scad := if daComunicazioneUfficio then dataRichiesta + 20 else dataRichiesta + 60
  (scad, !daComunicazioneUfficio && 10 * importo > versamentiBiennio)

/-! ## Art. 82 — Recupero -/

/-- @fonte tu_versamenti 82 1
Wrongly refunded sums and interest are recovered by roll; the cartella must
be served, on pain of forfeiture, by 31 December of the third year after the
refund or, if later, the TU adempimenti art. 293 c. 1 term plus twelve
months. Dates as (year, month, day); the art. 293 term is an input. -/
def termineCartellaRecupero (annoRimborso : Nat) (terminiArt293 : Data) : Data :=
  let base : Data := ⟨annoRimborso + 3, 12, 31⟩
  let esteso : Data := { terminiArt293 with anno := terminiArt293.anno + 1 }
  if Data.leq base esteso then esteso else base

/-- @fonte tu_versamenti 82 2
If an assessment (art. 262 c. 1) is served after the refund, the sums unduly
refunded plus interest paid are put on the roll; the assessed tax bears art.
97 interest; the notice must state the amounts. -/
def iscrizioneDaAccertamento (rimborsatoIndebitamente interessiCorrisposti : Euro) (indicatoNellAvviso : Bool) : Euro :=
  if indicatoNellAvviso then rimborsatoIndebitamente + interessiCorrisposti else 0

/-! ## Art. 83 — Interessi per ritardato rimborso -/

/-- Whole semesters between two days (182.5-day semesters, as days×2/365). -/
def semestriInteri (dal al : Giorno) : Int := if al ≤ dal then 0 else (al - dal) * 2 / 365

/-- @fonte tu_versamenti 83 1
On tax paid in excess: «interesse del 1 per cento per ognuno dei semestri
interi, escluso il primo», between payment (or last roll instalment) and the
payment order. @parziale semesters computed as 182.5-day spans -/
def interessiRitardatoRimborso (eccedenza : Euro) (versamento ordinativo : Giorno) : Euro :=
  let s := max 0 (semestriInteri versamento ordinativo - 1)
  eccedenza * s / 100

/-- @fonte tu_versamenti 83 2
Also due in artt. 76 c. 5 and 77 c. 2 cases, from the second semester after
filing. -/
def interessiDaLiquidazione (eccedenza : Euro) (presentazione ordinativo : Giorno) : Euro :=
  interessiRitardatoRimborso eccedenza presentazione ordinativo

/-- @fonte tu_versamenti 83 3
Computed by the office in the relief list, borne by the body receiving the
tax. -/
def onereInteressi (enteDestinatarioGettito : String) : String := enteDestinatarioGettito

/-! ## Art. 84 — Interessi nella procedura automatizzata -/

/-- @fonte tu_versamenti 84 1
From the second calendar semester after the filing deadline to the payment
order, excluding the semester of the order. Semesters indexed as
2·year + (0 for Jan–Jun, 1 for Jul–Dec); rate 1% per semester (art. 83). -/
def semestreDi (d : Data) : Nat := 2 * d.anno + (if d.mese ≤ 6 then 0 else 1)

def interessiAutomatizzati (rimborso : Euro) (scadenzaDichiarazione emissioneOrdinativo : Data) : Euro :=
  let inizio := semestreDi scadenzaDichiarazione + 2
  let fine := semestreDi emissioneOrdinativo
  let n : Int := if fine > inizio then (fine - inizio : Nat) else 0
  rimborso * n / 100

theorem art84_esempio : interessiAutomatizzati 10000 ⟨2027, 10, 31⟩ ⟨2029, 3, 1⟩ = 100 := by decide

/-- @fonte tu_versamenti 84 2
Interest is paid by collective orders issued together with the refund
orders and referring to their lists. -/
def ordinativoInteressiCollegato (riferimentoElenchiRimborso : Bool) : Bool := riferimentoElenchiRimborso

/-- @fonte tu_versamenti 84 3
One single Poste guaranteed instrument per creditor for tax and interest. -/
def titoloUnico (imposta interessi : Euro) : Euro := imposta + interessi

/-- @fonte tu_versamenti 84 4
The interest receipt refers to the receipt of the art. 80 c. 4 refund order. -/
def quietanzaInteressiRegolare (riferimentoQuietanzaRimborso : Bool) : Bool := riferimentoQuietanzaRimborso

/-! ## Art. 85 — Cessione dei crediti chiesti a rimborso -/

/-- @fonte tu_versamenti 85 1
R.D. 2440/1923 artt. 69–70 apply to assignments of refund credits; the
assignee cannot re-assign; art. 83 c. 1 interest goes to the assignee. -/
def cessioneAmmessa (cedente_e_contribuente_originario : Bool) : Bool := cedente_e_contribuente_originario

/-- @fonte tu_versamenti 85 2
The assignee is jointly liable up to sums unduly refunded, if the recovery
acts are served on it. -/
def responsabilitaCessionario (indebitamenteRimborsato : Euro) (attiNotificati : Bool) : Euro :=
  if attiNotificati then indebitamenteRimborsato else 0

/-- @fonte tu_versamenti 85 3
The deed must be served on the office and on the agente keeping the conto
fiscale. -/
def cessioneOpponibile (notificaUfficio notificaAgente : Bool) : Bool := notificaUfficio && notificaAgente

/-! ## Art. 86 — Cessione nel gruppo -/

/-- @fonte tu_versamenti 86 4
Group: the parent and companies (spa, sapa, srl) held > 50% directly or
through controlled companies since the start of the previous period; in any
case entities consolidating under D.Lgs. 127/1991 and 136/2015. -/
def appartieneAlGruppo (quotaPermille : Nat) (dallInizioPeriodoPrecedente consolidato : Bool) : Bool :=
  consolidato || (quotaPermille > 500 && dallInizioPeriodoPrecedente)

/-- @fonte tu_versamenti 86 1
IRES excesses may be assigned in whole or part to group members without the
R.D. 2440/1923 formalities. -/
def cessioneGruppoAmmessa (cedenteNelGruppo cessionarioNelGruppo : Bool) : Bool :=
  cedenteNelGruppo && cessionarioNelGruppo

/-- @fonte tu_versamenti 86 2
Effective against the administration only if the assignor's return states
assignees and amounts. -/
def cessioneEfficace (indicataInDichiarazione consolidatoArt131 tassazioneGruppoArt3 : Bool) : Bool :=
  indicataInDichiarazione || consolidatoArt131 || tassazioneGruppoArt3

/-- @fonte tu_versamenti 86 3
For the IRES excess of the consolidated return (TU redditi art. 131),
missing indications do not make it ineffective. -/
theorem art86c3 (i g : Bool) : cessioneEfficace i true g = true := by cases i <;> rfl

/-- @fonte tu_versamenti 86 5
Art. 85 c. 2 joint liability applies. -/
def responsabilitaCessionarioGruppo (indebito : Euro) (attiNotificati : Bool) : Euro :=
  responsabilitaCessionario indebito attiNotificati

/-- @fonte tu_versamenti 86 6
Among group-taxation participants, missing indications of offsettable
excesses do not void the assignment, but the TU sanzioni art. 33 c. 1
penalty applies «nella misura massima». -/
def sanzioneMassimaArt33 (tassazioneGruppo indicazioniMancanti : Bool) : Bool := tassazioneGruppo && indicazioniMancanti

theorem art86c6_efficace (i : Bool) : cessioneEfficace i false true = true := by cases i <;> rfl

/-! ## Art. 87 — Divieto di anatocismo -/

/-- @fonte tu_versamenti 87 1
Interest on tax refunds «non producono in nessun caso interessi» (c.c. 1283):
the base for interest is the capital only. -/
def baseInteressiRimborso (capitale _interessiMaturati : Euro) : Euro := capitale

/-! ## Art. 88 — Interessi sui tributi indiretti -/

/-- @fonte tu_versamenti 88 1
On indirect taxes and withholdings not due after an administrative or court
decision, default interest at the DM rate runs from the refund claim (taxes)
or from payment (withholdings). -/
def decorrenzaInteressiIndiretti (ritenuta : Bool) (domanda versamento : Giorno) : Giorno :=
  if ritenuta then versamento else domanda

end LeanLeggi.Codice.Versamenti
