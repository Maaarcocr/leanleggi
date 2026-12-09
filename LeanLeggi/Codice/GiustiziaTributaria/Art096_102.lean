import LeanLeggi.Codice.GiustiziaTributaria.Art075_095
/-!
# TU giustizia tributaria (D.Lgs. 175/2024), artt. 96–102
Tutela cautelare, aiuti di Stato, sentenza semplificata, conciliazione.
-/
namespace LeanLeggi.Codice.GiustiziaTributaria
open LeanLeggi.Codice

/-! ## Art. 96 — Sospensione dell'atto impugnato -/

/-- @fonte tu_giustizia_trib 96 1
The appellant may ask the court where the case pends (or seized under art.
117) to suspend the act «se … puo' derivargli un danno grave ed
irreparabile», by reasoned request in the appeal or separate act served and
filed per art. 68. -/
def istanzaSospensioneAmmissibile (dannoGraveIrreparabile motivata notificataEDepositata : Bool) : Bool :=
  dannoGraveIrreparabile && motivata && notificataEDepositata

/-- @fonte tu_giustizia_trib 96 2
Hearing at the first useful chamber and «comunque non oltre il trentesimo
giorno» from the request; notice «almeno cinque giorni liberi prima»; never
the same hearing as the merits. -/
def trattazioneCautelareRegolare (istanza camera avviso udienzaMerito : Giorno) : Bool :=
  decide (camera ≤ istanza + 30) && decide (giorniLiberi avviso camera ≥ 5) && camera != udienzaMerito

/-- @fonte tu_giustizia_trib 96 3
In exceptional urgency the president, after a summary look at the merits, may
suspend provisionally by reasoned decree until the panel or single judge
decides. -/
def sospensionePresidenziale (eccezionaleUrgenza delibazioneMerito : Bool) : Bool :=
  eccezionaleUrgenza && delibazioneMerito

/-- Who issued the interim order. -/
inductive OrganoCautelare
  | collegioPrimo | monocratico | secondoGrado
  deriving DecidableEq, Repr

/-- Remedy against the interim order. -/
inductive RimedioCautelare
  | appelloSecondoGrado | reclamoCollegioPrimo | nessuno
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 96 4
Reasoned order at the same hearing; collegial first-degree order challengeable
before the second degree court within 15 days of communication; single-judge
order only by complaint to the first degree panel within 15 days (its
decision unappealable); second degree order unappealable. -/
def rimedioCautelare : OrganoCautelare → RimedioCautelare
  | .collegioPrimo => .appelloSecondoGrado
  | .monocratico => .reclamoCollegioPrimo
  | .secondoGrado => .nessuno

/-- @fonte tu_giustizia_trib 96 4 -/
def impugnazioneCautelareTempestiva (comunicazione proposizione : Giorno) : Bool :=
  decide (proposizione ≤ comunicazione + 15)

/-- @fonte tu_giustizia_trib 96 5
Suspension may be partial and conditional on the art. 127 c. 2 guarantee; no
guarantee for appellants with the «bollino di affidabilita' fiscale», i.e.
ISA reliability score ≥ 9 in the last three periods with an available score
before the appeal. -/
def bollinoAffidabilita (soggettoISA : Bool) (ultimiTrePunteggi : List Nat) : Bool :=
  soggettoISA && ultimiTrePunteggi.length == 3 && ultimiTrePunteggi.all (· ≥ 9)

/-- @fonte tu_giustizia_trib 96 5 -/
def garanziaRichiedibile (soggettoISA : Bool) (ultimiTrePunteggi : List Nat) : Bool :=
  !bollinoAffidabilita soggettoISA ultimiTrePunteggi

theorem bollino_ok : bollinoAffidabilita true [9, 10, 9] = true := by decide
theorem bollino_no : bollinoAffidabilita true [9, 8, 10] = false := by decide

/-- @fonte tu_giustizia_trib 96 6
With suspension, the merits hearing is fixed «non oltre novanta giorni dalla
pronuncia». -/
def merito96Tempestivo (pronuncia udienza : Giorno) : Bool := decide (udienza ≤ pronuncia + 90)

/-- @fonte tu_giustizia_trib 96 7
Suspension effects cease from publication of the judgment. -/
def sospensioneEfficace (concessa : Giorno) (pubblicazioneSentenza : Option Giorno) (oggi : Giorno) : Bool :=
  decide (concessa ≤ oggi) && match pubblicazioneSentenza with
    | some p => decide (oggi < p)
    | none => true

/-- @fonte tu_giustizia_trib 96 8
On changed circumstances the court may revoke or modify the interim measure
before judgment, on a reasoned request. -/
def revocaCautelareAmmessa (mutamentoCircostanze istanzaMotivata sentenzaEmessa : Bool) : Bool :=
  mutamentoCircostanze && istanzaMotivata && !sentenzaEmessa

/-- @fonte tu_giustizia_trib 96 9
During suspension, interest at the rate for administrative suspension (input
rate per mille per day). -/
def interessiSospensione (importo : Euro) (giorni : Nat) (tassoAnnuoMillesimi : Int) : Euro :=
  importo * tassoAnnuoMillesimi * giorni / (1000 * 365)

/-! ## Art. 97 — Aiuti di Stato -/

/-- Facts for suspending a State-aid recovery act. -/
structure FattiAiuti where
  graviMotiviIllegittimitaDecisione : Bool
  erroreEvidenteSoggetto : Bool
  erroreEvidenteCalcolo : Bool
  pregiudizioImminenteIrreparabile : Bool
  /-- applicant could challenge the decision under art. 263 TFEU -/
  legittimatoArt263 : Bool
  impugnatoArt263 : Bool
  chiestaSospensioneArt278 : Bool
  sospensioneArt278Negata : Bool

/-- @fonte tu_giustizia_trib 97 2
A request grounded on the illegitimacy of the decision cannot be granted if
the applicant, entitled under art. 263 TFEU, did not challenge it, or did not
seek suspension under art. 278, or sought and was refused it. -/
def motivoIllegittimitaUtilizzabile (f : FattiAiuti) : Bool :=
  !f.legittimatoArt263 || (f.impugnatoArt263 && f.chiestaSospensioneArt278 && !f.sospensioneArt278Negata)

/-- @fonte tu_giustizia_trib 97 1
Suspension only if cumulatively a) serious grounds of illegitimacy of the
recovery decision, or evident error on the person or the amount (within the
error), and b) imminent irreparable harm. -/
def sospensioneAiutiConcedibile (f : FattiAiuti) : Bool :=
  ((f.graviMotiviIllegittimitaDecisione && motivoIllegittimitaUtilizzabile f) ||
    f.erroreEvidenteSoggetto || f.erroreEvidenteCalcolo) &&
  f.pregiudizioImminenteIrreparabile

/-- @fonte tu_giustizia_trib 97 1
With an evident calculation error, suspension only within the error. -/
def importoSospendibileAiuti (f : FattiAiuti) (richiesto errore : Euro) : Euro :=
  if !sospensioneAiutiConcedibile f then 0
  else if f.erroreEvidenteCalcolo && !f.erroreEvidenteSoggetto && !f.graviMotiviIllegittimitaDecisione
  then min richiesto errore else richiesto

/-- @fonte tu_giustizia_trib 97 2
If suspension rests on illegitimacy of the decision: separate order
suspending the case and urgent preliminary reference to the CJEU, unless the
validity question is already pending there. -/
def rinvioPregiudizialeDovuto (f : FattiAiuti) (giaDeferita : Bool) : Bool :=
  f.graviMotiviIllegittimitaDecisione && motivoIllegittimitaUtilizzabile f && !giaDeferita

/-- @fonte tu_giustizia_trib 97 3
Art. 96 cc. 1, 2, 4, 5, 7, 8 apply; for c. 8 a change in EU law also counts. -/
def revocaCautelareAiuti (mutamentoCircostanze mutamentoDirittoUE istanza sentenza : Bool) : Bool :=
  revocaCautelareAmmessa (mutamentoCircostanze || mutamentoDirittoUE) istanza sentenza

/-- @fonte tu_giustizia_trib 97 4
Decided on the merits within 60 days of the suspension order; the order
lapses after 60 days unless re-examined and confirmed within them, for a
further non-extendable term ≤ 60 days; no summer suspension; the term is
suspended during a preliminary reference. Returns whether the suspension is
in force on day `oggi`. -/
def sospensioneAiutiEfficace (ordinanza oggi : Giorno) (conferma : Option (Giorno × Nat))
    (giorniRinvioUE : Nat) : Bool :=
  let fine := ordinanza + 60 + giorniRinvioUE
  decide (oggi ≤ fine) ||
  match conferma with
  | some (c, durata) => decide (c ≤ fine) && decide (durata ≤ 60) && decide (oggi ≤ c + durata)
  | none => false

/-- @fonte tu_giustizia_trib 97 5
Discussed in public hearing; the president drafts, signs and reads the
operative part at the hearing, «a pena di nullita'». -/
def sentenzaAiutiValida (udienzaPubblica dispositivoLettoInUdienza : Bool) : Bool :=
  udienzaPubblica && dispositivoLettoInUdienza

/-- @fonte tu_giustizia_trib 97 6
Filing «entro quindici giorni dalla lettura del dispositivo». -/
def depositoSentenzaAiutiTempestivo (lettura deposito : Giorno) : Bool := decide (deposito ≤ lettura + 15)

/-- @fonte tu_giustizia_trib 97 7
On appeal all terms except the one to appeal are halved; absolute priority. -/
def termineAppelloAiuti (termineOrdinario : Nat) (perProposizioneAppello : Bool) : Nat :=
  if perProposizioneAppello then termineOrdinario else termineOrdinario / 2

/-! ## Art. 98 — Sentenza semplificata -/

/-- Grounds for a simplified judgment. -/
inductive EsitoManifesto
  | fondatezza | inammissibilita | improcedibilita | infondatezza
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 98 1
At the interim stage (not on complaint), at least 20 days after the last
service, with complete adversarial process and evidence, parties heard, the
panel may decide the case by simplified judgment, unless a party announces
added grounds or a ruling on jurisdiction.
@fonte tu_giustizia_trib 98 2
Also before the single judge. -/
def definizioneCautelarePossibile (suReclamo : Bool) (ultimaNotifica oggi : Giorno)
    (contraddittorioCompleto istruttoriaCompleta partiSentite motiviAggiuntiORegolamento : Bool) : Bool :=
  !suReclamo && decide (oggi ≥ ultimaNotifica + 20) && contraddittorioCompleto && istruttoriaCompleta &&
  partiSentite && !motiviAggiuntiORegolamento

/-- @fonte tu_giustizia_trib 98 3
Simplified judgment when the appeal is manifestly well founded,
inadmissible, improcedibile or unfounded; reasoning may refer to the decisive
point or a conforming precedent. -/
def sentenzaSemplificataAmmessa (e : Option EsitoManifesto) : Bool := e.isSome

/-! ## Artt. 99–101 — Conciliazione -/

/-- Outcome of a conciliation. -/
inductive EsitoConciliazione
  | sentenzaCessazione | ordinanzaCessazioneParziale | decretoPresidente
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 99 1
Joint request signed by the parties personally or by counsel, for total or
partial settlement. -/
def istanzaConciliazioneValida (congiunta firmata : Bool) : Bool := congiunta && firmata

/-- @fonte tu_giustizia_trib 99 2
Hearing fixed and conditions met: judgment ending the matter; if partial,
order and continuation.
@fonte tu_giustizia_trib 99 3
Hearing not fixed: decree of the section president. -/
def esitoConciliazioneFuoriUdienza (trattazioneFissata parziale : Bool) : EsitoConciliazione :=
  if !trattazioneFissata then .decretoPresidente
  else if parziale then .ordinanzaCessazioneParziale else .sentenzaCessazione

/-- An executed conciliation agreement. -/
structure AccordoConciliativo where
  sommeDovute : Euro
  termini : List Giorno
  modalita : String
  sottoscritto : Bool

/-- @fonte tu_giustizia_trib 99 4
Perfected by signing the agreement stating sums, terms and methods; it is a
title for collection and for payments to the taxpayer. -/
def conciliazionePerfezionata (a : AccordoConciliativo) : Bool := a.sottoscritto && !a.termini.isEmpty

/-- @fonte tu_giustizia_trib 99 5
Also applies, if compatible, to cases pending before the Cassazione. -/
def conciliazioneAmmessaIn (o : Organo) : Bool :=
  match o with
  | .corte _ | .giudiceMonocratico | .cassazione => true
  | _ => false

/-- @fonte tu_giustizia_trib 100 1
Each party may request conciliation within the art. 80 c. 2 term (ten free
days before the hearing). -/
def istanzaConciliazioneInUdienzaTempestiva (deposito trattazione : Giorno) : Bool :=
  decide (giorniLiberi deposito trattazione ≥ 10)

/-- @fonte tu_giustizia_trib 100 2
At the hearing, if admissible, the court invites conciliation, possibly
adjourning to perfect it. -/
def invitoConciliazione (ammissibile : Bool) : Bool := ammissibile

/-- @fonte tu_giustizia_trib 100 3
Perfected by the minutes stating sums, terms and methods; a title for
collection and payment.
@fonte tu_giustizia_trib 101 4
Same for court-proposed conciliation. -/
def verbaleConciliazioneTitolo (verbaleRedatto sommeIndicate : Bool) : Bool := verbaleRedatto && sommeIndicate

/-- @fonte tu_giustizia_trib 100 4
The court declares extinction by judgment.
@fonte tu_giustizia_trib 101 5
Likewise after a court-proposed conciliation. -/
def formaEstinzioneConciliazione : FormaProvvedimento := .sentenza

/-- @fonte tu_giustizia_trib 101 1
The court may propose a settlement, having regard to the object and the
precedents. -/
def propostaConciliativaPossibile (possibile : Bool) : Bool := possibile

/-- @fonte tu_giustizia_trib 101 2
Out of hearing: communicated to the parties; at the hearing: communicated to
absent parties with a new hearing. -/
def comunicazioneProposta (inUdienza parteComparsa : Bool) : Bool := !inUdienza || !parteComparsa

/-- @fonte tu_giustizia_trib 101 3
Adjourned on request to perfect it; if not perfected, the case is heard at
the same hearing. -/
def rinvioPerConciliazione (richiesta : Bool) : Bool := richiesta

/-- @fonte tu_giustizia_trib 101 6
The proposal «non puo' costituire motivo di ricusazione o astensione». -/
def propostaMotivoRicusazione : Bool := false

/-! ## Art. 102 — Pagamento -/

/-- @fonte tu_giustizia_trib 102 1
Payment of the sums (or the first instalment) «entro venti giorni» from
signing the art. 99 agreement or drafting the art. 100/101 minutes; sanctions
reduced under art. 69-tricies TU sanzioni (input). -/
def pagamentoConciliazioneTempestivo (perfezionamento pagamento : Giorno) : Bool :=
  decide (pagamento ≤ perfezionamento + 20)

/-- @fonte tu_giustizia_trib 102 1 -/
def sommaDovutaConciliazione (imposta interessi sanzioniRidotteArt69tricies : Euro) : Euro :=
  imposta + interessi + sanzioniRidotteArt69tricies

/-- @fonte tu_giustizia_trib 102 3
Non-payment of the sums or of any instalment (incl. the first) by the due
date of the next one → enrolment (or art. 295 TU adempimenti notice) of the
remaining tax, interest and sanctions plus the art. 69-tricies-bis sanction.
`scadenze` = due dates of the instalments; `pagamenti` = payment date of each
(none = unpaid). -/
def decadenzaRateale (scadenze : List Giorno) (pagamenti : List (Option Giorno)) : Bool :=
  let coppie := scadenze.zip pagamenti
  (List.range coppie.length).any fun i =>
    match coppie[i]? , scadenze[i+1]? with
    | some (_, none), _ => true
    | some (_, some p), some prossima => decide (p > prossima)
    | _, _ => false

/-- @fonte tu_giustizia_trib 102 3 -/
def importoIscrizioneRuolo (residuoImpostaInteressiSanzioni sanzioneArt69triciesBis : Euro) : Euro :=
  residuoImpostaInteressiSanzioni + sanzioneArt69triciesBis

/-- @fonte tu_giustizia_trib 102 4
Instalments follow the rules for accertamento con adesione (art. 353 TU
adempimenti), in so far as compatible. The plan itself is computed from
the art. 353 encoding in `Collegamenti.SanzioniGiustizia.rateizzazioneSecondoArt353C`
(`LeanLeggi/Codice/Collegamenti/SanzioniGiustiziaA.lean`). -/
def rateizzazioneSecondoArt353 (pianoArt353 : List Euro) : List Euro := pianoArt353

end LeanLeggi.Codice.GiustiziaTributaria
