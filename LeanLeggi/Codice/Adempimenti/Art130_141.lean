import LeanLeggi.Codice.Adempimenti.Art120_129
/-!
# TU adempimenti e accertamento, artt. 130–141: procedura amichevole UE —
funzionamento e costi delle Commissioni, pareri, decisioni, esecuzione,
pubblicita'; cooperazione rafforzata per le stabili organizzazioni

@nonnormativo tu_adempimenti 130 1 the authorities agree the operating rules (content in c. 2)
@nonnormativo tu_adempimenti 138 1 delegation: operating procedures set by provvedimento
@nonnormativo tu_adempimenti 141 11 delegation: implementing modalities set by provvedimento
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-! ## Art. 130 — Norme di funzionamento -/

/-- Items of the operating rules, c. 2 a)–g). -/
inductive VoceFunzionamento
  | descrizioneQuestione | mandato | formaETipoProcedura | calendario | composizione
  | partecipazioneESpese | logistica
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 130 2 a
Description and features of the disputed question. -/
def voceA : VoceFunzionamento := .descrizioneQuestione
/-- @fonte tu_adempimenti 130 2 b
Mandate on questions of law and fact. -/
def voceB : VoceFunzionamento := .mandato
/-- @fonte tu_adempimenti 130 2 c
Form of the body and type of procedure if not the independent opinion. -/
def voceC : VoceFunzionamento := .formaETipoProcedura
/-- @fonte tu_adempimenti 130 2 d
Timetable. -/
def voceD : VoceFunzionamento := .calendario
/-- @fonte tu_adempimenti 130 2 e
Composition (number, names, qualifications, conflicts of interest). -/
def voceE : VoceFunzionamento := .composizione
/-- @fonte tu_adempimenti 130 2 f
Participation of the person and third parties, exchanges, costs, procedure. -/
def voceF : VoceFunzionamento := .partecipazioneESpese
/-- @fonte tu_adempimenti 130 2 g
Logistics and how the opinion is delivered. -/
def voceG : VoceFunzionamento := .logistica

/-- @fonte tu_adempimenti 130 2
The operating rules include a)–g). -/
def vociComplete : List VoceFunzionamento := [voceA, voceB, voceC, voceD, voceE, voceF, voceG]

/-- @fonte tu_adempimenti 130 3
For commissions under art. 125 c. 3 a) and b), only a), d), e), f). -/
def vociRichieste (casoAoB : Bool) : List VoceFunzionamento :=
  if casoAoB then [voceA, voceD, voceE, voceF] else vociComplete

/-- @fonte tu_adempimenti 130 4
Within 120 days of the request the Agency communicates a) the operating rules,
b) the date for the opinion, c) the applicable law and treaties. -/
def comunicazioneRegoleTempestiva (richiesta comunicazione : Data) : Bool := entroGiorni richiesta comunicazione 120

/-- @fonte tu_adempimenti 130 4 a
The operating rules. -/
def comunicazione130a : String := "norme di funzionamento"
/-- @fonte tu_adempimenti 130 4 b
The date by which the opinion is adopted. -/
def comunicazione130b : String := "data di adozione del parere"
/-- @fonte tu_adempimenti 130 4 c
References to the applicable national provisions and treaties. -/
def comunicazione130c : String := "disposizioni e convenzioni applicabili"

/-- @fonte tu_adempimenti 130 5
Otherwise independent persons and chair complete them on the Commission's
standard rules «entro due settimane» from set-up; failing that, the persons
may go to the Lazio court President or a foreign court. -/
def completamentoTempestivo (istituzione trasmissione : Data) : Bool := entroGiorni istituzione trasmissione 14

/-! ## Art. 131 — Costi -/

/-- @fonte tu_adempimenti 131 1 a
Expenses of independent persons, equal to the average reimbursed to senior
officials, shared equally between States. -/
def quotaSpeseStato (speseIndipendenti : Euro) (stati : Nat) : Euro :=
  if stati = 0 then 0 else speseIndipendenti / stati

/-- @fonte tu_adempimenti 131 1 b
Fees «non superiore a 1000 euro a persona al giorno» per meeting day. -/
def compensoMassimo (persone giorniRiunione : Nat) : Euro := 100000 * persone * giorniRiunione

/-- @fonte tu_adempimenti 131 1
Unless otherwise agreed (and save c. 3), a) and b) are shared equally among
States. -/
def costiAStati (diversoAccordo casoC3 : Bool) : Bool := !diversoAccordo && !casoC3

/-- @fonte tu_adempimenti 131 2
The person's own costs are not borne by the States. -/
def speseSoggettoAStati : Bool := false

/-- @fonte tu_adempimenti 131 3 a
Withdrawal of the MAP application. -/
def costiSoggetto131a (ritiro : Bool) : Bool := ritiro
/-- @fonte tu_adempimenti 131 3 b
Request after a rejection under art. 122 c. 2 found justified by the
commission, with the authorities' agreement. -/
def costiSoggetto131b (rigettoGiustificato accordoAutorita : Bool) : Bool := rigettoGiustificato && accordoAutorita

/-- @fonte tu_adempimenti 131 3
In a) or b) all c. 1 costs fall on the person. -/
def costiASoggetto (ritiro rigettoGiustificato accordoAutorita : Bool) : Bool :=
  costiSoggetto131a ritiro || costiSoggetto131b rigettoGiustificato accordoAutorita

/-! ## Art. 132 — Pareri della Commissione consultiva -/

/-- @fonte tu_adempimenti 132 1
For 125.3 a)/b) cases, decision on acceptance within six months of set-up,
notified within 30 days. -/
def decisioneAccettazioneTempestiva (istituzione decisione notifica : Data) : Bool :=
  entroMesi istituzione decisione 6 && entroGiorni decisione notifica 30

/-- @fonte tu_adempimenti 132 2
If the conditions of artt. 119 and 121 c. 2 are confirmed, on request of an
authority the MAP (art. 123) starts, its terms running from the notification. -/
def avvioProcedura (condizioniConfermate richiestaAutorita : Bool) : Bool :=
  condizioniConfermate && richiestaAutorita

/-- @fonte tu_adempimenti 132 3
If no authority asks within 60 days, the commission gives an opinion. -/
def parereDovutoC3 (notificaDecisione : Data) (richiesta : Option Data) : Bool :=
  !(richiesta.any (fun r => entroGiorni notificaDecisione r 60))

/-- @fonte tu_adempimenti 132 4
For 125.3 c) cases the commission gives an opinion. -/
def parereDovutoC4 (casoC : Bool) : Bool := casoC

/-- @fonte tu_adempimenti 132 5
Opinions within six months of set-up; in the c. 3 case set-up is deemed at the
end of the 60 days. -/
def scadenzaParere (istituzione : Data) (casoC3 : Bool) (notificaDecisione : Data) (proroga : Bool) : Data :=
  let base := if casoC3 then notificaDecisione.piuGiorni 60 else istituzione
  base.piuMesi (6 + if proroga then 3 else 0)

/-- @fonte tu_adempimenti 132 6
Extendable by three months, informing authorities and persons. -/
def prorogaParereMesi : Nat := 3

/-- @fonte tu_adempimenti 132 7
Opinion based on treaties and domestic law, by simple majority; ties: the
chair's vote prevails. -/
def esitoVoto (favorevoli contrari : Nat) (votoPresidente : Bool) : Bool :=
  if favorevoli > contrari then true else if contrari > favorevoli then false else votoPresidente

/-- @fonte tu_adempimenti 132 8
Opinions are in writing. -/
def parereFormaValida (scritto : Bool) : Bool := scritto

/-- @fonte tu_adempimenti 132 9
A final judgment or settlement after the request but before the opinion ends
the procedure. -/
def proceduraChiusaDaGiudicato (giudicatoDopoRichiestaPrimaParere : Bool) : Bool := giudicatoDopoRichiestaPrimaParere

/-- Grounds to refuse information to the commission. -/
structure MotiviRifiutoInformazioni where
  misureContrarieDiritto : Bool  -- a)
  nonOttenibili : Bool           -- b)
  segreti : Bool                 -- c)
  ordinePubblico : Bool          -- d)

/-- @fonte tu_adempimenti 132 10 a
Obtaining it requires administrative measures contrary to national law. -/
def rif132a (m : MotiviRifiutoInformazioni) : Bool := m.misureContrarieDiritto
/-- @fonte tu_adempimenti 132 10 b
Not obtainable under national law. -/
def rif132b (m : MotiviRifiutoInformazioni) : Bool := m.nonOttenibili
/-- @fonte tu_adempimenti 132 10 c
Trade, business, industrial or professional secrets. -/
def rif132c (m : MotiviRifiutoInformazioni) : Bool := m.segreti
/-- @fonte tu_adempimenti 132 10 d
Contrary to public policy. -/
def rif132d (m : MotiviRifiutoInformazioni) : Bool := m.ordinePubblico

/-- @fonte tu_adempimenti 132 10
Persons may provide information with the authorities' agreement and must on
request; authorities may refuse in a)–d). -/
def rifiutoInformazioniAmmesso (m : MotiviRifiutoInformazioni) : Bool :=
  rif132a m || rif132b m || rif132c m || rif132d m

/-- @fonte tu_adempimenti 132 11
Persons appear on the commission's request, or on their own request with the
authorities' agreement, personally or via an attorney. -/
def comparizioneAmmessa (richiestaCommissione richiestaSoggetto accordoAutorita : Bool) : Bool :=
  richiestaCommissione || (richiestaSoggetto && accordoAutorita)

/-! ## Art. 133 — Riservatezza -/

/-- @fonte tu_adempimenti 133 1
Members are bound by official secrecy. -/
def vincolatoAlSegreto (membroCommissione : Bool) : Bool := membroCommissione

/-- @fonte tu_adempimenti 133 2
Breach: c.p. art. 622 applies. -/
def normaPenaleViolazione : String := "art. 622 c.p."

/-- @fonte tu_adempimenti 133 3
Persons and representatives must not disclose; breach (unless a crime):
administrative sanction «da euro venticinquemila a euro
centoventicinquemila» (L. 689/1981). -/
def sanzioneRiservatezzaAmmessa (importo : Euro) (reato : Bool) : Bool :=
  !reato && 2500000 ≤ importo && importo ≤ 12500000

/-! ## Art. 134 — Decisione finale -/

/-- @fonte tu_adempimenti 134 1
Authorities agree within six months of notification of the opinion. -/
def scadenzaDecisioneFinale (notificaParere : Data) : Data := notificaParere.piuMesi 6

/-- @fonte tu_adempimenti 134 2
They may depart from the opinion; without agreement «esse sono vincolate da
tale parere». -/
def decisioneFinale {α : Type} (accordo : Option α) (parere : α) : α := accordo.getD parere

/-- @fonte tu_adempimenti 134 3
If the issue was settled after an Italian audit, the Agency redetermines the
tax up or down. -/
def rideterminazione134 := impostaRideterminata

/-- @fonte tu_adempimenti 134 4
«La decisione adottata non costituisce un precedente.» -/
def costituiscePrecedente : Bool := false

/-- @fonte tu_adempimenti 134 5
A final judgment or settlement after the opinion ends the procedure; the Agency
informs the others. -/
def chiusuraDopoParere (giudicatoDopoParere : Bool) : Bool := giudicatoDopoParere

/-- @fonte tu_adempimenti 134 6
Decision notified to the person «entro trenta giorni». -/
def notificaDecisioneTempestiva (adozione notifica : Data) : Bool := entroGiorni adozione notifica 30

/-- @fonte tu_adempimenti 134 7
Failing notification, appeal to the tax court under TU giustizia art. 128 to
obtain it. -/
def ricorsoOttemperanzaAmmesso (adozione : Data) (notifica : Option Data) (oggi : Data) : Bool :=
  match notifica with
  | some n => !notificaDecisioneTempestiva adozione n
  | none => !entro oggi (adozione.piuGiorni 30)

/-! ## Art. 135 — Esecuzione -/

/-- Effect of executing a decision. -/
inductive EsecuzioneDecisione | rimborsoOSgravio (importo : Euro) | riscossione (importo : Euro) | nessuna
  deriving Repr

/-- @fonte tu_adempimenti 135 1
Refund/abatement of tax not due or collection of tax due. -/
def esecuzione (impostaPrecedente impostaDecisione giaVersato : Euro) : EsecuzioneDecisione :=
  let d := impostaDecisione - impostaPrecedente
  if d > 0 then .riscossione (max 0 (d - giaVersato))
  else if d < 0 then .rimborsoOSgravio (-d)
  else .nessuna

/-- @fonte tu_adempimenti 135 2
The art. 293 cc. 1–4 terms are doubled for execution. -/
def termineEsecuzione (termineArt293 : Nat) : Nat := 2 * termineArt293

/-- @fonte tu_adempimenti 135 3
Penalties apply to higher taxes after redetermination, unless already settled
by the person. -/
def sanzioniSuMaggioriImposte (giaDefinite : Bool) : Bool := !giaDefinite

/-- @fonte tu_adempimenti 135 4
Sums already paid under the settlement are taken into account (`giaVersato`
in `esecuzione`). -/
def nettoGiaVersato (dovuto giaVersato : Euro) : Euro := max 0 (dovuto - giaVersato)

/-- @fonte tu_adempimenti 135 5
Executed only if the person accepts in writing «entro sessanta giorni» and
waives remedies; with pending litigation, proof of filed waiver within 60
days. -/
def decisioneAttuabile (comunicazione : Data) (accettazione : Option Data) (rinunciaImpugnazioni contenziosoPendente : Bool)
    (provaRinuncia : Option Data) : Bool :=
  accettazione.any (fun a => entroGiorni comunicazione a 60) && rinunciaImpugnazioni &&
  (!contenziosoPendente || provaRinuncia.any (fun p => entroGiorni comunicazione p 60))

/-- @fonte tu_adempimenti 135 6
Executed decisions are enforcement titles for collection and payment. -/
def titoloEsecutivo (attuata : Bool) : Bool := attuata

/-- @fonte tu_adempimenti 135 7
cc. 1–6 apply also to taxes already definitive in Italy. -/
def applicabileAncheSeDefinitiva : Bool := true

/-- @fonte tu_adempimenti 135 8
Non-execution: appeal under TU giustizia art. 128. -/
def ricorsoEsecuzioneAmmesso (eseguita : Bool) : Bool := !eseguita

/-- @fonte tu_adempimenti 135 9
An art. 134 decision cannot be executed if the Lazio court President finds an
independent person lacked art. 126 independence at appointment or decision. -/
def eseguibile134 (difettoIndipendenzaAccertato : Bool) : Bool := !difettoIndipendenzaAccertato

/-! ## Art. 136 — Pubblicita' -/

/-- What is published. -/
inductive Pubblicazione | integrale | sintesi deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 136 1
Full publication if the authorities agree and each person consents. -/
def pubblicazioneIntegraleAmmessa (accordoAutorita consensoTutti : Bool) : Bool := accordoAutorita && consensoTutti

/-- @fonte tu_adempimenti 136 2
Otherwise a summary (issue, subject, date, periods, legal basis, sector,
result, method). -/
def tipoPubblicazione (accordoAutorita consensoTutti : Bool) : Pubblicazione :=
  if pubblicazioneIntegraleAmmessa accordoAutorita consensoTutti then .integrale else .sintesi

/-- @fonte tu_adempimenti 136 3
Within 60 days of receiving the draft the person may ask to omit secrets or
information contrary to public policy. -/
def richiestaOmissioneTempestiva (ricezione richiesta : Data) : Bool := entroGiorni ricezione richiesta 60

/-- @fonte tu_adempimenti 136 4
The Agency promptly notifies the Commission of what will be published. -/
def pubblicazioneRegolare (notificataACommissioneUE : Bool) : Bool := notificataACommissioneUE

/-! ## Art. 137 — Disposizioni varie -/

/-- @fonte tu_adempimenti 137 1
Information requested under artt. 121 c. 1 and 123 c. 3 is protected by data
protection and secrecy rules. -/
def trattamentoInformazioniLecito (rispettaPrivacyESegreti : Bool) : Bool := rispettaPrivacyESegreti

/-- @fonte tu_adempimenti 137 2
The procedure does not bar domestic penalty proceedings. -/
def sanzioniPrecluse : Bool := false

/-- @fonte tu_adempimenti 137 3
With parallel proceedings for TU sanzioni artt. 74–85 conduct, the Agency may
suspend the procedures from acceptance to the final outcome. -/
def sospensioneAmmessa (procedimentoPenaleArt74_85 simultaneo : Bool) : Bool :=
  procedimentoPenaleArt74_85 && simultaneo

/-- @fonte tu_adempimenti 137 4
If the disputed question ceases to exist, procedures end immediately, with
reasons communicated. -/
def proceduraAttiva (questioneSussiste : Bool) : Bool := questioneSussiste

/-- @fonte tu_adempimenti 139 1
The section applies to applications filed from 1 July 2019 on income or
capital of periods starting 1 January 2018 or later. -/
def sezioneApplicabile (presentazione inizioPeriodo : Data) : Bool :=
  Data.leB ⟨2019, 7, 1⟩ presentazione && Data.leB ⟨2018, 1, 1⟩ inizioPeriodo

/-! ## Artt. 140–141 — Cooperazione e collaborazione rafforzata -/

/-- @fonte tu_adempimenti 140 1
Non-resident companies of groups with consolidated revenue «superiori a 1
miliardo» selling in Italy «per un ammontare superiore a 50 milioni» through
group residents or Italian PEs may use the procedure for the debts of a
possible PE. -/
def accessoCooperazioneRafforzata (ricaviConsolidati venditeItalia : Euro) (supportoGruppo : Bool) : Bool :=
  ricaviConsolidati > 100000000000 && venditeItalia > 5000000000 && supportoGruppo

/-- @fonte tu_adempimenti 140 2
They may ask the Agency to assess whether a PE exists, by an application to
access cooperative compliance. -/
def istanzaValutazioneSO (soggettoC1 ravvisaSO : Bool) : Bool := soggettoC1 && ravvisaSO

/-- @fonte tu_adempimenti 141 1
Consolidated turnover: the highest of the last three consolidated accounts
(previous year and the two before). -/
def fatturatoRilevante (ultimiTre : List Euro) : Euro := ultimiTre.foldl max 0

/-- @fonte tu_adempimenti 141 2
Italian sales: the highest of the last three accounts, including sales by
associated parties (TU redditi art. 119 c. 8). -/
def venditeItaliaRilevanti (proprie associate : List Euro) : Euro :=
  ((proprie.zip associate).map (fun p => p.1 + p.2)).foldl max 0

theorem fatturato_max : fatturatoRilevante [3, 9, 5] = 9 := by decide

/-- @fonte tu_adempimenti 141 3
If a PE is found, for periods whose filing deadline expired the office sends
an invitation under art. 349 c. 1 to settle the PE's debts. -/
def invitoArt349 (soConstatata termineDichiarazioneScaduto : Bool) : Bool :=
  soConstatata && termineDichiarazioneScaduto

/-- @fonte tu_adempimenti 141 4
Penalties for those paying under adhesion (art. 353 c. 1): TU sanzioni art.
69-viciester applies (outside this act). -/
def sanzioniSecondoArt69Viciester (estintiConAdesione : Bool) : Bool := estintiConAdesione

/-- @fonte tu_adempimenti 141 5
The crime of TU sanzioni art. 77 is not punishable if the PE debts (with
penalties and interest) are paid within the c. 4 terms. -/
def reatoArt77Punibile (debitiEstintiNeiTermini : Bool) : Bool := !debitiEstintiNeiTermini

/-- @fonte tu_adempimenti 141 6
Without adhesion or full payment, no c. 5 effect; the office assesses with
ordinary penalties by 31 December of the year after the invitation or the
adhesion act, even beyond art. 293. -/
def scadenzaAccertamento141 (invitoOAdesione : Data) : Data := ⟨invitoOAdesione.anno + 1, 12, 31⟩

def effettoNonPunibilita (adesioneSottoscritta versamentoIntegrale : Bool) : Bool :=
  adesioneSottoscritta && versamentoIntegrale

/-- @fonte tu_adempimenti 141 7
Within 30 days of the payments, the Agency informs the judicial authority. -/
def comunicazioneAGTempestiva (versamento comunicazione : Data) : Bool := entroGiorni versamento comunicazione 30

/-- @fonte tu_adempimenti 141 8
Those who paid may access cooperative compliance whatever the PE's turnover,
if the other requirements are met. -/
def accessoCollaborativoSO (debitiEstinti altriRequisiti : Bool) : Bool := debitiEstinti && altriRequisiti

/-- @fonte tu_adempimenti 141 9
Barred if the company (or its supporting entities) had formal knowledge of
audits, controls or criminal proceedings on the scope of the application. -/
def preclusioneCooperazione (conoscenzaSocieta conoscenzaSupporto : Bool) : Bool :=
  conoscenzaSocieta || conoscenzaSupporto

/-- @fonte tu_adempimenti 141 10
The art. 115 c. 1 c) advance ruling on PE existence remains available. -/
def ruling115cAmmesso (istanzaArt115c1c : Bool) (_cooperazioneRafforzata : Bool) : Bool := istanzaArt115c1c

end LeanLeggi.Codice.Adempimenti
