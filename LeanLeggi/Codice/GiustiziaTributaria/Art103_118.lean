import LeanLeggi.Codice.GiustiziaTributaria.Art096_102
/-!
# TU giustizia tributaria (D.Lgs. 175/2024), artt. 103–118
Impugnazioni: appello, ricorso per cassazione, rinvio.
-/
namespace LeanLeggi.Codice.GiustiziaTributaria
open LeanLeggi.Codice

/-! ## Artt. 103–105 — Disposizioni generali e termini -/

/-- @fonte tu_giustizia_trib 103 1
C.p.c. book II, title III, chapter I applies to appeals «fatto salvo quanto
disposto nel presente testo unico». -/
def applicaCPCImpugnazioni (dispostoTU : Bool) : Bool := !dispostoTU

/-- @fonte tu_giustizia_trib 104 1
Means of appeal: appello, ricorso per cassazione, revocazione. -/
inductive MezzoImpugnazione
  | appello | cassazione | revocazione
  deriving DecidableEq, Repr

/-- Grounds of revocazione under art. 395 c.p.c. (numbers 1–6). -/
abbrev MotivoRevocazione := Nat

/-- @fonte tu_giustizia_trib 105 2
For revocazione on art. 395 nn. 1, 2, 3, 6 c.p.c. the 60 days run from the
discovery of fraud, the declaration of falsity, the recovery of the document,
or the final judgment on the judge's fraud. -/
def decorrenzaRevocazione (motivo : MotivoRevocazione) (notifica scoperta : Giorno) : Giorno :=
  if motivo ∈ [1, 2, 3, 6] then scoperta else notifica

/-- @fonte tu_giustizia_trib 105 1
Unless the law says otherwise, sixty days from service at a party's request,
save art. 87 c. 3 (long term when not served). -/
def impugnazioneTempestiva (m : MezzoImpugnazione) (motivo : MotivoRevocazione)
    (notifica scoperta proposizione : Giorno) : Bool :=
  let inizio := if m == .revocazione then decorrenzaRevocazione motivo notifica scoperta else notifica
  decide (proposizione ≤ inizio + 60)

theorem revocazione_dolo : impugnazioneTempestiva .revocazione 1 0 100 150 = true := by decide

/-! ## Art. 106 — Appello e sospensione in appello -/

/-- @fonte tu_giustizia_trib 106 1
First degree judgments are appealed to the second degree court competent
under art. 48 c. 2. -/
def appelloCompetente (regionePrimo regioneSecondo : String) : Bool :=
  corteAppelloCompetente regionePrimo regioneSecondo

/-- @fonte tu_giustizia_trib 106 2
The appellant may ask to suspend wholly or partly the enforceability «se
sussistono gravi e fondati motivi». -/
def sospensioneSentenzaAppelloAmmessa (graviEFondatiMotivi : Bool) : Bool := graviEFondatiMotivi

/-- @fonte tu_giustizia_trib 106 3
Hearing within 30 days of the request, notice at least five free days before.
@fonte tu_giustizia_trib 106 7
Never the same hearing as the merits. -/
def trattazioneSospensioneAppello (istanza camera avviso udienzaMerito : Giorno) : Bool :=
  trattazioneCautelareRegolare istanza camera avviso udienzaMerito

/-- @fonte tu_giustizia_trib 106 4
In exceptional urgency, after a summary look at the merits, the president
may suspend by reasoned decree until the panel decides. -/
def sospensionePresidenzialeAppello (urgenza delibazione : Bool) : Bool := urgenza && delibazione

/-- @fonte tu_giustizia_trib 106 5
The panel decides by reasoned order «non impugnabile». -/
def ordinanzaSospensioneAppelloImpugnabile : Bool := false

/-- @fonte tu_giustizia_trib 106 6
Suspension may be conditional on the art. 127 c. 2 guarantee; art. 96 c. 9
interest applies. -/
def interessiSospensioneAppello (importo : Euro) (giorni : Nat) (tasso : Int) : Euro :=
  interessiSospensione importo giorni tasso

/-! ## Art. 107 — Forma dell'appello -/

structure Appello where
  corte : Bool
  appellanteEParti : Bool
  estremiSentenza : Bool
  fatti : Bool
  oggetto : Bool
  motiviSpecifici : Bool
  sottoscrizioneArt64c3 : Bool

/-- @fonte tu_giustizia_trib 107 1
Inadmissible if any element is missing or absolutely uncertain, or not
signed under art. 64 c. 3. -/
def appelloAmmissibileForma (a : Appello) : Bool :=
  a.corte && a.appellanteEParti && a.estremiSentenza && a.fatti && a.oggetto && a.motiviSpecifici &&
  a.sottoscrizioneArt64c3

/-- @fonte tu_giustizia_trib 107 2
Brought under art. 66 against all parties of the first degree, filed under
art. 68 cc. 1–3 (within 30 days). -/
def appelloRegolare (partiPrimoGrado destinatari : List String) (proposizione deposito : Giorno) : Bool :=
  partiPrimoGrado.all destinatari.contains && decide (deposito ≤ proposizione + 30)

/-- @fonte tu_giustizia_trib 107 3
After filing, the second degree secretariat requests the first degree file
with a certified copy of the judgment. -/
def fascicoloTrasmessoCompleto (copiaAutenticaSentenza : Bool) : Bool := copiaAutenticaSentenza

/-! ## Art. 108 — Controdeduzioni e appello incidentale -/

/-- @fonte tu_giustizia_trib 108 1
Other parties appear as under art. 69 (60 days) by counter-arguments. -/
def costituzioneAppellatoTempestiva (ricezione costituzione : Giorno) : Bool :=
  costituzioneResistenteTempestiva ricezione costituzione

/-- @fonte tu_giustizia_trib 108 2
Cross-appeal only in the same act, on pain of inadmissibility. -/
def appelloIncidentaleAmmissibile (nelloStessoAtto costituzioneTempestiva : Bool) : Bool :=
  nelloStessoAtto && costituzioneTempestiva

/-! ## Artt. 109–112 — Poteri, preclusioni, prove -/

/-- @fonte tu_giustizia_trib 109 1
Second degree presidents have the powers of first degree presidents. -/
def poteriPresidenteSecondo (poterePrimoGrado : Bool) : Bool := poterePrimoGrado

/-- @fonte tu_giustizia_trib 110 1
Questions and objections not upheld and not specifically raised again on
appeal are deemed waived. -/
def questioneRinunciata (accoltaInPrimo riproposta : Bool) : Bool := !accoltaInPrimo && !riproposta

/-- @fonte tu_giustizia_trib 111 1
No new claims on appeal (declared inadmissible ex officio), but interest
accrued after the judgment may be sought.
@fonte tu_giustizia_trib 111 2
No new objections unless raisable ex officio. -/
def domandaAppelloAmmissibile (nuova interessiPostSentenza : Bool) : Bool := !nuova || interessiPostSentenza

/-- @fonte tu_giustizia_trib 111 2 -/
def eccezioneAppelloAmmissibile (nuova rilevabileDUfficio : Bool) : Bool := !nuova || rilevabileDUfficio

/-- @fonte tu_giustizia_trib 112 1
No new evidence or documents unless indispensable for the decision or the
party proves it could not produce them earlier for a cause not attributable
to it. -/
def nuovaProvaAppello (indispensabile impossibilitaNonImputabile : Bool) : Bool :=
  indispensabile || impossibilitaNonImputabile

/-- @fonte tu_giustizia_trib 112 2
Added grounds when the party learns of documents, not produced by the others
in first degree, revealing defects of the acts. -/
def motiviAggiuntiAppello (documentiNonProdottiInPrimo emergonoVizi : Bool) : Bool :=
  documentiNonProdottiInPrimo && emergonoVizi

/-- @fonte tu_giustizia_trib 112 3
Never allowed: filing on appeal the notices of service of the contested act
or of its presupposed acts, which could be produced in first degree. -/
def depositoNotificheInAppello (notificaAttoOPresupposto : Bool) : Bool := !notificaAttoOPresupposto

/-! ## Art. 113 — Rimessione al primo grado -/

/-- Grounds for remand c. 1 a)–e). -/
inductive MotivoRimessione
  | a_competenzaOGiurisdizioneNegata | b_contraddittorioIrregolare | c_estinzioneErrataSuReclamo
  | d_collegioIllegittimo | e_mancaSottoscrizione
  deriving DecidableEq, Repr

/-- Outcome on appeal. -/
inductive EsitoAppello
  | rimessione | decisioneNelMerito
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 113 1
Remand to the first degree court in cases a)–e).
@fonte tu_giustizia_trib 113 2
Otherwise the court decides on the merits, renewing null acts if needed. -/
def esitoAppello (m : Option MotivoRimessione) : EsitoAppello :=
  if m.isSome then .rimessione else .decisioneNelMerito

/-- @fonte tu_giustizia_trib 113 3
After the remand judgment is final, the second degree secretariat sends the
file within 30 days ex officio, without resumption by the parties. -/
def trasmissioneRimessioneTempestiva (giudicato trasmissione : Giorno) : Bool :=
  decide (trasmissione ≤ giudicato + 30)

/-! ## Artt. 114–115 -/

/-- @fonte tu_giustizia_trib 114 1
An appeal declared inadmissible cannot be brought again, even within the
term. -/
def appelloRiproponibile (giaDichiaratoInammissibile : Bool) : Bool := !giaDichiaratoInammissibile

/-- @fonte tu_giustizia_trib 115 1
First degree rules apply on appeal if applicable and compatible. -/
def normaPrimoGradoApplicabile (applicabile incompatibile : Bool) : Bool := applicabile && !incompatibile

/-! ## Art. 116 — Ricorso per cassazione -/

/-- @fonte tu_giustizia_trib 116 1
Against second degree judgments, cassation for grounds nn. 1–5 of art. 360
c. 1 c.p.c.
@fonte tu_giustizia_trib 116 3
By agreement of the parties, first degree judgments may go directly to
cassation under art. 360 c. 1 n. 3 (per saltum). -/
def cassazioneAmmessa (g : Grado) (motivo360 : Nat) (accordoParti : Bool) : Bool :=
  match g with
  | .secondo => decide (1 ≤ motivo360) && decide (motivo360 ≤ 5)
  | .primo => accordoParti && motivo360 == 3

/-- @fonte tu_giustizia_trib 116 2
C.p.c. rules apply to cassation «in quanto compatibili» with the TU. -/
def normaCPCCassazione (compatibile : Bool) : Bool := compatibile

/-! ## Art. 117 — Sospensione della sentenza impugnata per cassazione -/

/-- @fonte tu_giustizia_trib 117 1
The party that appealed to cassation may ask the court that issued the
judgment to suspend it, to avoid grave and irreparable harm.
@fonte tu_giustizia_trib 117 6
Only if it proves it has filed the cassation appeal. -/
def sospensionePendenteCassazione (dannoGraveIrreparabile ricorsoDepositatoProvato : Bool) : Bool :=
  dannoGraveIrreparabile && ricorsoDepositatoProvato

/-- @fonte tu_giustizia_trib 117 2
Hearing within 30 days, notice «almeno dieci giorni liberi prima». -/
def trattazioneSospensioneCassazione (istanza camera avviso : Giorno) : Bool :=
  decide (camera ≤ istanza + 30) && decide (giorniLiberi avviso camera ≥ 10)

/-- @fonte tu_giustizia_trib 117 3
In exceptional urgency, the president may suspend by reasoned decree. -/
def sospensionePresidenzialeCassazione (urgenza : Bool) : Bool := urgenza

/-- @fonte tu_giustizia_trib 117 4
The panel decides by reasoned order «non impugnabile». -/
def ordinanzaSospensioneCassazioneImpugnabile : Bool := false

/-- @fonte tu_giustizia_trib 117 5
Guarantee of art. 127 c. 2 may be required; art. 96 c. 9 interest applies. -/
def interessiSospensioneCassazione (importo : Euro) (giorni : Nat) (tasso : Int) : Euro :=
  interessiSospensione importo giorni tasso

/-! ## Art. 118 — Giudizio di rinvio -/

/-- @fonte tu_giustizia_trib 118 1
Resumption against all parties personally «entro il termine perentorio di sei
mesi dalla pubblicazione della sentenza».
@fonte tu_giustizia_trib 118 2
Otherwise, or on a later cause of extinction, «l'intero processo si
estingue». -/
def rinvioEstinto (pubblicazione : Mese) (riassunzione : Option Mese) (causaEstinzioneSuccessiva : Bool) : Bool :=
  causaEstinzioneSuccessiva ||
  match riassunzione with
  | none => true
  | some r => decide (r.indice > (pubblicazione.piu 6).indice)

/-- @fonte tu_giustizia_trib 118 3
The rules of the court of remand apply; a certified copy of the cassation
judgment must be produced on pain of inadmissibility. -/
def riassunzioneAmmissibile (copiaAutenticaCassazione : Bool) : Bool := copiaAutenticaCassazione

/-- @fonte tu_giustizia_trib 118 4
Parties keep their procedural position and cannot make different requests,
save adjustments required by the cassation judgment. -/
def richiestaRinvioAmmessa (giaFormulata adeguamentoImposto : Bool) : Bool := giaFormulata || adeguamentoImposto

/-- @fonte tu_giustizia_trib 118 5
After filing, the secretariat requests the file from the Cassazione registry. -/
def fascicoloRichiestoA : Organo := .cassazione

end LeanLeggi.Codice.GiustiziaTributaria
