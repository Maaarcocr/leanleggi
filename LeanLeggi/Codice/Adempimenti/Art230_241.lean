import LeanLeggi.Codice.Adempimenti.Art229
/-!
# TU adempimenti e accertamento, artt. 230–241
DAC8: reporting crypto-asset service providers, due diligence, reporting,
registration of crypto-asset operators.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

namespace Cripto

/-! ## Art. 230 — Ambito soggettivo -/

/-- Nexus of a reporting provider with Italy (c. 1 b) 1)–4)). -/
inductive Collegamento | residenza | costituzione | gestione | sedeAbituale
  deriving DecidableEq, Repr

def Collegamento.numero : Collegamento → Nat
  | .residenza => 1 | .costituzione => 2 | .gestione => 3 | .sedeAbituale => 4

/-- Facts on a reporting provider. -/
structure Prestatore where
  /-- a) authorised in Italy (art. 63 MiCA) or notified (art. 60 MiCA) -/
  autorizzatoMiCAItalia : Bool
  /-- strongest Italian nexus under b), if any -/
  collegamentoItalia : Option Collegamento
  /-- nexus under which it reports in another reportable jurisdiction
  (b) 1)–4) analogue), with substantially equivalent duties (c. 9) -/
  collegamentoEstero : Option Collegamento
  obblighiEsteriEquivalenti : Bool
  /-- c. 7: notified the Agenzia that duties are met abroad on similar criteria -/
  notificaAgenzia : Bool
  /-- natural person -/
  personaFisica : Bool

/-- @fonte tu_adempimenti 230 1 a
@fonte tu_adempimenti 230 1 b
@fonte tu_adempimenti 230 3
@fonte tu_adempimenti 230 4
@fonte tu_adempimenti 230 5
@fonte tu_adempimenti 230 6
@fonte tu_adempimenti 230 7
@fonte tu_adempimenti 230 9
Subject to the section: MiCA-authorised in Italy (a), or b) resident,
incorporated, managed or with a regular place of business in Italy.
A b) provider is not subject when it reports abroad under substantially
equivalent rules (c. 9) on a stronger nexus: b) 2)–4) if resident there
(c. 3); b) 3)–4) if incorporated there (c. 4); b) 4) if managed there (c.
5); b) 4) natural persons resident there (c. 6); any b) on similar criteria
after notifying the Agenzia (c. 7). -/
def soggettoSezione (p : Prestatore) : Bool :=
  if p.autorizzatoMiCAItalia then true else
  match p.collegamentoItalia with
  | none => false
  | some ci =>
    let esonero := p.obblighiEsteriEquivalenti &&
      ((match p.collegamentoEstero with
        | some ce => ci.numero ≥ 2 && ce.numero < ci.numero
        | none => false) || p.notificaAgenzia)
    !esonero

/-- @fonte tu_adempimenti 230 2
@fonte tu_adempimenti 230 8
Providers operating in Italy through a branch are subject for reportable
transactions through that branch; not subject for transactions through a
branch in a reportable jurisdiction that discharges the duties there (if
equivalent, c. 9). -/
def operazioneSoggetta (tramiteSuccursaleItalia tramiteSuccursaleEstera succursaleEsteraAdempie
    equivalenti : Bool) (soggetto : Bool) : Bool :=
  tramiteSuccursaleItalia ||
  (soggetto && !(tramiteSuccursaleEstera && succursaleEsteraAdempie && equivalenti))

/-! ## Art. 231 -/

/-- @fonte tu_adempimenti 231 1
@fonte tu_adempimenti 231 2
Providers apply the procedures of artt. 232–235; a user is reportable from
the date it is identified as such. -/
def utenteOggettoDal (identificazione oggi : Data) : Bool := Data.le identificazione oggi

/-! ## Art. 232 — Persone fisiche -/

/-- @fonte tu_adempimenti 232 1
Self-certification obtained when the relationship is established or, for
pre-existing individual users, by 1 January 2027; reasonableness confirmed
on AML information. Returns the deadline. -/
def termineAutocertificazione (c : Cliente) : Data :=
  if utentePreesistente c then ⟨2027, 1, 1⟩ else c.dataRapporto

/-- @fonte tu_adempimenti 232 2
@fonte tu_adempimenti 233 3
On a change of circumstances making the self-certification inaccurate or
unreliable, the provider cannot rely on it and must obtain a valid one or a
reasonable explanation (with documentation where appropriate). -/
def puoBasarsiSuAutocertificazione (ragionevole cambiamentoCircostanze
    nuovaOValidaSpiegazione : Bool) : Bool :=
  ragionevole && (!cambiamentoCircostanze || nuovaOValidaSpiegazione)

/-! ## Art. 233 — Entità -/

/-- @fonte tu_adempimenti 233 1 a
@fonte tu_adempimenti 233 1 b
Entity self-certification (at onboarding, or by 1 Jan 2027 if
pre-existing); if no tax residence, residence follows the place of
effective management or principal office. An entity certified resident in
an EU State or qualified non-EU jurisdiction is reportable unless the
provider reasonably determines it is an excluded person. -/
def entitaUtenteOggetto (residenzaCertificata : Residenza) (determinatoEscluso : Bool) : Bool :=
  residenteGiurisdizioneOggetto residenzaCertificata && !determinatoEscluso

/-- @fonte tu_adempimenti 233 2
@fonte tu_adempimenti 233 2 a
@fonte tu_adempimenti 233 2 b
For a non-excluded entity, determine whether it has reportable controlling
persons, unless it is an active entity on its self-certification; AML
data may be relied on to identify them, and self-certifications to
determine their residence. -/
def verificaControllanti (escluso attivaDaAutocertificazione : Bool) : Bool :=
  !escluso && !attivaDaAutocertificazione

/-! ## Art. 234 — Validità autocertificazioni -/

/-- A self-certification. -/
structure Autocertificazione where
  firmataOConfermata : Bool
  dataCert : Data
  ricezione : Data
  nome : Bool
  indirizzo : Bool
  giurisdizioni : List String
  /-- jurisdictions for which a NIF is given -/
  nifPer : List String
  /-- jurisdictions (non-EU) that do not issue or do not require collecting NIF -/
  esentiNif : List String
  dataNascita : Bool := false
  /-- entity: controlling persons' info (unless they certified themselves) and roles -/
  datiControllanti : Bool := true
  criteriAttivaOEscluso : Bool := true

/-- @fonte tu_adempimenti 234 3
NIF not required for reportable non-EU jurisdictions that do not issue it
or whose law does not require its collection. -/
def nifCompleti (a : Autocertificazione) : Bool :=
  a.giurisdizioni.all (fun j => a.nifPer.contains j || a.esentiNif.contains j)

/-- @fonte tu_adempimenti 234 1 a
@fonte tu_adempimenti 234 1 b
@fonte tu_adempimenti 234 1 c
@fonte tu_adempimenti 234 1 d
@fonte tu_adempimenti 234 1 e
Valid only if signed or confirmed, dated no later than receipt, with name,
residence address, tax residences, NIF for each reportable jurisdiction,
date of birth. -/
def autocertPersonaValida (a : Autocertificazione) : Bool :=
  a.firmataOConfermata && Data.le a.dataCert a.ricezione && a.nome && a.indirizzo &&
  !a.giurisdizioni.isEmpty && nifCompleti a && a.dataNascita

/-- @fonte tu_adempimenti 234 2 a
@fonte tu_adempimenti 234 2 b
@fonte tu_adempimenti 234 2 c
@fonte tu_adempimenti 234 2 d
@fonte tu_adempimenti 234 2 e
@fonte tu_adempimenti 234 2 f
Entity: signed/confirmed, dated, legal name, address, residences, NIF;
for entities other than active or excluded, controlling persons' data and
roles; criteria met to be active or excluded. -/
def autocertEntitaValida (a : Autocertificazione) (attivaOEsclusa : Bool) : Bool :=
  a.firmataOConfermata && Data.le a.dataCert a.ricezione && a.nome && a.indirizzo &&
  !a.giurisdizioni.isEmpty && nifCompleti a && (attivaOEsclusa || a.datiControllanti) &&
  a.criteriAttivaOEscluso

/-! ## Art. 235 -/

/-- @fonte tu_adempimenti 235 1
A provider that is also a financial institution may rely on CRS due
diligence (DM 28 Dec 2015 annex A sections III and V); a self-certification
obtained for other tax purposes may be used if it meets art. 234. -/
def autocertRiutilizzabile (validaArt234 : Bool) : Bool := validaArt234

/-- @fonte tu_adempimenti 235 2
Third parties may be used; the provider «resta responsabile». -/
def responsabileDD (_tramiteTerzi : Bool) : String := "prestatore con obbligo di comunicazione"

/-! ## Art. 236 — Comunicazione -/

/-- @fonte tu_adempimenti 236 1
From the reference period starting 1 Jan 2026, report by 30 June of the
following year. -/
def termineComunicazioneCripto (anno : Int) : Option Data :=
  if anno ≥ 2026 then some ⟨anno + 1, 6, 30⟩ else none

/-- A reportable transaction with its classification for c. 1 c). -/
inductive Voce
  | acquistoFiat | cessioneFiat | acquistoCripto | cessioneCripto | pagamentoDettaglio
  | trasferimentoIn | trasferimentoOut | versoIndirizziNonAssociati
  deriving DecidableEq, Repr

/-- One transaction: kind, amount (gross in fiat for 2)–3), fair market
value otherwise), units. -/
structure Mov where
  voce : Voce
  importo : Euro
  unita : Nat

/-- Aggregates per line: (amount, units, number of transactions). -/
def aggregato (ms : List Mov) (v : Voce) : Euro × Nat × Nat :=
  let f := ms.filter (·.voce == v)
  (f.foldl (fun s m => s + m.importo) 0, f.foldl (fun s m => s + m.unita) 0, f.length)

/-- @fonte tu_adempimenti 236 1 a
@fonte tu_adempimenti 236 1 b
@fonte tu_adempimenti 236 1 c
@fonte tu_adempimenti 236 3
@fonte tu_adempimenti 236 4
@fonte tu_adempimenti 236 5
For each reportable user (or entity with reportable controlling persons):
a) identity data of user/controlling persons and roles; b) provider's
identity; c) per type of reportable crypto-asset, 1) its name and 2)–9)
aggregates (gross amount or fair market value, units, number) for fiat
purchases, fiat disposals, crypto purchases, crypto disposals, retail
payments, transfers in, transfers out, transfers to unassociated addresses
(9: value and units only). Fiat amounts in the fiat paid/received
(a single currency if several, converted consistently); fair market values
in a single currency; the currency is stated. -/
def rigaTipo (ms : List Mov) : List (Voce × (Euro × Nat × Nat)) :=
  [.acquistoFiat, .cessioneFiat, .acquistoCripto, .cessioneCripto, .pagamentoDettaglio,
   .trasferimentoIn, .trasferimentoOut, .versoIndirizziNonAssociati].map fun v =>
    let (a, u, n) := aggregato ms v
    (v, (a, u, if v == .versoIndirizziNonAssociati then 0 else n))

/-- Identity items for a reportable person. -/
inductive DatoIdentita
  | nome | indirizzo | giurisdizioni | nif | dataNascita | luogoNascita | ruolo | idServizioIdentificazione
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 236 2
@fonte tu_adempimenti 236 6
@fonte tu_adempimenti 236 8
With an identification service confirmation: name, service identifier and
issuing State(s), roles. Place of birth omitted if not held and not
required to be obtained; NIF omitted for non-EU jurisdictions not issuing
or not requiring it. -/
def datiIdentitaDaComunicare (personaFisica servizioIdentificazione luogoNascitaPosseduto
    nifEsente controllante : Bool) : List DatoIdentita :=
  if servizioIdentificazione then
    [.nome, .idServizioIdentificazione] ++ (if controllante then [.ruolo] else [])
  else
    [.nome, .indirizzo, .giurisdizioni] ++ (if nifEsente then [] else [.nif]) ++
    (if personaFisica then [.dataNascita] ++ (if luogoNascitaPosseduto then [.luogoNascita] else []) else []) ++
    (if controllante then [.ruolo] else [])

/-- @fonte tu_adempimenti 236 7
A b) 1)–4) provider need not report a person it reports in a non-EU
jurisdiction having an effective qualifying agreement with the person's
residence jurisdiction. -/
def esoneroComunicazioneExtraUE (collegamentoB : Bool) (comunicaInGiurisdizioneConAccordo : Bool) : Bool :=
  collegamentoB && comunicaInGiurisdizioneConAccordo

/-! ## Art. 237 -/

/-- @fonte tu_adempimenti 237 1
After two reminders following the first request and at least sixty days
from it, the provider prevents the user who did not provide the information
from carrying out reportable transactions. -/
def bloccoUtente (richiesta oggi : Data) (solleciti : Nat) (fornite : Bool) : Bool :=
  !fornite && solleciti ≥ 2 && Data.le (richiesta.addGiorni 60) oggi

/-- @fonte tu_adempimenti 237 2
Records kept until 31 December of the tenth year after the year the
information was or should have been reported. -/
def conservazioneCripto (anno : Int) : Data := Data.fineAnno (anno + 10)

/-! ## Art. 238 — Registrazione gestori -/

/-- @fonte tu_adempimenti 238 1
@fonte tu_adempimenti 238 2
@fonte tu_adempimenti 238 3
A crypto-asset operator (lett. h)) bound to report in Italy under art. 230
c. 1 b) or c. 2 registers with the Agenzia before the end of the reporting
period of art. 236; if it meets the conditions in more Member States, it
registers with one of them; no registration if exempt under art. 230 cc.
3–8 because it reports in another State or qualified jurisdiction.
Returns the registration deadline in Italy (if due). -/
def termineRegistrazioneGestore (anno : Int) (gestoreObbligatoItalia altriStati sceltaItalia
    esoneratoArt230 : Bool) : Option Data :=
  if gestoreObbligatoItalia && !esoneratoArt230 && (!altriStati || sceltaItalia) then
    termineComunicazioneCripto anno
  else none

/-- @fonte tu_adempimenti 238 4 a
@fonte tu_adempimenti 238 4 b
@fonte tu_adempimenti 238 4 c
@fonte tu_adempimenti 238 4 d
@fonte tu_adempimenti 238 4 e
@fonte tu_adempimenti 238 4 f
@fonte tu_adempimenti 238 6
Registration data: name, postal and electronic addresses, NIF if issued,
Member States of reportable users, qualified non-EU jurisdictions under
art. 230 cc. 3–6 and 8; changes are communicated. -/
structure RegistrazioneGestore where
  denominazione : Bool
  indirizzoPostale : Bool
  indirizziElettronici : Bool
  nif : Option String
  statiUtenti : List String
  giurisdizioniQualificate : List String

def registrazioneGestoreCompleta (r : RegistrazioneGestore) : Bool :=
  r.denominazione && r.indirizzoPostale && r.indirizziElettronici

/-- @fonte tu_adempimenti 238 5
Registration takes effect from the next report. -/
def effettoRegistrazione (prossimaComunicazione : Data) : Data := prossimaComunicazione

/-- @fonte tu_adempimenti 238 7 a
@fonte tu_adempimenti 238 7 b
@fonte tu_adempimenti 238 7 c
@fonte tu_adempimenti 238 7 d
Deletion: no more reportable users in the EU (notified), reasons to
believe it ceased, no longer an operator under 229 h), or revoked. -/
def cancellazioneGestore (notificaNessunUtente cessazionePresunta nonPiuGestore revocato : Bool) : Bool :=
  notificaNessunUtente || cessazionePresunta || nonPiuGestore || revocato

/-- @fonte tu_adempimenti 238 8
On failure to report, the Agenzia revokes registration at least 30 and at
most 90 days after the second reminder (sanctions of art. 35-bis TU
sanzioni apply as well). Returns the admissible window. -/
def finestraRevocaGestore (secondoSollecito : Data) : Data × Data :=
  (secondoSollecito.addGiorni 30, secondoSollecito.addGiorni 90)

/-- @fonte tu_adempimenti 238 9
An operator revoked in another Member State may register in Italy only
after giving adequate guarantees of compliance, including outstanding
reports. -/
def registrazioneDopoRevoca (revocatoAltroStato garanzie : Bool) : Bool := !revocatoAltroStato || garanzie

/-! ## Art. 239 -/

/-- @fonte tu_adempimenti 239 1
By 31 December each year Banca d'Italia and CONSOB send the Agenzia the list
of CASPs authorised (art. 63 MiCA) or notified (art. 60). -/
def termineElencoCASP (anno : Int) : Data := Data.fineAnno anno

/-! ## Art. 240 -/

/-- @fonte tu_adempimenti 240 1
@fonte tu_adempimenti 240 2 a
@fonte tu_adempimenti 240 2 b
The Agenzia and providers are controllers when they determine purposes
and means; providers inform data subjects of collection and transfer, and
give GDPR information in time and in any case before reporting. -/
def informativaCriptoTempestiva (informativa comunicazione : Data) : Bool := Data.lt informativa comunicazione

/-- Compliance of a provider towards one data subject (c. 2): a) notice of
collection and transfer under dir. 2011/16; b) GDPR / D.Lgs. 196/2003
information given, and before the report. -/
def informativaCriptoAdempiuta (avvisoRaccoltaTrasferimento : Bool) (dataInformativaGDPR : Option Data)
    (comunicazione : Data) : Bool :=
  avvisoRaccoltaTrasferimento &&
  (match dataInformativaGDPR with
   | some d => informativaCriptoTempestiva d comunicazione
   | none => false)

/-! ## Art. 241 -/

/-- @fonte tu_adempimenti 241 2
List of qualified non-EU jurisdictions published on the MEF and Agenzia
websites by 15 May each year. -/
def terminePubblicazioneElenco (anno : Int) : Data := ⟨anno, 5, 15⟩

/-!
@nonnormativo tu_adempimenti 238 10 delegation to the Agenzia director's measure
@nonnormativo tu_adempimenti 239 2 delegation to an Agenzia measure of transmission modalities
@nonnormativo tu_adempimenti 241 1 delegation to the Agenzia director's measure of modalities and terms
-/

end Cripto
end LeanLeggi.Codice.Adempimenti.ParteB
