import LeanLeggi.Codice.Adempimenti.Art210_218
/-!
# TU adempimenti e accertamento, artt. 219–228
DAC7 reporting, registration and exchange; arbitration convention
(l. 99/1993) refunds and secrecy.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 219 — Obblighi di comunicazione -/

/-- Situation of a reporting operator (art. 211 d) 1) or 2)). -/
inductive SituazioneGestore
  | ue (piuStatiMembri : Bool) (sceltaItalia : Bool)  -- d) 1)
  | extraUE (registratoInItalia : Bool)               -- d) 2)
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 219 1
@fonte tu_adempimenti 219 2
@fonte tu_adempimenti 219 3
@fonte tu_adempimenti 219 6
Report to the Agenzia «entro il 31 gennaio dell'anno civile successivo»:
by d) 1) operators (if qualified in several Member States, when they chose
Italy under art. 222), and by d) 2) operators registered in Italy under art.
223; the first report by 31 Jan 2024. Returns the deadline when the duty to
report to the Agenzia arises. -/
def termineComunicazioneDAC7 (s : SituazioneGestore) (periodo : Int) : Option Data :=
  let dovuta := match s with
    | .ue false _ => true
    | .ue true scelta => scelta
    | .extraUE reg => reg
  if dovuta && periodo ≥ 2023 then some ⟨periodo + 1, 1, 31⟩ else none

theorem prima_comunicazione : termineComunicazioneDAC7 (.ue false false) 2023 = some ⟨2024, 1, 31⟩ := by decide

/-- @fonte tu_adempimenti 219 1
@fonte tu_adempimenti 219 2
With several reporting operators for the same seller, each is exempt if it
proves the same information was reported by another operator (to the
Agenzia under c. 1; in another Member State under c. 2). -/
def esoneroAltroGestore (s : SituazioneGestore) (provaAgenzia provaAltroStato : Bool) : Bool :=
  match s with
  | .ue false _ => provaAgenzia
  | .ue true _ => provaAltroStato
  | .extraUE _ => false

/-- @fonte tu_adempimenti 219 4
A d) 2) operator need not report qualified relevant activities covered by
an effective qualifying agreement already providing equivalent exchange
with Italy on reportable sellers resident there. -/
def daComunicareExtraUE (attivitaQualificataCopertaDaAccordo : Bool) : Bool :=
  !attivitaQualificataCopertaDaAccordo

/-- @fonte tu_adempimenti 219 5
The operator provides the information of art. 220 c. 1 b) and c) to the
seller concerned by 31 January of the following year. -/
def termineInformativaVenditore (periodo : Int) : Data := ⟨periodo + 1, 1, 31⟩

/-- Currency of a payment. -/
inductive Valuta | corsoLegale (codice : String) | altra
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 219 7
Consideration in legal tender is reported in the currency used; otherwise
in a local legal tender currency, converted consistently by the operator. -/
def valutaComunicazione (v : Valuta) (valutaLocaleScelta : String) : String :=
  match v with
  | .corsoLegale c => c
  | .altra => valutaLocaleScelta

/-- @fonte tu_adempimenti 219 8
Amounts are reported by the quarter of the period in which consideration
was paid or credited. -/
def trimestre (d : Data) : Nat := (d.mese - 1) / 3 + 1

/-- @fonte tu_adempimenti 219 9
The Agenzia informs the other States that an operator proved it is
excluded, and sends a new communication on later changes; the information
goes to the central register of art. 8-bis-quater(6).
@parziale the content is fixed by the Director's measure -/
def nuovaComunicazioneEsclusione (modificaSuccessiva : Bool) : Bool := modificaSuccessiva

/-! ## Art. 220 — Informazioni da comunicare -/

/-- Items of the report for one seller. -/
inductive VoceDAC7
  | datiGestore                    -- a)
  | datiVenditore                  -- b) 1) / c) 1)
  | contoFinanziario               -- b) 2) / c) 2)
  | titolareConto                  -- b) 3) / c) 3)
  | statiResidenza                 -- b) 4) / c) 4)
  | corrispettivoTrimestrale       -- b) 5) / c) 6)
  | commissioniTrimestrali         -- b) 6) / c) 7)
  | indirizzoCatastoProprieta      -- c) 5)
  | giorniETipoLocazione           -- c) 8)
  | servizioIdentificazione        -- d)
  deriving DecidableEq, Repr

/-- Facts for the report of one seller. -/
structure FattiReportVenditore where
  locazioneImmobili : Bool
  contoConosciuto : Bool
  statoResidenzaRinunciaConto : Bool
  titolareDiverso : Bool
  giorniDisponibili : Bool
  usaServizioIdentificazione : Bool

/-- @fonte tu_adempimenti 220 1 a
@fonte tu_adempimenti 220 1 b
@fonte tu_adempimenti 220 1 c
@fonte tu_adempimenti 220 1 d
Items to report: a) operator data; b) for non-rental sellers: seller data,
account identifier if known (unless the residence State waived its use),
account holder if different, States of residence, quarterly consideration
and number of activities, fees; c) for rentals: the same plus address and
cadastral number of each listed property, and days and type of rental if
available; d) identifier of the identification service, if used (then the
seller data of art. 213 beyond name are not sent to the issuing State). -/
def vociDaComunicare (f : FattiReportVenditore) : List VoceDAC7 :=
  [.datiGestore, .datiVenditore] ++
  (if f.contoConosciuto && !f.statoResidenzaRinunciaConto then [.contoFinanziario] else []) ++
  (if f.contoConosciuto && f.titolareDiverso then [.titolareConto] else []) ++
  [.statiResidenza, .corrispettivoTrimestrale, .commissioniTrimestrali] ++
  (if f.locazioneImmobili then [.indirizzoCatastoProprieta] else []) ++
  (if f.locazioneImmobili && f.giorniDisponibili then [.giorniETipoLocazione] else []) ++
  (if f.usaServizioIdentificazione then [.servizioIdentificazione] else [])

/-- Quarterly totals of consideration: input (payment date, amount). -/
def corrispettivoPerTrimestre (pagamenti : List (Data × Euro)) (q : Nat) : Euro :=
  (pagamenti.filter (fun p => trimestre p.1 == q)).foldl (fun s p => s + p.2) 0

/-! ## Art. 221 — Garanzie -/

/-- Contract clause outcome. -/
inductive MisuraVenditore | nessuna | chiusuraProfilo | trattenutaCorrispettivo
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 221 1
The contract contains a clause: if after two reminders following the initial
request, and at least 60 days from it, the seller has not given the
information, the profile is closed and re-registration prevented, or
alternatively consideration is withheld until the information is given. -/
def misuraVenditore (richiesta oggi : Data) (solleciti : Nat) (fornite : Bool)
    (sceltaTrattenuta : Bool) : MisuraVenditore :=
  if !fornite && solleciti ≥ 2 && Data.le (richiesta.addGiorni 60) oggi then
    if sceltaTrattenuta then .trattenutaCorrispettivo else .chiusuraProfilo
  else .nessuna

/-- @fonte tu_adempimenti 221 2
Records kept until 31 December of the fifth year after the calendar year
in which the information was or should have been reported. -/
def conservazioneDAC7 (annoComunicazione : Int) : Data := Data.fineAnno (annoComunicazione + 5)

/-! ## Art. 223 — Registrazione unica -/

/-- Registration data (c. 1 a)–f)). -/
structure DatiRegistrazione where
  ragioneSociale : Bool
  indirizzoPostale : Bool
  indirizziElettronici : Bool
  nif : Option String
  dichiarazioneIva : Bool
  statiVenditori : List String

/-- @fonte tu_adempimenti 223 1 a
@fonte tu_adempimenti 223 1 b
@fonte tu_adempimenti 223 1 c
@fonte tu_adempimenti 223 1 d
@fonte tu_adempimenti 223 1 e
@fonte tu_adempimenti 223 1 f
A d) 2) operator registers with the Agenzia when it starts operating,
unless already registered in another Member State, giving a)–f) (NIF only
if issued). -/
def obbligoRegistrazione (s : SituazioneGestore) (registratoAltroStato : Bool) : Bool :=
  match s with
  | .extraUE _ => !registratoAltroStato
  | .ue _ _ => false

def registrazioneCompleta (d : DatiRegistrazione) : Bool :=
  d.ragioneSociale && d.indirizzoPostale && d.indirizziElettronici && d.dichiarazioneIva

/-- @fonte tu_adempimenti 223 2
Changes are notified within thirty days. -/
def termineModifiche (modifica : Data) : Data := modifica.addGiorni 30

/-- @fonte tu_adempimenti 223 3
The Agenzia assigns an individual identification number and sends it
electronically to the other States.
@fonte tu_adempimenti 223 8
Before assigning it, the Agenzia obtains a self-declaration (art. 47 DPR
445/2000) that no Member State revoked the operator's registration. -/
def assegnaNumero (dichiarazioneNessunaRevoca : Bool) : Bool := dichiarazioneNessunaRevoca

/-- Grounds for deletion from the register (c. 4). -/
structure FattiCancellazione where
  comunicaCessazione : Bool              -- a)
  elementiCessazione : Bool              -- b)
  nonPiuCondizioniD2 : Bool              -- c)
  revocata : Bool                        -- d)

/-- @fonte tu_adempimenti 223 4 a
@fonte tu_adempimenti 223 4 b
@fonte tu_adempimenti 223 4 c
@fonte tu_adempimenti 223 4 d
Deletion from the central register in cases a)–d). -/
def cancellazione (f : FattiCancellazione) : Bool :=
  f.comunicaCessazione || f.elementiCessazione || f.nonPiuCondizioniD2 || f.revocata

/-- @fonte tu_adempimenti 223 5
The Agenzia promptly notifies the Commission of the start of activity by
operators that fail to register. -/
def notificaCommissione (avviata registrato : Bool) : Bool := avviata && !registrato

/-- @fonte tu_adempimenti 223 6
On breach of art. 219 c. 3: first reminder within 30 days of the deadline,
second within 30 days of the first; registration revoked once 30 days from
the second have passed without compliance. Returns the earliest revocation
date given the reminder dates. -/
def dataRevoca (scadenza primo secondo : Data) (adempiuto : Bool) : Option Data :=
  if adempiuto then none
  else if Data.le primo (scadenza.addGiorni 30) && Data.le secondo (primo.addGiorni 30) then
    some (secondo.addGiorni 30)
  else none

/-- @fonte tu_adempimenti 223 7
After revocation, re-registration «puo' essere autorizzat[a]» if the
operator gives adequate guarantees of compliance, including outstanding
reports. -/
def nuovaRegistrazioneAutorizzabile (garanzieAdeguate : Bool) : Bool := garanzieAdeguate

/-! ## Art. 224 — Scambio -/

/-- @fonte tu_adempimenti 224 1
@fonte tu_adempimenti 224 3
Information goes to the States (and qualifying-agreement jurisdictions)
where the seller is resident and, for rentals, where the property is. -/
def destinatariScambio (residenze : List String) (statoImmobile : Option String) : List String :=
  residenze ++ (statoImmobile.toList.filter (fun s => !residenze.contains s))

/-- @fonte tu_adempimenti 224 2
Within two months of the end of the reporting period; the first exchange by
29 February 2024. -/
def termineScambioDAC7 (periodo : Int) : Data := (Data.fineAnno periodo).addMesi 2

theorem scambio_2023 : termineScambioDAC7 2023 = ⟨2024, 2, 29⟩ := by decide

/-! ## Art. 225 -/

/-- @fonte tu_adempimenti 225 1
Art. 208 c. 1 TU redditi (short-term rental duties) does not apply to
reporting platform operators. -/
def applicaArt208c1TUIR (gestoreObbligato : Bool) : Bool := !gestoreObbligato

/-! ## Art. 226 — Dati personali -/

/-- @fonte tu_adempimenti 226 1
The Agenzia and operators are controllers when, alone or jointly, they
determine the purposes and means of processing (GDPR). -/
def titolareTrattamento (determinaFinalitaEMezzi : Bool) : Bool := determinaFinalitaEMezzi

/-- What an operator did towards one data subject (art. 226 cc. 2–3). -/
structure InformativaDAC7 where
  /-- a) told that the data will be collected and transferred under dir. 2011/16 -/
  avvisoRaccoltaTrasferimento : Bool
  /-- b) date the GDPR / D.Lgs. 196/2003 information was given, if at all -/
  dataInformativaGDPR : Option Data
  /-- the subject is a reportable seller (c. 3) -/
  venditoreOggettoComunicazione : Bool
  /-- c. 3: the seller was told the consideration reported under art. 220 -/
  informatoCorrispettivi : Bool

/-- @fonte tu_adempimenti 226 2 a
@fonte tu_adempimenti 226 2 b
@fonte tu_adempimenti 226 3
Operators a) inform each person that the data will be collected and
transferred under dir. 2011/16, and b) give the GDPR information «in tempo
utile per poter esercitare i propri diritti … e, in ogni caso, prima che le
informazioni siano comunicate» (the «tempo utile» test is kept as the
strict-before bound); c. 3: reportable sellers are also told the
consideration reported. Returns whether the operator complied, given the
date of the report to the Agenzia. -/
def informativaTempestiva (informativa comunicazione : Data) : Bool := Data.lt informativa comunicazione

def informativaDAC7Adempiuta (i : InformativaDAC7) (comunicazione : Data) : Bool :=
  i.avvisoRaccoltaTrasferimento &&
  (match i.dataInformativaGDPR with
   | some d => informativaTempestiva d comunicazione
   | none => false) &&
  (!i.venditoreOggettoComunicazione || i.informatoCorrispettivi)

/-! ## Art. 227 — Procedura amichevole/arbitrale -/

/-- @fonte tu_adempimenti 227 1
On the taxpayer's request, the Director orders refund or discharge of tax
not due following the mutual agreement or arbitration under the
convention (l. 99/1993). Returns the amount refunded or discharged. -/
def rimborsoDaProcedura (richiesta : Bool) (impostaPagata impostaDovutaEsito : Euro) : Euro :=
  if richiesta then max 0 (impostaPagata - impostaDovutaEsito) else 0

/-- Kinds of guarantee accepted (c. 2). -/
inductive Garanzia | titoliStato | fideiussioneBancaria | polizzaAssicurativa
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 227 2
Pending the procedure, the Director «puo' autorizzare» suspension of
collection on the taxpayer's application through the office of the fiscal
domicile, which may require a guarantee (government securities at market
value, bank surety or insurance policy). -/
def sospensioneAmmessa (istanza autorizzazione : Bool) (garanziaRichiesta : Bool)
    (garanzia : Option Garanzia) : Bool :=
  istanza && autorizzazione && (!garanziaRichiesta || garanzia.isSome)

/-! ## Art. 228 -/

/-- @fonte tu_adempimenti 228 1
A member of the advisory commission who breaches secrecy «e' punito con la
reclusione da sei mesi a tre anni». Range in months. -/
def penaSegretoCommissione : Nat × Nat := (6, 36)

/-!
@nonnormativo tu_adempimenti 220 2 delegation to the Agenzia director's measure of reporting modalities
@nonnormativo tu_adempimenti 221 3 delegation to the Agenzia director's measure of operational measures
@nonnormativo tu_adempimenti 222 1 delegation to the Agenzia director's measure of the procedure to choose Italy
@nonnormativo tu_adempimenti 224 4 renvoi to the terms of art. 210 c. 2 (itself delegated to a decree)
-/

end LeanLeggi.Codice.Adempimenti.ParteB
