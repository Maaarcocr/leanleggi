import LeanLeggi.Codice.Iva.Art072_075
/-!
# TU IVA (D.Lgs. 10/2026), artt. 76–77: fatturazione elettronica negli appalti
pubblici; fatturazione elettronica tra privati e trasmissione dei dati
-/
namespace LeanLeggi.Codice.Iva
open LeanLeggi.Codice

/-! ## Art. 76 — Fatturazione elettronica negli appalti pubblici -/

/-- Kinds of contracting body (art. 76 cc. 1, 3, 8). -/
inductive Aggiudicatore
  /-- central administrations (all. I.1 art. 1 c. 1 c) d.lgs. 36/2023) -/
  | centrale
  /-- sub-central administrations (d)) -/
  | subCentrale
  /-- bodies governed by public law, other contracting authorities and entities (e), q), r)) -/
  | altroAggiudicatore
  /-- administrations of art. 1 c. 2 l. 196/2009 -/
  | pa196
  | nessuno
  deriving DecidableEq, Repr

/-- @fonte tu_iva 76 1
The article applies to contracting authorities and entities (all. I.1 d.lgs.
36/2023) and to the administrations of l. 196/2009. -/
def ambitoArt76 (a : Aggiudicatore) : Bool := a != .nessuno

/-- @fonte tu_iva 76 2
It does not apply to e-invoices for contracts under d.lgs. 208/2011 (defence
and security) declared secret or requiring special security measures. -/
def esclusoSegreto (contrattoDifesa208 segretoOSicurezza : Bool) : Bool :=
  contrattoDifesa208 && segretoOSicurezza

/-- @fonte tu_iva 76 3
Definitions are those of all. I.1 art. 1 c. 1 c), d), e), q), r) d.lgs. 36/2023
(central, sub-central, bodies governed by public law, contracting authorities,
contracting entities): the classification is an input, see `Aggiudicatore`. -/
def definizioniCodiceContratti : List String :=
  ["amministrazioni centrali", "amministrazioni sub-centrali", "organismi di diritto pubblico",
   "amministrazioni aggiudicatrici", "enti aggiudicatori"]

/-- @fonte tu_iva 76 4
From 18 April 2019 (yyyymmdd) the bodies must receive and process e-invoices
conforming to the European standard (dec. 2017/1870) and the c. 6 technical
rules, for contracts under d.lgs. 36/2023 or 208/2011; save c. 8. -/
def obbligoRicezioneStandardUE (a : Aggiudicatore) (data : Nat) (esclusoC2 : Bool) : Bool :=
  ambitoArt76 a && !esclusoC2 &&
    data ≥ (if a == .subCentrale then 20200418 else 20190418)

/-- @fonte tu_iva 76 8
For sub-central contracting authorities the c. 4 obligation runs from 18 April
2020. -/
theorem subCentrale_2020 : obbligoRicezioneStandardUE .subCentrale 20190601 false = false ∧
    obbligoRicezioneStandardUE .subCentrale 20200418 false = true := by decide

/-- @fonte tu_iva 76 5
The c. 4 e-invoices must also follow the Italian CIUS of EN 16931-1:2017,
defined by the c. 6 provvedimento. -/
def fatturaConforme (standardEuropeo cius : Bool) : Bool := standardEuropeo && cius

/-- @fonte tu_iva 76 6
The technical rules for c. 4 invoices supplement the art. 74 c. 5 decree, with
modalities set by the Agenzia within that decree.
@parziale the technical content is in the decree and provvedimento -/
def regoleTecnicheArt76 : String := "decreto art. 74, comma 5 + provvedimento Agenzia delle entrate"

/-- @fonte tu_iva 76 7
For receiving c. 4 invoices the art. 74 c. 5 decree applies to the c. 1 bodies.
@parziale the reception rules are in the decree -/
def regoleRicezione : String := "decreto art. 74, comma 5"

/-- @fonte tu_iva 76 9
A permanent technical table at AgID: a) updating the c. 6 rules; b) monitoring;
c) impact assessment; d) coordination of initiatives. -/
inductive FinalitaTavolo | a_aggiornamento | b_monitoraggio | c_impatti | d_raccordo
  deriving DecidableEq, Repr

/-- @fonte tu_iva 76 10
Members: AgID 1, Presidency (digital transition) 2, MEF 2, Agenzia delle entrate
2, Conference of Regions 3, UPI 1, ANCI 2. -/
def componentiTavolo : List (String × Nat) :=
  [("AgID", 1), ("Presidenza del Consiglio", 2), ("MEF", 2), ("Agenzia delle entrate", 2),
   ("Conferenza delle regioni", 3), ("UPI", 1), ("ANCI", 2)]

theorem tavolo13 : (componentiTavolo.map (·.2)).foldl (· + ·) 0 = 13 := by decide

/-- @fonte tu_iva 76 11
No fees, emoluments or attendance allowances for the table. -/
def compensoTavolo : Euro := 0

/-- @fonte tu_iva 76 12
The article does not prejudice IVA rules adopted under art. 113 TFEU
harmonisation: those prevail. -/
def prevalenzaDisciplinaArmonizzata : Bool := true

/-!
@nonnormativo tu_iva 76 13 financial-neutrality clause (no new charges on public finance)
-/

/-! ## Art. 77 — Fatturazione elettronica tra privati -/

/-- @fonte tu_iva 77 1
From 1 July 2016 the Agenzia offers taxpayers a free service to generate,
transmit and keep e-invoices (dates yyyymmdd). -/
def servizioGratuitoAgenzia (data : Nat) : Bool := data ≥ 20160701

/-- @fonte tu_iva 77 2
From 1 January 2017 the SdI (art. 74 cc. 3–4), run by the Agenzia, is available
for e-invoices and variations between persons resident or established in Italy,
in the d.m. 55/2013 annex A format; the Agenzia makes the data available to the
taxpayer. -/
def sdiDisponibile (data : Nat) : Bool := data ≥ 20170101

/-- Parties to an operation, for art. 77. -/
structure PartiOperazione where
  cedenteResidenteOStabilito : Bool
  cessionarioResidenteOStabilito : Bool
  /-- the customer is a final consumer -/
  consumatoreFinale : Bool := false

/-- @fonte tu_iva 77 3
Supplies between persons resident or established in Italy (and their
variations) are invoiced only electronically via SdI in the c. 2 format;
intermediaries allowed (the supplier stays liable); consumers find the invoice
in the Agenzia's services and the issuer gives a copy, which they may decline. -/
def obbligoFatturaElettronica (p : PartiOperazione) : Bool :=
  p.cedenteResidenteOStabilito && p.cessionarioResidenteOStabilito

/-- A cross-border operation for the «esterometro». -/
structure OperazioneEstera where
  /-- made (true) or received (false) -/
  effettuata : Bool
  controparteNonStabilita : Bool
  dichiarazioneDoganale : Bool
  fatturaElettronicaSdi : Bool
  /-- purchase not territorially relevant in Italy (artt. 2, 15, 17–20, 22, 23) -/
  acquistoNonRilevante : Bool
  importo : Euro

/-- @fonte tu_iva 77 4
c. 3 taxpayers transmit data on operations with non-established parties, except
those with a customs declaration, those already e-invoiced via SdI, and
non-relevant purchases «di importo non superiore a euro 5.000» each. From 1 July
2022 via SdI: a) operations made, within the invoice deadlines; b) operations
received, by the fifteenth of the month after receipt of the document or the
operation. -/
def esterometroDovuto (o : OperazioneEstera) : Bool :=
  o.controparteNonStabilita && !o.dichiarazioneDoganale && !o.fatturaElettronicaSdi &&
    !(o.acquistoNonRilevante && !o.effettuata && o.importo ≤ 500000)

def termineEsterometro (o : OperazioneEstera) (termineFattura inizioMeseSuccessivoRicezione : Giorno) : Giorno :=
  if o.effettuata then termineFattura else inizioMeseSuccessivoRicezione + 14

/-- @fonte tu_iva 77 5
Those transmitting invoice data under c. 3 are exempt from recording in the
art. 86 and 88 registers. -/
def esoneroRegistri (trasmissioneC3 : Bool) : Bool := trasmissioneC3

/-!
@nonnormativo tu_iva 77 6 pure delegation to a ministerial decree of simplified remote controls
-/

/-- Uses of stored e-invoice files (art. 77 c. 7). -/
inductive UsoFile
  | a_gdfPoliziaEconomica | b_analisiRischioControllo | c_dogane
  /-- d) data for the collection agent: invoices by enrolled debtors to the same
  customer in the previous six months, for third-party enforcement -/
  | d_agenteRiscossione
  deriving DecidableEq, Repr

/-- @fonte tu_iva 77 7
E-invoice files are kept until 31 December of the eighth year after the return
concerned, or until any litigation ends, for uses a)–d). Returns the last year
of storage. -/
def ultimoAnnoMemorizzazione (annoPresentazioneDichiarazione : Nat) (giudizioPendenteFino : Option Nat) : Nat :=
  let base := annoPresentazioneDichiarazione + 8
  match giudizioPendenteFino with
  | some g => max base g
  | none => base

/-- @fonte tu_iva 77 8
For c. 7 uses, the Guardia di finanza and the agencies, after hearing the
Garante, adopt data-protection safeguards under reg. 2016/679 and d.lgs. 196/2003.
@parziale the measures are left to the bodies -/
def misureGaranziaRichieste (garanteSentito misureAdottate : Bool) : Bool := garanteSentito && misureAdottate

/-- @fonte tu_iva 77 9
For supplies to intelligence bodies (artt. 4, 6, 7 l. 124/2007) art. 29 of that
law prevails for e-invoicing and storage. -/
def regimeIntelligence (destinatarioL124 : Bool) : String :=
  if destinatarioL124 then "art. 29 l. 124/2007" else "art. 77"

/-- @fonte tu_iva 77 10
An invoice between Italian residents/established persons issued otherwise than
under c. 3 is deemed not issued; to avoid the art. 31 c. 10 TU sanzioni penalty,
the customer must regularise via SdI. Returns (invoice valid, customer must
regularise). -/
def fatturaNonElettronica (p : PartiOperazione) (viaSdi : Bool) : Bool × Bool :=
  let obbligo := obbligoFatturaElettronica p
  (!obbligo || viaSdi, obbligo && !viaSdi)

/-- @fonte tu_iva 77 11
Storage obligations (art. 3 d.m. 17 June 2014) are met for all e-invoices and
SdI documents stored by the Agenzia; Sogei may not use third parties for the
free storage service; details by provvedimento (also for gaming tickets, by
ADM). -/
def conservazioneAssolta (trasmessoViaSdi memorizzatoAgenzia : Bool) : Bool :=
  trasmessoViaSdi && memorizzatoAgenzia

/-!
@nonnormativo tu_iva 77 12 pure delegation to an Agenzia provvedimento of further implementing rules
-/

/-- @fonte tu_iva 77 13
Technical rules (by provvedimento) for SdI invoices by d.m. 366/2000 and
370/2000 service providers to private persons, only for contracts before 1
January 2005 with consumers whose tax code could not be found. -/
def regoleSpecialiServiziPubblici (fornitore366o370 versoPrivato contrattoAnte2005
    codiceFiscaleNonIdentificabile : Bool) : Bool :=
  fornitore366o370 && versoPrivato && contrattoAnte2005 && codiceFiscaleNonIdentificabile

/-- Kinds of invoice for the start dates of art. 77 cc. 14–15. -/
inductive TipoFatturaDecorrenza
  /-- c. 15 a): petrol or diesel as motor fuel, other than at road filling stations -/
  | carburantiNonStradali
  /-- c. 15 a): motor fuel at road filling stations (art. 81 c. 3 last period) -/
  | carburantiStradali
  /-- c. 15 b): subcontractors in a public contract supply chain -/
  | filieraAppaltoPubblico
  | altra
  deriving DecidableEq, Repr

/-- @fonte tu_iva 77 14
Unless otherwise provided, the article applies to invoices issued from 1 January
2019. -/
def decorrenzaArt77 : TipoFatturaDecorrenza → Nat
  | .carburantiNonStradali | .filieraAppaltoPubblico => 20180701
  | _ => 20190101

/-- @fonte tu_iva 77 15
From 1 July 2018 for a) motor-fuel supplies (filling stations from 1 January
2019) and b) subcontractors in a public contract chain (l. 136/2010 recipients),
whose invoices carry the lead firm's CUP and CIG. -/
def obbligoDaData (t : TipoFatturaDecorrenza) (dataFattura : Nat) : Bool :=
  dataFattura ≥ decorrenzaArt77 t

theorem decorrenze : obbligoDaData .carburantiNonStradali 20180701 = true ∧
    obbligoDaData .carburantiStradali 20180701 = false := by decide

/-- @fonte tu_iva 77 16
c. 15 information is used by the Agenzia delle entrate, ADM, Guardia di finanza
and the national anti-mafia directorate for their tasks. -/
def destinatariInformazioniC15 : List String :=
  ["Agenzia delle entrate", "Agenzia delle dogane e dei monopoli", "Guardia di finanza",
   "Direzione nazionale antimafia e antiterrorismo"]

/-!
@nonnormativo tu_iva 77 17 extraordinary control plan for fuel distribution in 2018–2020: an administrative programming directive whose period has lapsed
-/

end LeanLeggi.Codice.Iva
