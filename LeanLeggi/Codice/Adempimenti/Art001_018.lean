import LeanLeggi.Codice.Adempimenti.VocabolarioA
/-!
# TU adempimenti e accertamento, artt. 1–18: anagrafe tributaria, codice fiscale,
comunicazioni all'anagrafe, archivio dei rapporti finanziari

@nonnormativo tu_adempimenti 2 2 delegation: cancellation procedure for extinct subjects set by ministerial decree
@nonnormativo tu_adempimenti 3 4 delegation: competent offices and filing modalities set by ministerial decree
@nonnormativo tu_adempimenti 5 4 delegation: modalities of the communication and duplicates set by provvedimento
@nonnormativo tu_adempimenti 7 9 delegation: modalities and content of transmission (cc. 7–8) set by provvedimento
@nonnormativo tu_adempimenti 7 17 delegation: content, modalities, terms of transmission (c. 16) set by provvedimento
@nonnormativo tu_adempimenti 9 4 delegation: modalities and terms of municipal reports set by ministerial decree
@nonnormativo tu_adempimenti 10 1 delegation: data owed by dependent organs set by ministerial decree
@nonnormativo tu_adempimenti 11 3 delegation: modalities for cc. 1–2 set by the provvedimento approving the models
@nonnormativo tu_adempimenti 16 2 delegation: GDPR limitations a)-c) defined by ministerial decree
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-! ## Art. 1 — Compiti dell'anagrafe tributaria -/

/-- Sources of the data gathered by the anagrafe tributaria. -/
inductive FonteDato
  | dichiarazione | denuncia | accertamento | altroRilevanteFiscalmente
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 1 1
«L'anagrafe tributaria raccoglie e ordina su scala nazionale i dati e le
notizie risultanti dalle dichiarazioni e dalle denunce … e dai relativi
accertamenti, nonche' i dati … che possono comunque assumere rilevanza ai fini
tributari.» A datum is collected iff it comes from one of these sources and,
for the residual class, is fiscally relevant. -/
def raccoltoInAnagrafe (fonte : FonteDato) (rilevanzaTributaria : Bool) : Bool :=
  match fonte with
  | .altroRilevanteFiscalmente => rilevanzaTributaria
  | _ => true

/-- Recipients of anagrafe data under art. 1 c. 2. -/
inductive OrganoRicevente
  | organoControlloTributi
  | ufficioDomicilioFiscale (circoscrizione : String)
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 1 2
Data «sono comunicati agli organi preposti agli accertamenti ed ai controlli …
e, in particolare … all'ufficio dell'Agenzia delle entrate nella cui
circoscrizione il soggetto ha il domicilio fiscale.» Returns the office that
must in particular receive them for the global assessment of the subject. -/
def ufficioCompetenteValutazione (domicilioFiscale : String) : OrganoRicevente :=
  .ufficioDomicilioFiscale domicilioFiscale

/-- @fonte tu_adempimenti 1 3
«Sulla base dei dati in suo possesso l'anagrafe tributaria provvede alle
elaborazioni utili per lo studio dei fenomeni fiscali.» Processing is
restricted to data held by the anagrafe. -/
def elaborazioneAmmessa (datoInPossessoAnagrafe : Bool) : Bool := datoInPossessoAnagrafe

/-! ## Art. 2 — Iscrizione -/

/-- Kinds of subject that can be registered. -/
inductive SoggettoAnagrafe
  | personaFisica | personaGiuridica | enteSenzaPersonalita
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 2 1
Natural persons, legal persons and organizations without legal personality
are registered when data under art. 1 refer to them «o che abbiano richiesto
l'attribuzione del numero di codice fiscale a norma dell'articolo 3».
The coding system is set by ministerial decree (outside input). -/
def iscrittoAnagrafe (_tipo : SoggettoAnagrafe) (datiArt1Riferiti richiestaCodice : Bool) : Bool :=
  datiArt1Riferiti || richiestaCodice

/-! ## Art. 3 — Attribuzione del codice fiscale -/

/-- @fonte tu_adempimenti 3 1
Whoever must state their own codice fiscale in the acts of art. 6 must apply
for it under art. 4 (unless one is already held). -/
def obbligoRichiestaCodice (tenutoIndicazioneArt6 haGiaCodice : Bool) : Bool :=
  tenutoIndicazioneArt6 && !haGiaCodice

/-- @fonte tu_adempimenti 3 2
«Il numero di codice fiscale puo' essere attribuito d'ufficio ai soggetti per
i quali l'amministrazione finanziaria dispone dei necessari elementi di
identificazione.» (a power, conditioned on having the elements) -/
def attribuibileDUfficio (elementiIdentificazioneDisponibili : Bool) : Bool :=
  elementiIdentificazioneDisponibili

/-- @fonte tu_adempimenti 3 3
After an ex officio provisional code, the subject must apply for the definitive
one «entro sei mesi dalla data di emissione del numero di codice fiscale
provvisorio». Returns whether the application is timely; `none` = no duty
(code assigned on application). -/
def termineCodiceDefinitivo : Nat := 6

def domandaDefinitivoTempestiva (dUfficio : Bool) (emissioneProvvisorio : Data)
    (domanda : Option Data) : Option Bool :=
  if dUfficio then some (domanda.any fun d => entroMesi emissioneProvvisorio d termineCodiceDefinitivo)
  else none

/-! ## Art. 4 — Domanda di attribuzione -/

/-- Content of an application under art. 4. -/
structure DomandaCodice where
  sottoscrittaDaRichiedenteORappresentante : Bool
  personaFisica : Bool
  -- a) natural persons
  cognomeNome : Bool := false
  luogoDataNascita : Bool := false
  sesso : Bool := false
  -- a) and b)
  domicilioFiscale : Bool
  -- b) others
  denominazione : Bool := false
  /-- organization without legal personality -/
  senzaPersonalita : Bool := false
  /-- a)-data given for at least one legal representative -/
  datiRappresentante : Bool := false
  -- c. 2
  viaNumeroCAP : Bool

/-- @fonte tu_adempimenti 4 1 a
For natural persons: «il cognome e il nome, il luogo e la data di nascita, il
sesso e il domicilio fiscale». -/
def domandaCompletaPF (d : DomandaCodice) : Bool :=
  d.cognomeNome && d.luogoDataNascita && d.sesso && d.domicilioFiscale

/-- @fonte tu_adempimenti 4 1 b
For others: «la denominazione, la ragione sociale o la ditta, il domicilio
fiscale»; for organizations without legal personality also the a)-data of at
least one representative. -/
def domandaCompletaAltri (d : DomandaCodice) : Bool :=
  d.denominazione && d.domicilioFiscale && (!d.senzaPersonalita || d.datiRappresentante)

/-- @fonte tu_adempimenti 4 1
Signed by the applicant or representative and containing the a)/b) data. -/
def domandaRegolare (d : DomandaCodice) : Bool :=
  d.sottoscrittaDaRichiedenteORappresentante &&
    (if d.personaFisica then domandaCompletaPF d else domandaCompletaAltri d)

/-- @fonte tu_adempimenti 4 2
«Nell'indicazione della sede e del domicilio fiscale devono essere
specificati la via, il numero civico e il codice di avviamento postale.» -/
def indirizzoRegolare (d : DomandaCodice) : Bool := !d.domicilioFiscale || d.viaNumeroCAP

/-- @fonte tu_adempimenti 4 3
After a legal correction of name, surname, sex, place or date of birth, the
person must apply «entro sei mesi dalla data in cui le stesse hanno avuto
effetto»; the old code is provisional meanwhile and must be stated in the
application. Returns (timely?, application states old code?). -/
def termineRettificaAnagrafica : Nat := 6

def domandaRettifica (efficaciaRettifica dataDomanda : Data) (indicaVecchioCodice : Bool) : Bool × Bool :=
  (entroMesi efficaciaRettifica dataDomanda termineRettificaAnagrafica, indicaVecchioCodice)

/-! ## Art. 5 — Comunicazione del codice fiscale -/

/-- @fonte tu_adempimenti 5 1
The code, ex officio or on application, «e' portato a conoscenza del soggetto
mediante apposita comunicazione». The code is known to the subject only once
communicated. -/
def codiceNoto (comunicato : Bool) : Bool := comunicato

/-- @fonte tu_adempimenti 5 2
If an identification element in the communication is missing or wrong, the
subject must apply under art. 4 «entro sei mesi dalla data della
comunicazione»; until the definitive code is communicated, the previous one
is provisional. Returns `none` if no duty, else whether timely. -/
def domandaCorrezioneComunicazione (elementoMancanteOErrato : Bool) (comunicazione : Data)
    (domanda : Option Data) : Option Bool :=
  if elementoMancanteOErrato then some (domanda.any fun d => entroMesi comunicazione d 6) else none

/-- @fonte tu_adempimenti 5 3
With several communications, the subject must use the code «indicato nella
comunicazione emessa in data piu' recente». Communications as (date, code). -/
def codiceDaUsare (comunicazioni : List (Data × String)) : Option String :=
  (comunicazioni.foldl (fun acc c =>
    match acc with
    | none => some c
    | some a => if a.1.ltB c.1 then some c else some a) none).map (·.2)

theorem codiceDaUsare_esempio :
    codiceDaUsare [(⟨2020,1,1⟩, "A"), (⟨2022,5,1⟩, "B"), (⟨2021,1,1⟩, "C")] = some "B" := by decide

/-! ## Art. 6 — Atti nei quali va indicato il codice fiscale -/

/-- Persons named in a d)-document. -/
structure SoggettoInDichiarazione where
  /-- the document is a withholding agent's return or certificate -/
  inDichiarazioneSostituto : Bool := false
  ritenutaOperata : Bool := false
  /-- a dependent family member in an IRPEF return -/
  personaACarico : Bool := false
  haRedditiPropri : Bool := false
  /-- relationship with the declarant ended before 1 Jan 1978 -/
  rapportoCessatoAnte1978 : Bool := false
  /-- successions: decedent died before 1 Jan 1978 -/
  danteCausaDecedutoAnte1978 : Bool := false
  /-- volture: deed formed before 1 Jan 1978 -/
  volturaAttoAnte1978 : Bool := false
  deriving DecidableEq, Repr

/-- Acts listed in art. 6 c. 1 a)–n). Each constructor carries the facts that
trigger the exemptions written in the lettera. -/
inductive AttoArt6
  /-- a) invoices: the issuer's code -/
  | fattura
  /-- b) registration requests; `allegato1` = listed in Annex 1 (or added by
  decree); `anteriore1978` = public/authenticated deed formed, or private deed
  filed, before 1 Jan 1978, or PRA notes for deeds up to 28 Feb 1978 -/
  | richiestaRegistrazione (allegato1 anteriore1978 : Bool)
  /-- c) communications to the schedario titoli azionari; `anteriore1978` =
  dividends or operations before 1 Jan 1978 -/
  | schedarioTitoli (anteriore1978 : Bool)
  /-- d) tax returns, withholding certificates, payment slips, delegations,
  cadastral transfers, successions, conservatoria notes and the like; the
  person named, with the facts that trigger the d)-limitations -/
  | dichiarazioneOVersamento (s : SoggettoInDichiarazione)
  /-- e) applications for the listed authorizations/licences/concessions,
  vehicle registrations -/
  | domandaLicenza
  /-- f) building permits and similar municipal acts -/
  | attoEdilizio
  /-- g) registrations in business/professional registers, ship and aircraft registers -/
  | iscrizioneRegistro
  /-- h) acts issued on e)-applications; `anteriore1978` = applications before 1 Jan 1978 -/
  | provvedimentoLicenza (anteriore1978 : Bool)
  /-- i) payment orders of public bodies; `esclusa` = scholarships, employment
  income (also pensions), lotto/lottery/games prizes -/
  | titoloSpesa (esclusa : Bool)
  /-- l) contracts; `esclusa` = insurance for civil liability, assistance and
  accessory guarantees -/
  | contratto (esclusa : Bool)
  /-- m) appeals to the tax courts -/
  | ricorsoTributario
  /-- n) opening or closing of continuing relationships by financial operators -/
  | rapportoContinuativo
  deriving Repr

/-- @fonte tu_adempimenti 6 1 a
Invoices: code of the issuer. -/
def soggettiCodiceFattura : List String := ["emittente"]

/-- @fonte tu_adempimenti 6 1 b
Registration requests, except Annex 1 acts and pre-1978 deeds. -/
def obbligoCodiceRegistrazione (allegato1 anteriore1978 : Bool) : Bool :=
  !allegato1 && !anteriore1978

/-- @fonte tu_adempimenti 6 1 c
Schedario titoli azionari, except operations before 1 Jan 1978. -/
def obbligoCodiceSchedario (anteriore1978 : Bool) : Bool := !anteriore1978

/-- @fonte tu_adempimenti 6 1 d
Returns and related documents: code required, limited for withholding
returns to persons actually subject to withholding, for dependants to those
with own income, and not required for relationships ended, deaths, or deeds
before 1 Jan 1978. -/
def obbligoCodiceDichiarazione (s : SoggettoInDichiarazione) : Bool :=
  (!s.inDichiarazioneSostituto || s.ritenutaOperata) &&
  (!s.personaACarico || s.haRedditiPropri) &&
  !s.rapportoCessatoAnte1978 && !s.danteCausaDecedutoAnte1978 && !s.volturaAttoAnte1978

/-- @fonte tu_adempimenti 6 1 e
Applications for the listed authorizations; the Minister may add others by
decree «entro il 31 ottobre di ciascun anno con efficacia a decorrere dal 1°
gennaio dell'anno successivo». Returns the year from which a decree adopted
on date `d` applies, `none` if adopted too late for that cycle (i.e. after
31 October: then it can only bind from the year after next cycle, outside
the text). -/
def efficaciaDecretoNuoveLicenze (d : Data) : Option Nat :=
  if entro d ⟨d.anno, 10, 31⟩ then some (d.anno + 1) else none

/-- @fonte tu_adempimenti 6 1 f
Building acts: code of declarants, contractors and designers. -/
def soggettiCodiceEdilizia : List String := ["dichiaranti", "esecutori", "progettisti"]

/-- @fonte tu_adempimenti 6 1 g
Register applications: code of the persons carrying on the activity / owners. -/
def soggettiCodiceRegistri : List String :=
  ["soggetti che esercitano l'attivita'", "parti degli atti su navi e aeromobili", "armatori ed esercenti"]

/-- @fonte tu_adempimenti 6 1 h
Acts issued on e)-applications: code of beneficiaries, not required if the
application predates 1 Jan 1978. -/
def obbligoCodiceProvvedimento (anteriore1978 : Bool) : Bool := !anteriore1978

/-- @fonte tu_adempimenti 6 1 i
Public payment orders, except scholarships, employment income and prizes of
lotto, lotteries and games (TU versamenti art. 45 cc. 4–6). -/
def obbligoCodiceTitoloSpesa (borsaStudioOLavoroDipendenteOVincita : Bool) : Bool :=
  !borsaStudioOLavoroDipendenteOVincita

/-- @fonte tu_adempimenti 6 1 l
Insurance contracts except civil liability and assistance/accessory guarantees;
utility contracts (power, telephone, water, gas). -/
def obbligoCodiceContratto (rcOAssistenza : Bool) : Bool := !rcOAssistenza

/-- @fonte tu_adempimenti 6 1 m
Tax-court appeals: appellants and their representatives. -/
def soggettiCodiceRicorso : List String := ["ricorrenti", "rappresentanti in giudizio"]

/-- @fonte tu_adempimenti 6 1 n
Acts of the operators of art. 159 c. 2 l) opening or closing a continuing
relationship with clients. -/
def obbligoCodiceRapporto (aperturaOChiusura : Bool) : Bool := aperturaOChiusura

/-- @fonte tu_adempimenti 6 1
Whether the codice fiscale must be stated in an act (summary of a)–n)). -/
def obbligoCodice : AttoArt6 → Bool
  | .fattura => !soggettiCodiceFattura.isEmpty
  | .richiestaRegistrazione a b => obbligoCodiceRegistrazione a b
  | .schedarioTitoli a => obbligoCodiceSchedario a
  | .dichiarazioneOVersamento s => obbligoCodiceDichiarazione s
  | .domandaLicenza => true
  | .attoEdilizio => true
  | .iscrizioneRegistro => !soggettiCodiceRegistri.isEmpty
  | .provvedimentoLicenza a => obbligoCodiceProvvedimento a
  | .titoloSpesa e => obbligoCodiceTitoloSpesa e
  | .contratto e => obbligoCodiceContratto e
  | .ricorsoTributario => true
  | .rapportoContinuativo => true

/-- Outcome for a person bound to state someone else's code. -/
inductive EsitoCodiceTerzi
  | indicaCodice
  /-- non-resident without code: art. 4 data with foreign domicile/seat -/
  | indicaDatiArt4ConDomicilioEstero
  /-- art. 4 data incomplete: ask the administration for a numeric code -/
  | richiedeCodiceNumerico
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 6 2
Right to written communication of the third party's code; if it does not
arrive «almeno dieci giorni prima del termine» the obliged person may ask the
administration directly. Non-residents without a code: art. 4 data with
foreign domicile. Incomplete data: request a numeric code. For c)-communications
the obliged person may suspend performance until the code is received. -/
def puoRivolgersiAmministrazione (scadenzaIndicazione : Data) (ricevuta : Option Data) : Bool :=
  match ricevuta with
  | none => true
  | some r => !(entro r (scadenzaIndicazione.menoGiorni 10))

def esitoCodiceTerzi (codiceNoto nonResidente datiArt4Completi : Bool) : EsitoCodiceTerzi :=
  if codiceNoto then .indicaCodice
  else if nonResidente && datiArt4Completi then .indicaDatiArt4ConDomicilioEstero
  else if !datiArt4Completi then .richiedeCodiceNumerico
  else .indicaCodice

def puoSospenderePrestazione (comunicazioneSchedarioLetteraC codiceRicevuto : Bool) : Bool :=
  comunicazioneSchedarioLetteraC && !codiceRicevuto

/-- @fonte tu_adempimenti 6 3
Registration of acts other than court acts «deve essere richiesta
separatamente per ogni singolo atto», on the approved models («deve
contenere le indicazioni prescritte nei modelli stessi»). Number of requests
required for a batch of `n` acts; `none` for court acts, for which the comma
fixes no number. -/
def richiesteRegistrazioneNecessarie (n : Nat) (attiGiurisdizionali : Bool) : Option Nat :=
  if attiGiurisdizionali then none else some n

/-- A registration request (c. 3, second period) is regular when drawn on the
approved model with all the indications it prescribes. -/
def richiestaRegistrazioneConforme (modelloApprovato indicazioniModello : Bool) : Bool :=
  modelloApprovato && indicazioniModello

/-- @fonte tu_adempimenti 6 4
Further acts may be added by ministerial decree, published in the Gazzetta
Ufficiale «almeno novanta giorni prima della sua entrata in vigore». -/
def decretoNuoviAttiValido (pubblicazione entrataInVigore : Data) : Bool :=
  entro pubblicazione (entrataInVigore.menoGiorni 90)

/-! ## Art. 7 — Comunicazioni all'anagrafe tributaria -/

/-- @fonte tu_adempimenti 7 1
Public offices communicate data of the acts of art. 6 c. 1 f) and h). -/
def oggettoComunicazioneUffici (a : AttoArt6) : Bool :=
  match a with
  | .attoEdilizio | .provvedimentoLicenza _ => true
  | _ => false

/-- @fonte tu_adempimenti 7 2
From 1 July 1989 chambers of commerce communicate «mensilmente» the
g)-applications, also for single local units. Deadline: by the end of the
month following the reference month. @parziale the text says only
«mensilmente»; the monthly cadence is encoded as the reference month, the
precise day is not fixed by the text. -/
def comunicazioneCCIAADovuta (dataDomanda : Data) : Bool := Data.leB ⟨1989, 7, 1⟩ dataDomanda

/-- @fonte tu_adempimenti 7 3
Professional orders and other register keepers indicated by ministerial decree
communicate registrations, variations and cancellations. -/
def obbligoComunicazioneAlbi (indicatoDaDecreto : Bool) : Bool := indicatoDaDecreto

/-- @fonte tu_adempimenti 7 4
Communications under cc. 1–3, except those of chambers of commerce, by 30 June
of each year for acts of the previous year. -/
def scadenzaComunicazioniUffici (annoAtti : Nat) : Data := ⟨annoAtti + 1, 6, 30⟩

def comunicazioneUfficiTempestiva (camera : Bool) (annoAtti : Nat) (invio : Data) : Bool :=
  camera || entro invio (scadenzaComunicazioniUffici annoAtti)

/-- @fonte tu_adempimenti 7 5
Companies communicate data on the contracts of art. 6 c. 1 l), plus the
cadastral identification of the property served, «dichiarati dagli utenti».
Returns the items owed. -/
def datiComunicazioneUtenze (utenzaImmobile : Bool) : List String :=
  ["dati del contratto"] ++ (if utenzaImmobile then ["dati catastali dichiarati dall'utente"] else [])

/-- @fonte tu_adempimenti 7 6
Financial operators must record identification data (codice fiscale included)
of every client and every financial operation, except postal current account
slips «per un importo unitario inferiore a 1.500 euro»; relationships and
operations outside a continuing relationship are communicated to the
anagrafe. Non-residents: art. 6 c. 2. -/
def sogliaBollettinoPostale : Euro := 150000

def operazioneDaRilevare (bollettinoPostale : Bool) (importo : Euro) : Bool :=
  !(bollettinoPostale && importo < sogliaBollettinoPostale)

def operazioneDaComunicare (bollettinoPostale : Bool) (importo : Euro) (rapportoContinuativo : Bool) : Bool :=
  operazioneDaRilevare bollettinoPostale importo && !rapportoContinuativo

theorem bollettino_1499_escluso : operazioneDaRilevare true 149999 = false := by decide

/-- Deductible/deductible-credit charges of c. 7. -/
inductive OnereC7
  | interessiMutui | premiAssicurazione | contributiPrevidenziali | contributiArt10h
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 7 7
Mortgage lenders, insurers, social-security bodies, pension funds and PEPP
providers transmit «entro il 16 marzo di ciascun anno» the charges a)–d) paid
in the previous year, for all parties to the relationship. -/
def scadenzaOneriPrecompilata (annoOneri : Nat) : Data := ⟨annoOneri + 1, 3, 16⟩

/-- @fonte tu_adempimenti 7 7 a
Mortgage interest and accessory charges. -/
def onereA : OnereC7 := .interessiMutui
/-- @fonte tu_adempimenti 7 7 b
Life, death and accident insurance premiums. -/
def onereB : OnereC7 := .premiAssicurazione
/-- @fonte tu_adempimenti 7 7 c
Social-security contributions. -/
def onereC : OnereC7 := .contributiPrevidenziali
/-- @fonte tu_adempimenti 7 7 d
Contributions of TU redditi art. 10 c. 1 h). -/
def onereD : OnereC7 := .contributiArt10h

/-- Subjects bound by art. 7 c. 8. -/
inductive SoggettoC8
  /-- enti, casse e societa' di mutuo soccorso aventi esclusivamente fine assistenziale -/
  | enteCassaMutuoSoccorso (esclusivamenteAssistenziale : Bool)
  /-- fondi integrativi del SSN: bound if they obtained the registration
  certificate in the anagrafe dei fondi in the previous year -/
  | fondoIntegrativoSSN (iscrittoAnnoPrecedente : Bool)
  /-- «gli altri fondi comunque denominati» -/
  | altroFondo
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 7 8
Mutual bodies with an exclusively welfare purpose, SSN supplementary funds
registered in the anagrafe dei fondi in the previous year, and «gli altri fondi
comunque denominati» transmit by 16 March, from tax year 2015, the reimbursed
health expenses (TU redditi art. 56 c. 2 a), art. 10 c. 1 i), b) and
art. 14 c. 1 d)). The registration condition applies only to the SSN funds. -/
def obbligoFondiSanitari (annoImposta : Nat) (s : SoggettoC8) : Bool :=
  annoImposta ≥ 2015 &&
    match s with
    | .enteCassaMutuoSoccorso a => a
    | .fondoIntegrativoSSN i => i
    | .altroFondo => true

theorem fondo_non_iscritto_altro_obbligato :
    obbligoFondiSanitari 2026 .altroFondo = true ∧
    obbligoFondiSanitari 2026 (.fondoIntegrativoSSN false) = false := by decide

def scadenzaFondiSanitari (annoSpese : Nat) : Data := ⟨annoSpese + 1, 3, 16⟩

/-- @fonte tu_adempimenti 7 10
Register keepers that receive the list of professionals must complete or
update it «entro sei mesi dalla data di ricevimento della stessa». -/
def aggiornamentoListaTempestivo (ricevimento invio : Data) : Bool := entroMesi ricevimento invio 6

/-- @fonte tu_adempimenti 7 11
Legal representatives of non-natural persons not bound to file the return or
the information of TU IVA art. 68 or art. 178 must communicate extinction,
transformation, concentration or merger «entro trenta giorni». -/
def obbligoComunicazioneEstinzione (personaFisica tenutoDichiarazioneOArt68OArt178 : Bool) : Bool :=
  !personaFisica && !tenutoDichiarazioneOArt68OArt178

def comunicazioneEstinzioneTempestiva (evento invio : Data) : Bool := entroGiorni evento invio 30

/-- @fonte tu_adempimenti 7 12
Condominium administrators communicate annually the amount of goods and
services purchased and supplier identification data; data usable by courts
in insolvency, family and asset-management proceedings, via the bailiff.
@parziale content and terms are delegated to a ministerial decree. -/
structure ComunicazioneCondominio where
  ammontareAcquisti : Euro
  fornitori : List String

def usoGiudiziarioAmmesso (proceduraConcorsuale famiglia patrimoniAltrui : Bool) : Bool :=
  proceduraConcorsuale || famiglia || patrimoniAltrui

/-- @fonte tu_adempimenti 7 13
Communications under cc. 1–12 must state the codice fiscale of the persons
concerned and be signed by the legal representative (or authorized person);
for State administrations, by the head of the issuing office. -/
def comunicazioneRegolare (indicaCodici sottoscrittaDaLegittimato : Bool) : Bool :=
  indicaCodici && sottoscrittaDaLegittimato

/-- @fonte tu_adempimenti 7 14
Communications under cc. 1–5, 10 and 11 are «esclusivamente per via
telematica»; data usable for art. 159 c. 2 l) requests, collection by roll,
criminal investigations, prevention measures and the ARO office. -/
def soloTelematicaArt7 (comma : Nat) : Bool := comma ∈ [1, 2, 3, 4, 5, 10, 11]

/-- @fonte tu_adempimenti 7 15
The Director of the Agency may request public bodies and businesses to
communicate data they hold; «la richiesta deve stabilire anche il contenuto,
i termini e le modalita'». -/
def richiestaDirettoreValida (contenuto termini modalita : Bool) : Bool := contenuto && termini && modalita

/-- @fonte tu_adempimenti 7 16
Insurers paying sums to injured parties communicate telematically the amount,
the beneficiary's code and the codes of persons whose services were assessed
(e.g. experts, repairers); data used with priority in assessing the latter. -/
structure ComunicazioneSinistro where
  importoLiquidato : Euro
  codiceBeneficiario : String
  codiciPrestatoriValutati : List String
  deriving Repr

def destinatariPrioritariAccertamento (c : ComunicazioneSinistro) : List String := c.codiciPrestatoriValutati

/-! ## Art. 8 — Poteri dell'anagrafe tributaria -/

/-- @fonte tu_adempimenti 8 1
Questionnaires to any subject by registered mail with return receipt or under
art. 268, to acquire identification data or for the assessment of taxes. -/
def questionarioRitualmenteInviato (raccomandataAR modalitaArt268 : Bool) : Bool :=
  raccomandataAR || modalitaArt268

/-- @fonte tu_adempimenti 8 2
The questionnaire must be returned completed and signed «entro quindici
giorni dalla data di ricevimento». -/
def questionarioTempestivo (ricevimento restituzione : Data) (compilatoEFirmato : Bool) : Bool :=
  compilatoEFirmato && entroGiorni ricevimento restituzione 15

/-- @fonte tu_adempimenti 8 3
The anagrafe supervises compliance and «puo' richiedere integrazioni e
chiarimenti ai soggetti che hanno eseguito le comunicazioni». -/
def puoRichiedereIntegrazioni (haEseguitoComunicazione : Bool) : Bool := haEseguitoComunicazione

/-! ## Art. 9 — Segnalazioni dei comuni -/

/-- @fonte tu_adempimenti 9 1
Municipalities may report data «desunti da fatti certi» indicative of the
ability to pay of natural persons resident, owning property or active there. -/
def segnalazionePFAmmessa (fattiCerti residente possiedeBeni svolgeAttivita : Bool) : Bool :=
  fattiCerti && (residente || possiedeBeni || svolgeAttivita)

/-- @fonte tu_adempimenti 9 2
Also data on other subjects resident, operating or owning property there. -/
def segnalazioneAltriAmmessa (residente operante haBeni : Bool) : Bool := residente || operante || haBeni

/-- @fonte tu_adempimenti 9 3
Reports state the codice fiscale or, if unknown, the art. 4 c. 1 elements. -/
def segnalazioneRegolare (codiceNoto indicaCodice indicaDatiArt4 : Bool) : Bool :=
  if codiceNoto then indicaCodice else indicaDatiArt4

/-! ## Art. 11 — Intermediari -/

/-- @fonte tu_adempimenti 11 1
Notaries, professional intermediaries and issuers involved in disposals that
can generate income under TU redditi art. 76 c. 1 d)–i) issue a certificate to
the parties and report the operations of the previous year, unless the option
of TU redditi artt. 306/307 is exercised; not for operations generating
non-taxable gains for non-residents. -/
def obbligoCertificazioneIntermediario (opzione306o307 redditoArt76dI nonImponibileNonResidente : Bool) : Bool :=
  !opzione306o307 && redditoArt76dI && !nonImponibileNonResidente

/-- @fonte tu_adempimenti 11 1
Second period of c. 1: the same subjects communicate the data of each
operation «effettuate nell'anno precedente»; for issuers also on annotation of
the transfer of shares or quotas. Same exclusions as the certificate. -/
def obbligoComunicazioneOperazioniArt11 (opzione306o307 redditoArt76dI nonImponibileNonResidente
    emittente annotazioneTrasferimento : Bool) : Bool :=
  !opzione306o307 && !nonImponibileNonResidente &&
    (redditoArt76dI || (emittente && annotazioneTrasferimento))

/-- Year whose operations are communicated in year `anno`. -/
def annoOperazioniComunicate (anno : Nat) : Nat := anno - 1

/-- @fonte tu_adempimenti 11 2
They also report capital income not taxable or taxed at a reduced rate
attributable to non-residents. -/
def obbligoComunicazioneRedditiNonResidenti (redditoCapitale nonImponibileORidotto nonResidente : Bool) : Bool :=
  redditoCapitale && nonImponibileORidotto && nonResidente

/-- @fonte tu_adempimenti 11 4
The art. 18 recording duties do not apply to transfers within artt. 306/307
relationships with the option exercised, nor to inbound transfers producing
capital income subjected by the resident intermediary to withholding or
substitute tax. -/
def esoneroRilevazioneArt18 (opzione306o307 dallEstero redditoCapitale assoggettatoRitenuta : Bool) : Bool :=
  opzione306o307 || (dallEstero && redditoCapitale && assoggettatoRitenuta)

/-! ## Art. 12 — Pubblico ufficiale -/

/-- @fonte tu_adempimenti 12 1
The public official drafting or authenticating the act «e' tenuto a
richiederlo agli interessati». -/
def obbligoRichiestaPubblicoUfficiale (attoConCodiceInRegistrazione : Bool) : Bool := attoConCodiceInRegistrazione

/-- @fonte tu_adempimenti 12 2
If the parties declare they do not know their code, the official records it in
the request with the art. 4 c. 1 elements, sanctions of TU sanzioni art. 63
apart. Returns what the request must contain. -/
def contenutoRichiestaRegistrazione (codiceDichiaratoIgnoto : Bool) : List String :=
  if codiceDichiaratoIgnoto then ["menzione dell'ignoranza del codice", "elementi art. 4 c. 1"]
  else ["codice fiscale"]

/-- @fonte tu_adempimenti 12 3
For b)-acts, parties ignoring other addressees' codes must give the art. 4
c. 1 data of those persons. -/
def obbligoDatiAltriDestinatari (attoLetteraB codiceAltriIgnoto : Bool) : Bool :=
  attoLetteraB && codiceAltriIgnoto

/-! ## Art. 13 — Irricevibilita' e inefficacia -/

/-- @fonte tu_adempimenti 13 1
e) and g) applications «sono irricevibili» without the code and the art. 4
c. 1 elements of the persons concerned. -/
def domandaRicevibile (codice elementiArt4 : Bool) : Bool := codice && elementiArt4

/-- @fonte tu_adempimenti 13 2
h)-concessions, authorizations and licences «non producono effetti» without
the beneficiaries' code. -/
def provvedimentoEfficace (indicaCodiceBeneficiari : Bool) : Bool := indicaCodiceBeneficiari

/-! ## Art. 14 — Segreto d'ufficio -/

/-- @fonte tu_adempimenti 14 1
Anagrafe data are subject to official secrecy. -/
def soggettoASegreto (datoAnagrafe : Bool) : Bool := datoAnagrafe

/-- @fonte tu_adempimenti 14 2
The Ministry may publish statistics without names and, for research only,
sample collections without any link permitting identification. -/
def pubblicazioneAmmessa (statistica senzaRiferimentiNominativi campioneRicerca nonIdentificabile : Bool) : Bool :=
  (statistica && senzaRiferimentiNominativi) || (campioneRicerca && nonIdentificabile)

/-! ## Art. 15 — Comunicazioni degli operatori finanziari -/

/-- @fonte tu_adempimenti 15 1
From 1 Jan 2012 financial operators periodically communicate movements on the
art. 7 c. 6 relationships and the amounts of operations, archived in the
dedicated section. -/
def obbligoMovimentazioni (periodo : Data) : Bool := Data.leB ⟨2012, 1, 1⟩ periodo

/-- @fonte tu_adempimenti 15 2
Modalities by provvedimento; retention of data «non puo' superare i dieci
anni». -/
def conservazioneMaxAnni : Nat := 10

def conservazioneAmmessa (comunicazione oggi : Data) : Bool :=
  entro oggi { comunicazione with anno := comunicazione.anno + conservazioneMaxAnni }

/-- Uses of the data under art. 15 c. 3. -/
inductive UsoDatiFinanziari
  | finiArt7c14 | analisiRischio | iseeSemplificazioneEControllo
  | guardiaDiFinanza | dipartimentoFinanzeStimaEvasione | altro
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 15 3
Data used for risk analysis, for the ISEE return (also average annual
balances) and its checks, by the Guardia di finanza and by the Department of
Finance for evasion estimates. -/
def usoAmmesso : UsoDatiFinanziari → Bool
  | .altro => false
  | _ => true

/-- @fonte tu_adempimenti 15 4
The Agency sends «annualmente alle Camere una relazione» on the results,
including those of the Guardia di finanza. -/
def relazioniAnnualiRegolari (anniConRelazione : List Nat) (da a : Nat) : Bool :=
  (List.range (a + 1 - da)).all (fun i => anniConRelazione.contains (da + i))

/-! ## Art. 16 — Archivio dei rapporti finanziari -/

/-- @fonte tu_adempimenti 16 1
For risk analysis the Agency, «anche previa pseudonimizzazione», uses
technologies and interconnections to identify risk criteria. The use is
limited to the stated purposes. -/
def finalitaArt16 (u : UsoDatiFinanziari) : Bool := u == .analisiRischio

/-- @fonte tu_adempimenti 16 3
A unitary data-protection impact assessment is made by the Agency before
starting, after hearing the Garante. -/
def valutazioneImpattoRegolare (primaDelTrattamento sentitoGarante : Bool) : Bool :=
  primaDelTrattamento && sentitoGarante

/-- @fonte tu_adempimenti 16 4
No processing before the impact assessment «salvo che non sia stato
espressamente autorizzato prima del 1° gennaio 2020, dal Garante». -/
def trattamentoConsentito (valutazioneEffettuata : Bool) (autorizzazioneGarante : Option Data) : Bool :=
  valutazioneEffettuata || autorizzazioneGarante.any (fun d => d.ltB ⟨2020, 1, 1⟩)

/-- @fonte tu_adempimenti 16 5
The Guardia di finanza uses the archive for the same purposes (and for TU IVA
art. 77 c. 7) under the same rules of cc. 1–4. -/
def trattamentoGdFConsentito (valutazioneEffettuata : Bool) (autorizzazioneGarante : Option Data) : Bool :=
  trattamentoConsentito valutazioneEffettuata autorizzazioneGarante

/-! ## Art. 17 — Richieste telematiche agli intermediari -/

/-- @fonte tu_adempimenti 17 1
Requests, answers and notifications to banks, intermediaries and insurers
«sono effettuati esclusivamente in via telematica, previa consultazione
dell'archivio dei rapporti». -/
def richiestaIntermediarioRegolare (telematica archivioConsultato : Bool) : Bool :=
  telematica && archivioConsultato

/-! ## Art. 18 — Trasferimenti da o verso l'estero -/

/-- Beneficiaries relevant for art. 18. -/
inductive OrdinanteArt18
  | personaFisica | enteNonCommerciale | societaSempliceOEquiparata | altro
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 18 1
Banking and financial intermediaries transmit data on cross-border transfers
«effettuate in cripto-attivita'» «di importo pari o superiore a 5.000 euro»,
only for natural persons, non-commercial entities, società semplici and
assimilated associations. -/
def sogliaArt18 : Euro := 500000

def trasferimentoDaTrasmettere (versoODallEstero criptoAttivita : Bool) (importo : Euro)
    (o : OrdinanteArt18) (esoneroArt11c4 : Bool) : Bool :=
  versoODallEstero && criptoAttivita && importo ≥ sogliaArt18 && o != .altro && !esoneroArt11c4

theorem art18_soglia : trasferimentoDaTrasmettere true true 500000 .personaFisica false = true := by decide

/-- @fonte tu_adempimenti 18 2
Data are transmitted with terms set by provvedimento, also available to the
Guardia di finanza; the provvedimento may limit transmission to specific
categories of operations. -/
def trasmissioneLimitata (categoriaEsclusaDaProvvedimento : Bool) (dovuta : Bool) : Bool :=
  dovuta && !categoriaEsclusaDaProvvedimento

end LeanLeggi.Codice.Adempimenti
