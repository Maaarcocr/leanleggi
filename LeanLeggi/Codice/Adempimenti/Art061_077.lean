import LeanLeggi.Codice.Adempimenti.VocabolarioA
/-!
# TU adempimenti e accertamento, artt. 61–77: trattamento dati, crediti RU,
invio telematico, sostituti, precompilata, compensazione rimborsi

@nonnormativo tu_adempimenti 65 7 delegation: further data, modalities and terms set by provvedimento
@nonnormativo tu_adempimenti 66 3 organizational: monitoring unit within the Agency
@nonnormativo tu_adempimenti 67 6 delegation: technical modalities of data use set by provvedimento
@nonnormativo tu_adempimenti 68 6 delegation: alternative acceptance systems set by provvedimento
@nonnormativo tu_adempimenti 72 1 delegation: terms and modalities for artt. 66–71 set by provvedimento
@nonnormativo tu_adempimenti 75 1 renvoi: D.P.R. 322/1998 continues to apply
@nonnormativo tu_adempimenti 76 4 delegation: implementing provisions set by provvedimento
@nonnormativo tu_adempimenti 77 1 renvoi: D.P.R. 322/1998 continues to apply (VAT returns)
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-- @fonte tu_adempimenti 61 1
Withholding agents and filing intermediaries may process return data «per le
sole finalita' di prestazione del servizio e per il tempo a cio' necessario»,
with the security measures of the conventions. -/
def trattamentoDatiAmmesso (finalitaServizio entroTempoNecessario misureConvenzione : Bool) : Bool :=
  finalitaServizio && entroTempoNecessario && misureConvenzione

/-- @fonte tu_adempimenti 62 1
From the tax period in progress at 31 December 2023 the provvedimenti that
approve the return models «progressivamente» eliminate the information «che
non sono rilevanti ai fini della liquidazione dell'imposta o che l'Agenzia
delle entrate puo' acquisire tramite sistemi di interoperabilita'» of its own
or other administrations' databases, and reduce the information on tax
credits from incentives. Whether an item is one the models must drop.
@parziale «progressivamente»: the text sets the criterion, not the pace. -/
def informazioneDaEliminare (periodo : Nat) (rilevanteLiquidazione acquisibileInteroperabilita : Bool) : Bool :=
  periodo ≥ 2023 && (!rilevanteLiquidazione || acquisibileInteroperabilita)

/-! ## Art. 63 — Crediti d'imposta del quadro RU -/

/-- @fonte tu_adempimenti 63 1
RU credits may be used «nel limite annuale di 250.000 euro», even against the
instituting laws. -/
def limiteRU : Euro := 25000000

/-- @fonte tu_adempimenti 63 2
The excess is carried forward (beyond any time limit) and is fully offsettable
from the third year after the year it arises; the cap does not apply to the
credits of L. 296/2006 art. 1 c. 280, nor of c. 271 from 1 Jan 2010.
Returns the usable amount in year `anno` of a credit arising in year
`annoEccedenza`, given availability. -/
def utilizzabileRU (esente : Bool) (disponibile : Euro) (annoEccedenza anno : Nat) (eccedenza : Bool) : Euro :=
  if esente then disponibile
  else if eccedenza && anno ≥ annoEccedenza + 3 then disponibile
  else min disponibile limiteRU

def esenteDalLimite (credito280 credito271 : Bool) (data : Data) : Bool :=
  credito280 || (credito271 && Data.leB ⟨2010, 1, 1⟩ data)

theorem ru_limite : utilizzabileRU false 30000000 2026 2027 false = 25000000 := by decide

/-! ## Art. 64 — Invio telematico -/

/-- @fonte tu_adempimenti 64 1
Natural persons and art. 57 partnerships file income and IRAP returns
«esclusivamente in via telematica»; exempt are those who cannot use the 730
for lack of employer or pension. -/
def obbligoTelematico (personaFisicaOSocietaArt57 senzaSostitutoPer730 : Bool) : Bool :=
  personaFisicaOSocietaArt57 && !senzaSostitutoPer730

/-- @fonte tu_adempimenti 64 2
Natural persons without business or self-employment income may file from
abroad by registered mail (certain date) within the telematic deadline;
exempt taxpayers may file the 8/5/2 per mille form via Poste or online. -/
def spedizioneDallEsteroAmmessa (redditiImpresaOAutonomo : Bool) (spedizione termine : Data) (dataCerta : Bool) : Bool :=
  !redditiImpresaOAutonomo && dataCerta && entro spedizione termine

/-! ## Art. 65 — Dichiarazione semplificata dei sostituti -/

/-- @fonte tu_adempimenti 65 1
Withholding agents paying employment or self-employment income make monthly
payments stating also the amounts withheld, credits and other data. -/
def datiVersamentoMensile : List String := ["ritenute e trattenute operate", "importi a credito", "altri dati del provvedimento"]

/-- @fonte tu_adempimenti 65 2
Such communications equal «a tutti gli effetti» the data in the withholding
return (D.P.R. 322/1998 art. 4 c. 1). -/
def datoEspostoInDichiarazione (comunicatoArt65 espostoInModello770 : Bool) : Bool :=
  comunicatoArt65 || espostoInModello770

/-- @fonte tu_adempimenti 65 3
Experimental: agents with «non superiore a cinque» employees at 31 December of
the previous year (limit raisable by provvedimento); joining by conduct binds
for the whole year. -/
def ammessoSistemaSemplificato (dipendenti31Dic limiteProvvedimento : Nat) : Bool :=
  dipendenti31Dic ≤ max 5 limiteProvvedimento

/-- @fonte tu_adempimenti 65 4
Payment by F24 only via Agency online services, with direct debit authorised
on an IBAN at an affiliated bank, Poste or PSP. -/
def pagamentoRegolare (f24Telematico addebitoAutorizzato : Bool) : Bool := f24Telematico && addebitoAutorizzato

/-- @fonte tu_adempimenti 65 5
Transmission and payment by the agent directly or via the D.P.R. 322/1998
art. 3 cc. 2-bis and 3 intermediaries. -/
def trasmittenteAmmesso (direttamente intermediarioArt3 : Bool) : Bool := direttamente || intermediarioArt3

/-- @fonte tu_adempimenti 65 6
Applies from payments relating to the withholding returns of tax year 2025. -/
def art65Applicabile (annoImposta : Nat) : Bool := annoImposta ≥ 2025

/-! ## Art. 66 — Dichiarazione precompilata -/

/-- @fonte tu_adempimenti 66 1
Precompiled return for employees and assimilated (TU redditi artt. 51 and 52
c. 1 a), c), d), e), i) — except MEP allowances —, n), o)) «entro il 30
aprile di ciascun anno», for the previous year's income. -/
def scadenzaPrecompilataDipendenti (anno : Nat) : Data := ⟨anno, 4, 30⟩

def destinatarioPrecompilata (redditoDipendenteOAssimilato indennitaParlamentoEuropeo : Bool) : Bool :=
  redditoDipendenteOAssimilato && !indennitaParlamentoEuropeo

/-- @fonte tu_adempimenti 66 2
From 2024 also for other natural persons, by 30 April; from 2026 by 20 May;
third-party charges follow art. 69. -/
def scadenzaPrecompilataAltri (anno : Nat) : Option Data :=
  if anno < 2024 then none
  else if anno < 2026 then some ⟨anno, 4, 30⟩
  else some ⟨anno, 5, 20⟩

/-- Channels of access to the precompiled return. -/
inductive CanalePrecompilata
  | diretto | sostituto | caf | consulenteLavoro | commercialista | altroIntermediarioArt3
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 66 4
Available directly or, by delegation, via the withholding agent, a CAF (art.
78 c. 1 d)–f)), a labour consultant or accountant; from 2025 the c. 2 return
also via other filing intermediaries. -/
def canaleAmmesso (c : CanalePrecompilata) (delega : Bool) (precompilataC2 : Bool) (anno : Nat) : Bool :=
  match c with
  | .diretto => true
  | .altroIntermediarioArt3 => delega && precompilataC2 && anno ≥ 2025
  | _ => delega

/-- @fonte tu_adempimenti 66 5
Experimental analytical data that the taxpayer confirms or modifies; from
2024 accessible directly in a reserved area; confirmed data flow into the
return. -/
def accessoDatiAnalitici (anno : Nat) (diretto : Bool) : Bool := anno ≥ 2024 && diretto

/-- @fonte tu_adempimenti 66 6
Self-compiled returns remain possible; via CAF or professional under D.M.
164/1999 art. 13, art. 69 cc. 3–4 and art. 70 apply. -/
def modalitaPresentazioneAmmesse : List String := ["precompilata", "autonomamente compilata"]

/-! ## Art. 67 — Dati da soggetti terzi -/

/-- @fonte tu_adempimenti 67 1
The Agency may use the data of D.L. 269/2003 art. 50 c. 7. -/
def datiUtilizzabili (datiArt50c7 : Bool) : Bool := datiArt50c7

/-- @fonte tu_adempimenti 67 2
Health bodies, pharmacies and doctors (also non-accredited authorised
structures) send to the Sistema tessera sanitaria data on services rendered
(except c. 1 data). -/
def obbligoInvioTS (strutturaSanitariaOMedico datoC1 : Bool) : Bool := strutturaSanitariaOMedico && !datoC1

/-- @fonte tu_adempimenti 67 3
From the 2025 data, transmission is annual, by the term set by ministerial
decree. Number of transmissions per year. -/
def cadenzaInvioTS (annoDati : Nat) : Option Nat := if annoDati ≥ 2025 then some 1 else none

/-- @fonte tu_adempimenti 67 4
Every citizen may consult own health-expense data, regardless of the
precompiled return. -/
def consultazioneSpeseSanitarie (richiedente titolare : String) : Bool := richiedente == titolare

/-- @fonte tu_adempimenti 67 5
Further deductible expenses and income data: terms set by decree; third-party
transmission «entro il termine del 16 marzo». -/
def scadenzaAltreSpese (annoSpese : Nat) : Data := ⟨annoSpese + 1, 3, 16⟩

/-- @fonte tu_adempimenti 67 7
The Agency checks third-party data with its powers under this code. -/
def soggettoAControlloArt67 (trasmettitoreTerzo : Bool) : Bool := trasmettitoreTerzo

/-! ## Art. 68 — Accettazione e modifica -/

/-- @fonte tu_adempimenti 68 1
The precompiled return «puo' essere accettata ovvero modificata». -/
inductive EsitoPrecompilata | accettata | modificata deriving DecidableEq, Repr

/-- Filing channels of c. 2. -/
inductive CanalePresentazione | agenziaTelematico | sostituto | cafOProfessionista deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 68 2 a
Directly to the Agency online. -/
def presentazioneA : CanalePresentazione := .agenziaTelematico
/-- @fonte tu_adempimenti 68 2 b
To the withholding agent providing tax assistance. -/
def presentazioneB : CanalePresentazione := .sostituto
/-- @fonte tu_adempimenti 68 2 c
To a CAF or professional with documentation; conformity check under art. 80
c. 3 c), with liability under TU sanzioni art. 69. -/
def presentazioneC : CanalePresentazione := .cafOProfessionista

/-- @fonte tu_adempimenti 68 2
Filed by the D.M. 164/1999 art. 13 c. 1 a)–b) term (input) through a)–c). -/
def presentazionePrecompilataTempestiva (presentazione termineDM164 : Data) : Bool :=
  entro presentazione termineDM164

/-- @fonte tu_adempimenti 68 3
Direct online filing allowed «entro il 30 settembre» without being late. -/
def tardivaPrecompilata (presentazione termineDM164 : Data) (diretta : Bool) : Bool :=
  !(entro presentazione termineDM164 || (diretta && entro presentazione ⟨presentazione.anno, 9, 30⟩))

/-- @fonte tu_adempimenti 68 4
Art. 84 subjects file «entro il 7 luglio» via a) or c); any debt paid by the
IRPEF terms. -/
def scadenzaArt84 (anno : Nat) : Data := ⟨anno, 7, 7⟩

def canaleArt84Ammesso (c : CanalePresentazione) : Bool := c != .sostituto

/-- @fonte tu_adempimenti 68 5
Spouses meeting D.M. 164/1999 art. 13 c. 4 may file jointly; if only one has a
precompiled return, joint return via CAF, professional or agent. -/
def congiuntaAmmessa (requisitiArt13c4 : Bool) (precompilataSoloUno : Bool) (c : CanalePresentazione) : Bool :=
  requisitiArt13c4 && (!precompilataSoloUno || c != .agenziaTelematico)

/-- @fonte tu_adempimenti 68 7
The terms of D.M. 164/1999 art. 16 c. 4-bis b) and cc. 2–4 may be changed by
ministerial regulation (L. 400/1988 art. 17 c. 3). Effective deadline. -/
def termineEffettivo (termineLegge : Data) (termineDecreto : Option Data) : Data :=
  termineDecreto.getD termineLegge

/-! ## Art. 69 — Limiti ai controlli -/

/-- How the precompiled return was filed. -/
structure PresentazionePrecompilata where
  canale : CanalePresentazione
  modifiche : Bool
  /-- modifications affect income or tax -/
  modificheIncidenti : Bool
  /-- this third-party charge datum was modified -/
  onereModificato : Bool
  /-- this datum is a health expense -/
  spesaSanitaria : Bool := false

/-- Who bears the formal check of a datum, if any. -/
inductive ControlloFormale | nessuno | contribuente | cafOProfessionista deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 69 1
Accepted without changes (directly, via agent, CAF or professional): no
formal check on third-party charge data; subjective conditions still checked. -/
def controlloSenzaModifiche : ControlloFormale := .nessuno

/-- @fonte tu_adempimenti 69 2
Filed directly or via agent with changes affecting income or tax: exclusion
lost except for unmodified third-party charges; modified ones checked on the
documents causing the change. -/
def controlloModificheDirette (p : PresentazionePrecompilata) : ControlloFormale :=
  if p.modificheIncidenti && !p.onereModificato then .nessuno
  else if p.modificheIncidenti then .contribuente
  else .nessuno

/-- @fonte tu_adempimenti 69 3
With changes via CAF or professional: formal check on the CAF/professional
(also on third-party data), taxes and interest on the taxpayer; unmodified
health expenses not checked and no document retention. -/
def controlloModificheCaf (p : PresentazionePrecompilata) : ControlloFormale :=
  if p.spesaSanitaria && !p.onereModificato then .nessuno else .cafOProfessionista

/-- @fonte tu_adempimenti 69 1
Overall allocation of the formal check on a third-party charge datum. -/
def controlloFormale (p : PresentazionePrecompilata) : ControlloFormale :=
  if !p.modifiche then controlloSenzaModifiche
  else match p.canale with
    | .cafOProfessionista => controlloModificheCaf p
    | _ => controlloModificheDirette p

/-- @fonte tu_adempimenti 69 4
Direct/agent filing with changes that are incoherent or yield a refund «di
importo superiore a 4.000 euro»: preventive checks within four months of the
filing deadline (or of filing, if later); refund paid «non oltre il sesto
mese». -/
def controlloPreventivoAmmesso (modificheIncidenti incoerenti : Bool) (rimborso : Euro) : Bool :=
  modificheIncidenti && (incoerenti || rimborso > 400000)

def dataRiferimento (termine trasmissione : Data) : Data :=
  if trasmissione.leB termine then termine else trasmissione

def scadenzaControlloPreventivo (termine trasmissione : Data) : Data := (dataRiferimento termine trasmissione).piuMesi 4
def scadenzaRimborsoPreventivo (termine trasmissione : Data) : Data := (dataRiferimento termine trasmissione).piuMesi 6

/-- @fonte tu_adempimenti 69 5
The article applies also to returns filed under art. 66 c. 5. -/
def art69SiApplica (precompilata art66c5 : Bool) : Bool := precompilata || art66c5

/-- @fonte tu_adempimenti 70 1
D.M. 164/1999 art. 26 applies from tax assistance given in 2015. -/
def art26DM164Applicabile (annoAssistenza : Nat) : Bool := annoAssistenza ≥ 2015

/-- @fonte tu_adempimenti 71 1
Municipalities send, «esclusivamente per via telematica» via the Portale del
federalismo fiscale, the data of their IRPEF surcharge rules together with the
regulations. -/
def invioAddizionaleRegolare (contestualeAlRegolamento telematicoPortale : Bool) : Bool :=
  contestualeAlRegolamento && telematicoPortale

/-! ## Art. 73 — Compensazione dei rimborsi da assistenza -/

/-- @fonte tu_adempimenti 73 1
From 1 January 2015, a) and b) below. -/
def art73Applicabile (d : Data) : Bool := Data.leB ⟨2015, 1, 1⟩ d

/-- @fonte tu_adempimenti 73 1 a
Refunds paid on CAF/professional results are offset by F24 (TU versamenti
art. 3) in the month after the refund, within art. 83 c. 5; not counted in the
TU versamenti art. 3 c. 10 cap. Returns the month of the offset. -/
def meseCompensazioneRimborso (rimborso : Data) : Nat × Nat :=
  if rimborso.mese = 12 then (rimborso.anno + 1, 1) else (rimborso.anno, rimborso.mese + 1)

def rilevaPerLimiteCompensazione (rimborsoAssistenza : Bool) : Bool := !rimborsoAssistenza

/-- @fonte tu_adempimenti 73 1 b
Excess withholding/substitute-tax payments are offset only by F24, outside
the art. 3 c. 10 cap. -/
def scomputoEccedenzaAmmesso (medianteF24 : Bool) : Bool := medianteF24

/-! ## Art. 74 -/

/-- @fonte tu_adempimenti 74 1
INPS makes available monthly the data on employers and employees' positions.
Transmissions per year. -/
def cadenzaInps : Nat := 12

/-- @fonte tu_adempimenti 74 2
For tax acts only, the extinction of a company (c.c. 2495) «ha effetto
trascorsi cinque anni dalla richiesta di cancellazione». -/
def societaEstintaAiFiniFiscali (richiestaCancellazione oggi : Data) : Bool :=
  (Data.mk (richiestaCancellazione.anno + 5) richiestaCancellazione.mese richiestaCancellazione.giorno).ltB oggi

/-- @fonte tu_adempimenti 74 3
From 13 December 2014, c. 2 and TU versamenti art. 117 cc. 1, 3 create no new
filing duties. -/
def nuoviObblighiDichiarativi : Bool := false

/-- @fonte tu_adempimenti 74 4
Taxpayers deducting periodic allowances to the spouse (TU redditi art. 10
c. 1 c)) state the recipient's codice fiscale. -/
def deduzioneAssegnoRegolare (codiceBeneficiarioIndicato : Bool) : Bool := codiceBeneficiarioIndicato

/-! ## Art. 76 — Precompilata IVA -/

/-- @fonte tu_adempimenti 76 1
From operations of 1 July 2021, drafts of a)–b) for resident and established
VAT taxpayers. -/
def bozzeDisponibili (operazione : Data) (residenteOStabilito : Bool) : Bool :=
  residenteOStabilito && Data.leB ⟨2021, 7, 1⟩ operazione

/-- @fonte tu_adempimenti 76 1 a
Drafts of the registers of TU IVA artt. 86 and 88. -/
def bozzaA : List String := ["registro art. 86 TU IVA", "registro art. 88 TU IVA"]
/-- @fonte tu_adempimenti 76 1 b
Draft periodic VAT liquidation. -/
def bozzaB : List String := ["liquidazione periodica IVA"]

/-- @fonte tu_adempimenti 76 2
From operations of 1 January 2022 also the draft annual VAT return. -/
def bozzaDichiarazioneIva (operazione : Data) : Bool := Data.leB ⟨2022, 1, 1⟩ operazione

/-- @fonte tu_adempimenti 76 3
Those who validate or complete the register drafts (also via delegated
intermediaries) are relieved of keeping the art. 86/88 registers, save the
art. 23 c. 2 register; not if they opted under art. 23 c. 5. -/
def obbligoRegistriIva (convalidaOIntegra opzioneArt23c5 : Bool) : Bool :=
  !convalidaOIntegra || opzioneArt23c5

/-- @fonte tu_adempimenti 76 5
Offsetting platform for e-invoiced commercial credits/debts between residents
(not public administrations); offset extinguishes up to the matching amount,
provided no party is in insolvency or restructuring proceedings or a
registered recovery plan. Returns the amount extinguished. -/
def compensazionePiattaforma (credito debito : Euro) (pa proceduraConcorsuale : Bool) : Euro :=
  if pa || proceduraConcorsuale then 0 else min credito debito

end LeanLeggi.Codice.Adempimenti
