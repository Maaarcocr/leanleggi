import LeanLeggi.Codice.Adempimenti.VocabolarioA
/-!
# TU adempimenti e accertamento, artt. 49–60: ISA, comunicazioni IVA,
dichiarazione dei redditi, monitoraggio fiscale

@nonnormativo tu_adempimenti 49 3 guidance for the revision of the indices (aims of the analysis), no rule to encode
@nonnormativo tu_adempimenti 49 11 delegation: further exclusions may be set by ministerial decree
@nonnormativo tu_adempimenti 49 19 organizational: Sogei tasks and conventions, no taxpayer rule
@nonnormativo tu_adempimenti 49 21 delegation: further implementing provisions by provvedimento
@nonnormativo tu_adempimenti 51 2 delegation: modalities and data of the communication set by provvedimento
@nonnormativo tu_adempimenti 58 3 delegation: content and annual euro exchange values set by provvedimento
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-! ## Art. 49 — Indici sintetici di affidabilita' fiscale (ISA) -/

/-- An ISA score: «su una scala da 1 a 10». -/
structure PunteggioIsa where
  valore : Nat
  valido : 1 ≤ valore ∧ valore ≤ 10 := by decide

/-- @fonte tu_adempimenti 49 1
ISA apply to businesses, arts and professions and express «su una scala da 1
a 10 il grado di affidabilita' fiscale», based on data declared within the
ordinary terms, also for access to the c. 15 rewards. A score is admissible
iff it is in [1, 10]. -/
def punteggioAmmissibile (v : Nat) : Bool := 1 ≤ v && v ≤ 10

def soggettoIsa (impresa arteOProfessione : Bool) : Bool := impresa || arteOProfessione

/-- @fonte tu_adempimenti 49 2
Indices approved by decree «entro il mese di marzo del periodo d'imposta
successivo»; extraordinary integrations by April; revision «almeno ogni due
anni»; activities to elaborate identified by provvedimento by January of each
year. -/
def scadenzaApprovazioneIsa (periodo : Nat) : Data := ⟨periodo + 1, 3, 31⟩
def scadenzaIntegrazioneIsa (periodo : Nat) : Data := ⟨periodo + 1, 4, 30⟩
def scadenzaProvvedimentoAttivita (anno : Nat) : Data := ⟨anno, 1, 31⟩
def revisioneDovuta (annoUltimaRevisione anno : Nat) : Bool := anno ≥ annoUltimaRevisione + 2

/-- Sources of ISA data. -/
inductive FonteIsa
  | dichiarazioni | anagrafeTributaria | agenzieFiscali | inps | ispettoratoLavoro
  | guardiaDiFinanza | altreFonti
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 49 4
Data are drawn from returns, the anagrafe, the agencies, INPS, the labour
inspectorate, the Guardia di finanza and other sources (open list). -/
def fontiIsa : List FonteIsa :=
  [.dichiarazioni, .anagrafeTributaria, .agenzieFiscali, .inps, .ispettoratoLavoro, .guardiaDiFinanza, .altreFonti]

/-- @fonte tu_adempimenti 49 5
ISA taxpayers declare the relevant data «indipendentemente dal regime di
determinazione del reddito utilizzato»; data identified by provvedimento by
31 January of the year of application; the same duty applies meanwhile to
parametri and studi di settore. -/
def obbligoDatiIsa (soggettoAdIsaOParametriOStudi : Bool) (_regimeReddito : String) : Bool :=
  soggettoAdIsaOParametriOStudi

def scadenzaProvvedimentoDatiIsa (anno : Nat) : Data := ⟨anno, 1, 31⟩

/-- @fonte tu_adempimenti 49 6
From the period in progress at 31 December 2020, the ISA models exclude data
already in other parts of the return. -/
def datoEsclusoDaModelloIsa (periodo : Nat) (giaInAltriQuadri : Bool) : Bool :=
  periodo ≥ 2020 && giaInAltriQuadri

/-- @fonte tu_adempimenti 49 7
The Agency makes available to taxpayers or intermediaries the information it
holds referable to them for the ISA data; elements, sources and modalities set
by provvedimento (Garante heard). Access is limited to the taxpayer's own
data. -/
def accessoDatiIsa (richiedente titolare : String) (intermediarioDelegato : Bool) : Bool :=
  richiedente == titolare || intermediarioDelegato

/-- @fonte tu_adempimenti 49 8
The Agency provides software to fill in and transmit the data and the results
of applying the indices. -/
def strumentiAgenzia : List String := ["software di compilazione e trasmissione", "esiti degli indici"]

/-- @fonte tu_adempimenti 49 9
Software available «entro il giorno 15 del mese di aprile del periodo
d'imposta successivo». -/
def scadenzaSoftwareIsa (periodo : Nat) : Data := ⟨periodo + 1, 4, 15⟩

/-- Facts on the ISA exclusion causes. -/
structure CauseEsclusioneIsa where
  inizioOCessazione : Bool
  nonNormaleSvolgimento : Bool
  /-- revenues of TU redditi art. 94 c. 1 (except c), d), e)) or fees of art. 56 c. 1 -/
  ricaviOCompensi : Euro
  /-- limit set by the approval decree of the relevant index -/
  limiteDecreto : Euro

/-- @fonte tu_adempimenti 49 10 a
Periods in which the activity started or ceased or is not in normal
conditions. -/
def esclusione10a (c : CauseEsclusioneIsa) : Bool := c.inizioOCessazione || c.nonNormaleSvolgimento

/-- @fonte tu_adempimenti 49 10 b
Revenues or fees above the limit of the approval decree. -/
def esclusione10b (c : CauseEsclusioneIsa) : Bool := c.ricaviOCompensi > c.limiteDecreto

/-- @fonte tu_adempimenti 49 10
«Gli indici non si applicano» in periods meeting a) or b). -/
def isaApplicabile (c : CauseEsclusioneIsa) (esclusioneDaDecretoC11 : Bool) : Bool :=
  !esclusione10a c && !esclusione10b c && !esclusioneDaDecretoC11

/-- @fonte tu_adempimenti 49 12
An expert commission, unpaid and without reimbursement, gives its opinion
before each index is approved; until set up, the L. 146/1998 commission
acts. An index may be approved only after the opinion. -/
def compensoCommissario : Euro := 0
def approvazioneIsaRegolare (parereCommissione : Bool) : Bool := parereCommissione

/-- @fonte tu_adempimenti 49 13
Further positive components may be declared to improve the score; they count
for IRAP and increase VAT turnover; VAT on them, save proof to the contrary,
at the average rate = (VAT on taxable operations − VAT on sales of
depreciable goods) / declared turnover. -/
def ivaSuUlterioriComponenti (ulteriori ivaImponibili ivaCessioniBeniAmmortizzabili volumeAffari : Euro) : Euro :=
  if volumeAffari = 0 then 0
  else ulteriori * (ivaImponibili - ivaCessioniBeniAmmortizzabili) / volumeAffari

theorem iva_media_esempio : ivaSuUlterioriComponenti 100000 22000 2000 100000 = 20000 := by decide

/-- @fonte tu_adempimenti 49 14
No penalties or interest on these amounts if the tax is paid by the balance
deadline (instalments allowed under TU versamenti art. 10). -/
def sanzioniUlterioriComponenti (versamento scadenzaSaldo : Data) : Bool := !entro versamento scadenzaSaldo

/-- ISA rewards. -/
inductive BeneficioIsa
  | esoneroVistoCompensazione | esoneroVistoRimborsoIva | noSocietaNonOperative
  | noPresunzioniSemplici | anticipoDecadenza | noSintetico
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 49 15 a
No visto for offsets up to 70,000 euro/year (VAT) and 50,000 euro/year
(direct taxes and IRAP). -/
def esoneroVistoCompensazione (iva : Bool) (importo : Euro) : Bool :=
  importo ≤ (if iva then 7000000 else 5000000)

/-- @fonte tu_adempimenti 49 15 b
No visto or guarantee for VAT refunds up to 70,000 euro/year. -/
def esoneroVistoRimborso (importo : Euro) : Bool := importo ≤ 7000000

/-- @fonte tu_adempimenti 49 15 c
Exclusion of the non-operating-company rules (TU redditi art. 301 cc. 1–9). -/
def beneficioC : BeneficioIsa := .noSocietaNonOperative

/-- @fonte tu_adempimenti 49 15 d
Exclusion of assessments on simple presumptions (art. 254 c. 1 d) second
period, art. 283 c. 2 second period). -/
def beneficioD : BeneficioIsa := .noPresunzioniSemplici

/-- @fonte tu_adempimenti 49 15 e
Assessment deadline (art. 293 c. 1) anticipated by «almeno un anno»,
graduated by score. `anniAnticipo` comes from the c. 16 provvedimento. -/
def termineDecadenzaRidotto (termineOrdinario : Nat) (anniAnticipo : Nat) : Nat :=
  termineOrdinario - max 1 anniAnticipo

/-- @fonte tu_adempimenti 49 15 f
No synthetic assessment (art. 253) provided the assessable income «non ecceda
di due terzi il reddito dichiarato». -/
def esclusioneSintetico (redditoAccertabile redditoDichiarato : Euro) : Bool :=
  3 * redditoAccertabile ≤ 5 * redditoDichiarato

theorem sintetico_soglia : esclusioneSintetico 166 100 = true ∧ esclusioneSintetico 167 100 = false := by decide

/-- @fonte tu_adempimenti 49 15
Rewards granted by score level (thresholds set by the c. 16 provvedimento,
input here as the set of rewards reached). -/
def benefici (livelliRaggiunti : List BeneficioIsa) : List BeneficioIsa := livelliRaggiunti

/-- @fonte tu_adempimenti 49 16
Score levels linked to the rewards, also over past years, set by
provvedimento; access terms may differ by activity. Model: a reward is due if
the score reaches the threshold set for it. -/
def beneficioSpetta (punteggio soglia : Nat) : Bool := punteggio ≥ soglia

/-- @fonte tu_adempimenti 49 17
If violations require a criminal report (c.p.p. 331) for a TU sanzioni crime,
rewards c)–f) do not apply in that period. -/
def beneficioApplicabile (b : BeneficioIsa) (obbligoDenunciaPenale : Bool) : Bool :=
  match b with
  | .esoneroVistoCompensazione | .esoneroVistoRimborsoIva => true
  | _ => !obbligoDenunciaPenale

/-- @fonte tu_adempimenti 49 18
Agency and Guardia di finanza take the ISA score and the art. 7 c. 6 archive
into account in risk-based audit strategies. Inputs to risk selection. -/
structure InputRischio where
  punteggioIsa : Option Nat
  datiArchivioRapporti : Bool

/-- @fonte tu_adempimenti 49 20
Before contesting omitted or wrong ISA data, the Agency must make its
information available (artt. 112–114) and invite correction; conduct is
weighed in the sanction; on omission, assessment under art. 254 c. 2 and
art. 285 after contraddittorio (art. 349). -/
def contestazioneIsaAmmessa (invitoPreventivo : Bool) : Bool := invitoPreventivo

def accertamentoInduttivoIsaAmmesso (omissione contraddittorio : Bool) : Bool := omissione && contraddittorio

/-- @fonte tu_adempimenti 49 22
Parametri and studi di settore cease to apply for periods covered by ISA;
references in non-audit rules are read as referring to ISA; for earlier
periods the rules in force on 23 June 2017 apply. -/
def strumentoApplicabile (periodoConIsa : Bool) : String :=
  if periodoConIsa then "ISA" else "parametri e studi di settore (norme vigenti al 23 giugno 2017)"

/-! ## Art. 50 — ISA 2020–2022 -/

/-- @fonte tu_adempimenti 50 1
For periods in progress at 31 Dec 2020, 2021 and 2022, special methodologies
a)–b) for the COVID crisis. -/
def periodoCovidIsa (periodo : Nat) : Bool := periodo == 2020 || periodo == 2021 || periodo == 2022

/-- @fonte tu_adempimenti 50 1 a
Sogei defines methodologies using directly existing databases (also
interconnected and pseudonymised). -/
def metodologiaSogei (periodo : Nat) : Bool := periodoCovidIsa periodo

/-- @fonte tu_adempimenti 50 1 b
By derogation from art. 49 c. 5 second period, further data may be identified
on proposals of the commission members. -/
def derogaDatiUlteriori (periodo : Nat) : Bool := periodoCovidIsa periodo

/-- @fonte tu_adempimenti 50 2
Score considered in audit strategies: for 2018 also the 2019 score; for 2020
the higher of 2018 and 2019; for 2021 the higher of 2019 and 2020; for 2022
the higher of 2020 and 2021. `p` gives the score of each period. -/
def punteggioPerControlli (periodo : Nat) (p : Nat → Nat) : Nat :=
  match periodo with
  | 2018 => max (p 2018) (p 2019)
  | 2020 => max (p 2020) (max (p 2018) (p 2019))
  | 2021 => max (p 2021) (max (p 2019) (p 2020))
  | 2022 => max (p 2022) (max (p 2020) (p 2021))
  | n => p n

/-! ## Art. 51 — Comunicazione delle liquidazioni periodiche IVA -/

/-- @fonte tu_adempimenti 51 1
Telematic communication «entro l'ultimo giorno del secondo mese successivo a
ogni trimestre»; for Q2 by 30 September; Q4 may be given with the annual
return, then filed by February. -/
def scadenzaLipe (anno trimestre : Nat) : Data :=
  match trimestre with
  | 1 => ⟨anno, 5, 31⟩
  | 2 => ⟨anno, 9, 30⟩
  | 3 => ⟨anno, 11, 30⟩
  | _ => ⟨anno + 1, 2, giorniMese (anno + 1) 2⟩

theorem lipe_q4 : scadenzaLipe 2027 4 = ⟨2028, 2, 29⟩ := by decide

def lipeTempestiva (anno trimestre : Nat) (invio : Data) (telematica : Bool) : Bool :=
  telematica && entro invio (scadenzaLipe anno trimestre)

/-- @fonte tu_adempimenti 51 3
Due also with a credit; exempt are those not bound to the annual return or to
periodic liquidations, provided the conditions persist through the year. -/
def obbligoLipe (soggettoIva esonerato condizioniPermangono : Bool) : Bool :=
  soggettoIva && !(esonerato && condizioniPermangono)

/-- @fonte tu_adempimenti 51 4
Several activities with separate liquidation: one summary communication per
period. -/
def numeroComunicazioniLipe (_attivita : Nat) : Nat := 1

/-- @fonte tu_adempimenti 51 5
The Agency shares coherence checks (e-invoices, receipts, payments); if the
result differs, the taxpayer is informed and may explain or regularise by
ravvedimento (TU sanzioni art. 14); art. 276 c. 3 applies regardless of its
conditions. -/
def informazioneContribuente (esitoDiverso : Bool) : Bool := esitoDiverso

/-! ## Art. 52 — Dichiarazione dei soggetti passivi -/

/-- @fonte tu_adempimenti 52 1
Every taxpayer files annually «anche se non ne consegue alcun debito
d'imposta»; bookkeepers under art. 19 file even without income. -/
def obbligoDichiarazioneBase (possiedeRedditi obbligatoScritture : Bool) : Bool :=
  possiedeRedditi || obbligatoScritture

/-- @fonte tu_adempimenti 52 2
One return for IRPEF or IRES; income items not shown «si considerano non
dichiarati ai fini dell'accertamento e delle sanzioni». -/
def redditoDichiarato (indicatiElementiAttiviPassivi : Bool) : Bool := indicatiElementiAttiviPassivi

/-- @fonte tu_adempimenti 52 3
A natural person's return covers own income, income imputed under TU redditi
art. 4, separately-taxed income (art. 19 c. 1 e)–q), art. 23); art. 19 c. 1
a)–d) income only if paid by persons not bound to withhold. -/
def daIncludere (separataLettereAD pagatoDaSostituto : Bool) : Bool :=
  !separataLettereAD || !pagatoDaSostituto

/-- Facts for the exemptions of c. 4. -/
structure FattiEsonero where
  obbligatoScritture : Bool
  nessunReddito : Bool
  /-- only exempt income and income subject to final withholding, plus the
  items below -/
  soloEsentiOTitoloImposta : Bool
  redditiFondiari : Euro          -- gross of the art. 10 c. 5 deduction
  soloAbitazionePrincipale : Bool -- land income only from main home
  altriRedditi : Bool
  impostaLorda : Euro
  detrazioni12_13 : Euro
  ritenute : Euro

/-- @fonte tu_adempimenti 52 4 a
No income and no bookkeeping duty. -/
def esonero52a (f : FattiEsonero) : Bool := !f.obbligatoScritture && f.nessunReddito
/-- @fonte tu_adempimenti 52 4 b
Only exempt/final-withholding income and land income «non superiore a euro
185,92 annui». -/
def esonero52b (f : FattiEsonero) : Bool :=
  !f.obbligatoScritture && f.soloEsentiOTitoloImposta && !f.altriRedditi && f.redditiFondiari ≤ 18592
/-- @fonte tu_adempimenti 52 4 c
Only exempt/final-withholding income and the main home. -/
def esonero52c (f : FattiEsonero) : Bool :=
  !f.obbligatoScritture && f.soloEsentiOTitoloImposta && f.soloAbitazionePrincipale && !f.altriRedditi
/-- @fonte tu_adempimenti 52 4 d
As c) plus other income for which gross tax − art. 12–13 deductions −
withholdings «non superiore a euro 10,33»; they may still file the 8/5/2 per
mille form. -/
def esonero52d (f : FattiEsonero) : Bool :=
  !f.obbligatoScritture && f.soloEsentiOTitoloImposta &&
  f.impostaLorda - f.detrazioni12_13 - f.ritenute ≤ 1033

/-- @fonte tu_adempimenti 52 4
Exempt from the return under any of a)–d). -/
def esoneratoDichiarazione (f : FattiEsonero) : Bool :=
  esonero52a f || esonero52b f || esonero52c f || esonero52d f

/-- @fonte tu_adempimenti 52 5
The exempt taxpayer may still file. -/
def presentazioneAmmessa (obbligato esonerato : Bool) : Bool := obbligato || esonerato

/-- @fonte tu_adempimenti 52 6
If several persons must file the same return, one filing discharges all. -/
def obbligoAdempiuto (presentazioniCoobbligati : List Bool) : Bool := presentazioniCoobbligati.any id

/-- @fonte tu_adempimenti 52 7
For legally incapable persons the duty rests on the legal representative. -/
def obbligatoAllaPresentazione (incapace : Bool) : String :=
  if incapace then "rappresentante legale" else "contribuente"

/-! ## Artt. 53–57 — Contenuto e documentazione -/

/-- @fonte tu_adempimenti 53 1
Natural persons: data to identify the taxpayer, determine income and tax and
carry out checks, excluding what the administration can acquire directly. -/
def datoRichiestoPF (necessario acquisibileDirettamente : Bool) : Bool :=
  necessario && !acquisibileDirettamente

/-- @fonte tu_adempimenti 54 1
Sole traders draw up and keep (art. 29 period) the balance sheet; the
items for business income not resulting from it go in a separate schedule. -/
def obbligoBilancioImprenditore (semplificatoNonOptante : Bool) : Bool := !semplificatoNonOptante

/-- @fonte tu_adempimenti 54 2
c. 1 does not apply to simplified-regime subjects that did not opt for the
ordinary regime. -/
def esclusoArt54c1 (ammessoSemplificato optatoOrdinario : Bool) : Bool :=
  ammessoSemplificato && !optatoOrdinario

/-- @fonte tu_adempimenti 54 3
Certificates, proofs of tax credits, payments and deductible charges kept for
the art. 293 period and shown on request. -/
def obbligoConservazioneCertificazioni (annoDichiarazione anno termineArt293 : Nat) : Bool :=
  anno ≤ annoDichiarazione + termineArt293

/-- @fonte tu_adempimenti 55 1
IRES subjects: also data of at least one representative. -/
def datiRappresentanteRichiesti : Nat := 1

/-- @fonte tu_adempimenti 56 1
IRES subjects keep the balance sheet or account with minutes and reports for
the art. 29 period; non-resulting items in a schedule. -/
def obbligoConservazioneBilancioIres (accertamentiDefiniti : Bool) : Bool := !accertamentiDefiniti

/-- @fonte tu_adempimenti 56 2
Non-commercial resident entities (TU redditi art. 82 c. 1 c)) keep the balance
of their commercial activities, unless simplified and not opted. -/
def obbligoBilancioEnc (attivitaCommerciale semplificatoNonOptante : Bool) : Bool :=
  attivitaCommerciale && !semplificatoNonOptante

/-- @fonte tu_adempimenti 56 3
Non-residents (art. 82 c. 1 d)) keep the balance of Italian permanent
establishments; not società semplici and assimilated, nor non-commercial
entities without Italian commercial activity or simplified and not opted.
The duty concerns «il bilancio relativo alle attivita' esercitate nel
territorio dello Stato mediante stabili organizzazioni»: without an Italian
permanent establishment there is no such balance sheet to keep. -/
def obbligoBilancioNonResidente (stabileOrganizzazioneItalia societaSempliceOEquiparata enteNonCommerciale
    attivitaCommercialeItalia semplificatoNonOptante : Bool) : Bool :=
  stabileOrganizzazioneItalia && !societaSempliceOEquiparata &&
    !(enteNonCommerciale && (!attivitaCommercialeItalia || semplificatoNonOptante))

/-- @fonte tu_adempimenti 56 4
Certificates and proofs of payments and of charges under TU redditi artt. 150,
155, 156 kept for the art. 293 period and shown on request. -/
def obbligoConservazioneIres := obbligoConservazioneCertificazioni

/-- @fonte tu_adempimenti 57 1
Partnerships and assimilated entities file a return for the IRPEF/IRES due by
partners. -/
def obbligoDichiarazioneSocietaPersone (soggettoArt5 : Bool) : Bool := soggettoArt5

/-- @fonte tu_adempimenti 57 2
Content: art. 52 c. 2 and art. 55 c. 1. -/
def contenutoDichiarazioneSocieta : List String := ["elementi art. 52 c. 2", "dati art. 55 c. 1"]

/-- @fonte tu_adempimenti 57 3
They draw up and keep the balance sheet; schedule for non-resulting items. -/
def obbligoBilancioSocieta (esclusoC4 : Bool) : Bool := !esclusoC4

/-- @fonte tu_adempimenti 57 4
c. 3 does not apply to simplified-regime subjects not opting, nor to società
semplici and assimilated. -/
def esclusoArt57c3 (semplificatoNonOptante societaSemplice : Bool) : Bool :=
  semplificatoNonOptante || societaSemplice

/-- @fonte tu_adempimenti 57 5
Certificates and proofs kept for the art. 293 period, shown on request. -/
def obbligoConservazioneSocieta := obbligoConservazioneCertificazioni

/-! ## Artt. 58–60 — Monitoraggio fiscale -/

/-- Facts on a foreign asset. -/
structure AttivitaEstera where
  /-- natural person, non-commercial entity or società semplice, resident -/
  soggettoQualificato : Bool
  /-- direct holder or beneficial owner (D.Lgs. 231/2007) -/
  possessoreOTitolareEffettivo : Bool
  /-- capable of producing income taxable in Italy -/
  suscettibileReddito : Bool
  /-- managed by a resident intermediary that withheld tax on flows -/
  gestitaDaIntermediarioConRitenuta : Bool
  /-- bank account/deposit -/
  contoDeposito : Bool
  /-- max total value of foreign accounts in the period -/
  valoreMassimoConti : Euro
  /-- foreign real estate with no change in the period -/
  immobileSenzaVariazioni : Bool

/-- @fonte tu_adempimenti 58 1
Residents holding (also as beneficial owners) foreign investments, financial
assets or crypto-assets capable of producing Italian-taxable income must state
them in the return. -/
def obbligoQuadroRW (a : AttivitaEstera) : Bool :=
  a.soggettoQualificato && a.possessoreOTitolareEffettivo && a.suscettibileReddito

/-- @fonte tu_adempimenti 58 2
No duty for assets with resident intermediaries that withheld, for foreign
accounts whose max total value «non sia superiore a 15.000 euro», and for
foreign real estate without changes (IVIE payments apart). -/
def esoneroQuadroRW (a : AttivitaEstera) : Bool :=
  a.gestitaDaIntermediarioConRitenuta ||
  (a.contoDeposito && a.valoreMassimoConti ≤ 1500000) ||
  a.immobileSenzaVariazioni

def dichiarareAttivita (a : AttivitaEstera) (esoneroArt60 : Bool) : Bool :=
  obbligoQuadroRW a && !esoneroQuadroRW a && !esoneroArt60

theorem conto_15000 : (1500000 : Euro) ≤ 1500000 := by decide

/-- @fonte tu_adempimenti 59 1
Undeclared foreign investments and financial assets are presumed, save proof
to the contrary, to yield the official reference rate of the period, unless
the return states that income is received later or that assets cannot produce
income; proof within 60 days of the office's request. Returns the presumed
yield. -/
def redditoPresunto (valore : Euro) (tassoPermille : Nat) (redditiDichiarati percezioneSuccessivaOInfruttifero provaContraria : Bool) : Euro :=
  if presunzione (!redditiDichiarati && !percezioneSuccessivaOInfruttifero) provaContraria
  then pct valore tassoPermille 1000 else 0

def provaTempestiva (richiesta prova : Data) : Bool := entroGiorni richiesta prova 60

/-- @fonte tu_adempimenti 60 1 a
Persons working abroad for the State, its subdivisions or local bodies, or for
international organizations, whose Italian residence rests on treaties —
limited to the period of work abroad. -/
def esonero60a (lavoroEsteroPerStatoOOrgInt residenzaDaAccordi inPeriodoLavoroEstero : Bool) : Bool :=
  lavoroEsteroPerStatoOOrgInt && residenzaDaAccordi && inPeriodoLavoroEstero

/-- @fonte tu_adempimenti 60 1 b
Frontier and neighbouring-country workers, for assets held in the country of
work. -/
def esonero60b (frontaliere attivitaNelPaeseDiLavoro : Bool) : Bool := frontaliere && attivitaNelPaeseDiLavoro

/-- @fonte tu_adempimenti 60 1
art. 58 duties do not apply in cases a) and b). -/
def esoneroArt60 (a b : Bool) : Bool := a || b

/-- @fonte tu_adempimenti 60 2
The b) exemption extends to the salary account also for spouse and
first-degree relatives who are co-holders or proxies, limited to those sums. -/
def esoneroFamiliareFrontaliere (contoStipendio coniugeOParentePrimoGrado cointestatarioODelegato : Bool) : Bool :=
  contoStipendio && coniugeOParentePrimoGrado && cointestatarioODelegato

end LeanLeggi.Codice.Adempimenti
