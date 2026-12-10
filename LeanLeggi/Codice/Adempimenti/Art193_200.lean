import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 193–200
FATCA/CRS due diligence and reporting by financial institutions; US TIN;
country-by-country reporting.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 193 — Obblighi di comunicazione -/

/-- Kinds of financial institution named in art. 193 c. 1. -/
inductive TipoIstituzione
  | banca | sim | posteItaliane | sgr | societaFinanziaria | fiduciaria | altraIstituzione
  deriving DecidableEq, Repr

/-- A financial institution or establishment. -/
structure Istituzione where
  tipo : TipoIstituzione
  residenteItalia : Bool
  /-- this unit is a permanent establishment abroad of a resident institution -/
  stabileOrgEstero : Bool := false
  /-- this unit is an Italian permanent establishment of a non-resident institution -/
  stabileOrgInItaliaDiNonResidente : Bool := false

/-- @fonte tu_adempimenti 193 1
Reporting institutions: resident banks, SIM, Poste italiane, SGR,
financial and trust companies and any other resident financial institution,
excluding their foreign permanent establishments, plus Italian permanent
establishments of non-resident institutions. They report account and
payment information of art. 194 c. 10 to the Agenzia. -/
def istituzioneObbligata (i : Istituzione) : Bool :=
  (i.residenteItalia && !i.stabileOrgEstero) || i.stabileOrgInItaliaDiNonResidente

/-! ## Art. 194 — Adeguata verifica -/

/-- Account holder at opening. -/
structure Titolare where
  personaFisica : Bool
  residenteItalia : Bool
  residenteUSA : Bool
  cittadinoUSA : Bool
  /-- passive non-financial entity -/
  entitaNonFinanziariaPassiva : Bool := false
  /-- for an NFE: controlled by US residents or citizens -/
  controllataDaUS : Bool := false
  /-- the State of residence issues tax codes -/
  codicePrevistoStatoResidenza : Bool := true

/-- Data items to acquire. -/
inductive Dato
  | codiceFiscaleEstero | attestazioneResidenza | tinUSA | attestazioneResidenzaUSA
  | cognomeNome | luogoDataNascita | indirizzo | documentazioneCittadinanzaUSA
  | denominazione | sedeLegale
  | datiControllanti          -- a) and b) for each controlling person (c. 2)
  | ruoloControllanti         -- c. 3
  | ruoloDetentoriQuote       -- c. 4
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 194 1 a
@fonte tu_adempimenti 194 1 b
@fonte tu_adempimenti 194 1 c
On opening an account by a non-resident or a US citizen wherever resident:
a) foreign tax code (if that State issues one) and residence certificate,
plus US TIN and US residence certificate for US citizens; b) for natural
persons name, birth place and date, address, citizenship documents for US
citizens; c) for others name and registered office. -/
def datiApertura (t : Titolare) : List Dato :=
  if !(!t.residenteItalia || t.cittadinoUSA) then [] else
  let a := (if t.codicePrevistoStatoResidenza then [Dato.codiceFiscaleEstero] else []) ++
    [.attestazioneResidenza] ++ (if t.cittadinoUSA then [.tinUSA, .attestazioneResidenzaUSA] else [])
  let b := if t.personaFisica then
      [Dato.cognomeNome, .luogoDataNascita, .indirizzo] ++
        (if t.cittadinoUSA then [.documentazioneCittadinanzaUSA] else [])
    else [Dato.denominazione, .sedeLegale]
  a ++ b

/-- @fonte tu_adempimenti 194 2
@fonte tu_adempimenti 194 3
Passive NFEs wherever resident: a) and c) for the entity plus a) and b)
for each controlling person (lettera a) asks for the foreign tax code only
«a condizione che il codice sia previsto» in the State of residence); from
1 Jan 2026 also the role(s) by which they control the entity. -/
def datiEntitaPassiva (apertura : Data) (t : Titolare) : List Dato :=
  if !t.entitaNonFinanziariaPassiva then [] else
  (if t.codicePrevistoStatoResidenza then [Dato.codiceFiscaleEstero] else []) ++
  [Dato.attestazioneResidenza, .denominazione, .sedeLegale, .datiControllanti] ++
    (if Data.le ⟨2026, 1, 1⟩ apertura then [.ruoloControllanti] else [])

/-- @fonte tu_adempimenti 194 4
From 1 Jan 2026, for equity interests in an investment entity that is a
legal arrangement, the role(s) by which reportable persons hold them. -/
def ruoloQuoteDovuto (data : Data) (entitaInvestimentoDispositivo : Bool) : Bool :=
  Data.le ⟨2026, 1, 1⟩ data && entitaInvestimentoDispositivo

/-- @fonte tu_adempimenti 194 5
For accounts existing at 31 Dec 2025, the information of cc. 3–4, unless
already in electronically searchable databases, is acquired by 31 Dec 2027.
Returns the deadline, if any. -/
def termineRuoliContiEsistenti (apertura : Data) (giaInDatabase : Bool) : Option Data :=
  if Data.le apertura ⟨2025, 12, 31⟩ && !giaInDatabase then some ⟨2027, 12, 31⟩ else none

/-- @fonte tu_adempimenti 194 6
@fonte tu_adempimenti 194 7
Start dates of the acquisition duties of cc. 1–2: 1 July 2014 for US
residents, US citizens and non-US passive NFEs controlled by US persons;
1 Jan 2016 for residents of other States and passive NFEs. -/
def decorrenzaObblighiAcquisizione (t : Titolare) : Option Data :=
  if t.residenteUSA || t.cittadinoUSA || (t.entitaNonFinanziariaPassiva && t.controllataDaUS) then
    some ⟨2014, 7, 1⟩
  else if !t.residenteItalia || t.entitaNonFinanziariaPassiva then some ⟨2016, 1, 1⟩
  else none

/-- Duties at opening apply once their start date has come. -/
def obbligoAcquisizioneVigente (apertura : Data) (t : Titolare) : Bool :=
  match decorrenzaObblighiAcquisizione t with
  | some d => Data.le d apertura
  | none => false

/-- @fonte tu_adempimenti 194 8
For accounts of c. 6 persons existing at 30 June 2014, the US TIN is
acquired by 31 Dec 2017. -/
def termineTinPreesistenti (apertura : Data) (t : Titolare) : Option Data :=
  if decorrenzaObblighiAcquisizione t == some ⟨2014, 7, 1⟩ && Data.le apertura ⟨2014, 6, 30⟩ then
    some ⟨2017, 12, 31⟩ else none

/-- @fonte tu_adempimenti 194 9
For accounts of c. 7 persons existing at 31 Dec 2015: tax code of the
State of residence (if issued) and, for natural persons including
controlling persons, birth place and date, by the terms fixed by the DM of
art. 193 c. 2 (a parameter). -/
def datiPreesistentiC7 (apertura : Data) (t : Titolare) (termineDM : Data) : Option (List Dato × Data) :=
  if decorrenzaObblighiAcquisizione t == some ⟨2016, 1, 1⟩ && Data.le apertura ⟨2015, 12, 31⟩ then
    some ((if t.codicePrevistoStatoResidenza then [Dato.codiceFiscaleEstero] else []) ++
      (if t.personaFisica || t.entitaNonFinanziariaPassiva then [Dato.luogoDataNascita] else []),
      termineDM)
  else none

/-- @fonte tu_adempimenti 194 10
Institutions keep a record of the annual aggregate of payments made from
1 Jan 2015 to each non-participating financial institution (art. 1(1)(r)
of the agreement). Input: (year, payee is non-participating, amount). -/
def aggregatoPagamentiNonPartecipanti (anno : Int) (pagamenti : List (Int × Bool × Euro)) : Euro :=
  if anno < 2015 then 0 else
  (pagamenti.filter (fun p => p.1 == anno && p.2.1)).foldl (fun s p => s + p.2.2) 0

/-- @fonte tu_adempimenti 194 11
Due diligence is carried out by applying the procedures of the agreements,
as the ministerial decrees of art. 193 c. 2 provide.
@parziale the procedures are in the agreements and decrees (input) -/
def adeguataVerificaConforme (proceduraAccordiDM : Bool) : Bool := proceduraAccordiDM

/-- @fonte tu_adempimenti 194 12
Records kept until 31 Dec of the eighth year after the year the report is
due, or the tenth in case of omitted report. -/
def termineConservazione (annoComunicazioneDovuta : Int) (omessa : Bool) : Data :=
  Data.fineAnno (annoComunicazioneDovuta + if omessa then 10 else 8)

theorem conservazione_2026 : termineConservazione 2026 false = ⟨2034, 12, 31⟩ := by decide

/-! ## Art. 195 — Scambio tra istituzioni del gruppo e terzi fornitori -/

/-- @fonte tu_adempimenti 195 1
Institutions «possono mettere a disposizione» of third-party service
providers or group institutions the documents needed for the duties of
artt. 193–194.
@fonte tu_adempimenti 195 2
Third-party providers keeping such documents may make them available to the
institutions. -/
def condivisioneAmmessa (destinatarioTerzoFornitoreOGruppo necessariaArt193_194 : Bool) : Bool :=
  destinatarioTerzoFornitoreOGruppo && necessariaArt193_194

/-! ## Art. 196 — Prelievo alla fonte -/

/-- @fonte tu_adempimenti 196 1
A qualified intermediary with primary US withholding responsibility (IRC
section 1441 agreement) withholds 30% on any US-source payment (art.
1(1)(ii)) to a non-participating financial institution. -/
def prelievoUSA (intermediarioQualificatoPrimario fonteUSA beneficiarioNonPartecipante : Bool)
    (pagamento : Euro) : Euro :=
  if intermediarioQualificatoPrimario && fonteUSA && beneficiarioNonPartecipante then
    pct pagamento 30 100 else 0

theorem prelievo_esempio : prelievoUSA true true true 100000 = 30000 := by decide

/-! ## Art. 197 -/

/-- @fonte tu_adempimenti 197 1
Other institutions paying US-source payments to a non-participating
institution pass the data needed for the art. 196 withholding to the
institution immediately preceding them in the chain. -/
def obbligoComunicazioneCatena (intermediarioQualificatoPrimario fonteUSA
    beneficiarioNonPartecipante : Bool) : Bool :=
  !intermediarioQualificatoPrimario && fonteUSA && beneficiarioNonPartecipante

/-! ## Art. 198 -/

/-- @fonte tu_adempimenti 198 1
«Resta ferma l'applicazione delle disposizioni previste dal decreto
legislativo 21 novembre 2007, n. 231»: anti-money-laundering duties apply
cumulatively with the fiscal ones. -/
def obblighiAntiriciclaggioApplicabili (obblighiFiscaliApplicabili : Bool) (obblighi231 : Bool) : Bool × Bool :=
  (obblighiFiscaliApplicabili, obblighi231)

/-! ## Art. 199 — Codice fiscale statunitense -/

/-- Steps for a pre-existing account without US TIN. -/
structure ProceduraTin where
  dataNascitaComunicata : Bool          -- a)
  richiesteAnnue : Nat                  -- b) requests in the year
  adeguataVerificaPrimaComunicazione : Bool  -- c)

/-- @fonte tu_adempimenti 199 1 a
@fonte tu_adempimenti 199 1 b
@fonte tu_adempimenti 199 1 c
From 1 Jan 2020, for accounts existing at 30 June 2014 of c. 6 persons
without US TIN: a) obtain and report the date of birth; b) request the TIN
«almeno una volta all'anno»; c) carry out specific due diligence before the
report. Returns whether the institution complied in a given year. -/
def adempiutoArt199 (anno : Int) (tinMancante : Bool) (p : ProceduraTin) : Bool :=
  anno < 2020 || !tinMancante ||
    (p.dataNascitaComunicata && p.richiesteAnnue ≥ 1 && p.adeguataVerificaPrimaComunicazione)

/-! ## Art. 200 — Country-by-country reporting -/

/-- A company in a multinational group. -/
structure SocietaGruppo where
  residenteArt82 : Bool
  obbligoConsolidato : Bool
  /-- consolidated group turnover of the preceding period, in cents -/
  fatturatoConsolidatoPrecedente : Euro
  /-- controlled by subjects other than natural persons -/
  controllataDaNonPersoneFisiche : Bool

/-- CbC turnover threshold: 750 million euro. -/
def sogliaCbC : Euro := 750000000 * 100

/-- @fonte tu_adempimenti 200 1
Resident parent companies (art. 82 TU redditi) with consolidated accounts,
group turnover in the preceding period of at least 750 million euro, and
not themselves controlled by non-natural persons, file CbC reports (terms
by DM); the Agenzia keeps them confidential at least as the Multilateral
Convention requires.
@parziale modalities and contents are delegated to the DM -/
def obbligoCbCControllante (s : SocietaGruppo) : Bool :=
  s.residenteArt82 && s.obbligoConsolidato && s.fatturatoConsolidatoPrecedente ≥ sogliaCbC &&
    !s.controllataDaNonPersoneFisiche

/-- Facts on the foreign parent for the secondary filing. -/
structure ControllanteEstera where
  obbligoConsolidato : Bool
  fatturatoConsolidatoPrecedente : Euro
  statoHaObbligoCbC : Bool
  accordoScambioConItalia : Bool
  statoInadempienteScambio : Bool

/-- @fonte tu_adempimenti 200 2
Resident controlled companies must file under the same conditions where the
parent's State has not introduced CbC, has no exchange agreement with Italy,
or is defaulting on exchange. -/
def obbligoCbCControllata (residente : Bool) (p : ControllanteEstera) : Bool :=
  residente && p.obbligoConsolidato && p.fatturatoConsolidatoPrecedente ≥ sogliaCbC &&
    (!p.statoHaObbligoCbC || !p.accordoScambioConItalia || p.statoInadempienteScambio)

/-!
@nonnormativo tu_adempimenti 193 2 delegation to MEF decrees of the technical rules for reporting
@nonnormativo tu_adempimenti 195 3 delegation to the decrees of art. 193 c. 2 of modalities and terms
@nonnormativo tu_adempimenti 196 2 delegation of technical rules to the decree of art. 193 c. 2
@nonnormativo tu_adempimenti 197 2 delegation of technical rules to the decree of art. 193 c. 2
-/

end LeanLeggi.Codice.Adempimenti.ParteB
