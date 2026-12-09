import LeanLeggi.Codice.ImposteRedditi.Art281_289
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 361–370
Bank windfall tax, transitional deduction schedules for credit losses,
IMU deductibility, super-depreciation 2026–2028, rent-controlled property,
società civili, eredità giacente, Campione d'Italia, references to abolished
taxes.

@nonnormativo tu_imposte_redditi 364 7 pure delegation to a ministerial decree («modalita' attuative»)
@nonnormativo tu_imposte_redditi 364 9 administrative: GSE manages procedures and the platform under an agreement with the Ministry
@nonnormativo tu_imposte_redditi 364 10 financial monitoring and corrective measures under L. 196/2009 art. 17
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteD
open LeanLeggi.Codice

/-! ## Art. 361 — Extraordinary tax on the interest margin (2023) -/

/-- @fonte tu_imposte_redditi 361 1
Extraordinary tax for 2023 «a carico delle banche di cui all'articolo 1»
TUB. -/
def soggettoImpostaStraordinaria (bancaArt1Tub : Bool) : Bool := bancaArt1Tub

/-- @fonte tu_imposte_redditi 361 2
40 % of the interest margin (item 30) of the year before the one in
progress at 1.1.2024 «che eccede per almeno il 10 per cento» that of the year
before the one in progress at 1.1.2022 (art. 10-bis L. 212/2000 stays).
Read as: base = margin 2023 − 110 % × margin 2021.
@fonte tu_imposte_redditi 361 3
Capped at 0.26 % of the total risk exposure amount (art. 92 par. 3–4 CRR)
at the end of the year before the one in progress at 1.1.2023. -/
def impostaStraordinariaBanche (margine2023 margine2021 esposizioneRischio2022 : Euro) : Euro :=
  let base := max 0 (margine2023 - pct margine2021 110 100)
  min (pct base 40 100) (pct esposizioneRischio2022 26 10000)

theorem banche_esempio : impostaStraordinariaBanche 1200 1000 1000000 = 40 := by decide

/-- @fonte tu_imposte_redditi 361 4
Paid by the sixth month after the close of the 2023 year; if the accounts
are approved by law after four months, by the month after approval; for
non-calendar years, if the deadline falls in 2023, in 2024 and by 31
January. Returns (year, month) by which to pay. -/
def scadenzaImpostaStraordinaria (chiusura : Data) (meseApprovazione : Option (Nat × Nat)) : Nat × Nat :=
  let base := match meseApprovazione with
    | some (y, m) => meseSuccessivo y m 1
    | none => meseSuccessivo chiusura.anno chiusura.mese 6
  if base.1 == 2023 then (2024, 1) else base

/-- @fonte tu_imposte_redditi 361 5
«non e' deducibile ai fini delle imposte sui redditi e dell'imposta
regionale sulle attivita' produttive».
@fonte tu_imposte_redditi 361 10
The extraordinary contribution is also non-deductible. -/
def deducibileStraordinaria : Bool := false

/-- @fonte tu_imposte_redditi 361 6
Instead of paying, the bank may allocate to a non-distributable CET1
reserve at least 2.5 × the tax (using prior profits, most recent first, then
other reserves if the year's profit is insufficient; art. 37 TUB legal
reserve allocations count). If the reserve is used for distributions, the
tax plus ECB deposit-rate interest from the c. 4 deadline is due within 30
days of the resolution.
@fonte tu_imposte_redditi 361 11
Not if the contribution of c. 8 was applied. Returns (exempt from payment,
amount due on distribution). -/
def riservaAlternativa (imposta riserva : Euro) (distribuita contributoApplicato : Bool)
    (tassoBcePermille giorni : Int) : Bool × Euro :=
  let esonero := riserva ≥ imposta * 5 / 2
  (esonero,
   if esonero && distribuita && !contributoApplicato then imposta + imposta * tassoBcePermille * giorni / (1000 * 365) else 0)

/-- @fonte tu_imposte_redditi 361 7
From the year beginning after 1.1.2028, distributions (incl. interim
dividends) are presumed to come first from the c. 6 reserve, except for the
part formed with art. 37 TUB reserve allocations. Part of a distribution
imputed to the reserve. -/
def distribuzioneImputataRiserva (inizioEsercizio : Data) (distribuzione riserva quotaArt37 : Euro) : Euro :=
  if Data.lt ⟨2028, 1, 1⟩ inizioEsercizio then min distribuzione (max 0 (riserva - quotaArt37)) else 0

/-- @fonte tu_imposte_redditi 361 8
Until the year in progress at 31.12.2028 the reserve may be subjected to an
extraordinary contribution, whatever its components.
@fonte tu_imposte_redditi 361 9
Rate: 27.5 % of the reserve at the end of the year in progress at 31.12.2025,
or 33 % of the reserve at the end of the following year. -/
def contributoStraordinario (anno : Nat) (riserva : Euro) : Option Euro :=
  if anno == 2025 then some (pct riserva 275 1000)
  else if anno == 2026 then some (pct riserva 33 100) else none

/-- @fonte tu_imposte_redditi 361 10
Liquidated in the income return of the period and paid by the balance
deadline of income taxes for that period. -/
def scadenzaContributo (scadenzaSaldo : Data) : Data := scadenzaSaldo

/-- @fonte tu_imposte_redditi 361 12
@fonte tu_imposte_redditi 361 13
Assessment, sanctions, collection and litigation follow the income-tax
rules. -/
def disciplinaProcedurale361 (regoleImposteRedditi : α) : α := regoleImposteRedditi

/-- @fonte tu_imposte_redditi 361 14
Banks «e' fatto divieto … di traslare gli oneri … sui costi dei servizi»;
the competition authority supervises. A pricing change is lawful only if
not a pass-through of the charge. -/
def traslazioneVietata (aumentoCostiPerTraslazione : Bool) : Bool := aumentoCostiPerTraslazione

/-! ## Art. 362 — Transitional deduction of credit write-downs -/

/-- Base schedule of cc. 2 and 4 in basis points of the stock, by calendar
year of the period: 2016 5 %, 2017 8 %, 2018 10 %, 2019–2024 12 %, 2025 5 %. -/
def pianoBase362 (y : Nat) : Int :=
  if y == 2016 then 500 else if y == 2017 then 800 else if y == 2018 then 1000
  else if 2019 ≤ y && y ≤ 2024 then 1200 else if y == 2025 then 500 else 0

/-- @fonte tu_imposte_redditi 362 1
For the period after the one in progress at 31.12.2014, write-downs and
losses of old art. 106 c. 3 TUIR (other than on sale) are deductible up to
75 %; the excess goes to c. 2.
@fonte tu_imposte_redditi 362 3
Same 75 % limit for IRAP (artt. 6 c. 1 c-bis), 7 c. 1 b-bis) D.Lgs.
446/1997), excess to c. 4. Returns (deductible now, excess). -/
def deduzione2015 (svalutazioni : Euro) : Euro × Euro :=
  let d := pct svalutazioni 75 100
  (d, svalutazioni - d)

/-- @fonte tu_imposte_redditi 362 2
@fonte tu_imposte_redditi 362 4
@fonte tu_imposte_redditi 362 5
@fonte tu_imposte_redditi 362 6
@fonte tu_imposte_redditi 362 7
@fonte tu_imposte_redditi 362 8
@fonte tu_imposte_redditi 362 9
@fonte tu_imposte_redditi 362 10
@fonte tu_imposte_redditi 362 11
@fonte tu_imposte_redditi 362 12
Deduction of the stock (c. 1 excess and pre-2015 write-downs for IRES, c. 2;
same for IRAP, c. 4) in year `y`, after all deferrals:
c. 5 the 2018 10 % → 53 % in 2022, 47 % in 2026;
c. 6 the 2019 12 % → 2022–2025 equally;
c. 7 the 2022 12 % → 2023–2026 equally;
c. 8 1 % of 2024 → 2027–2028 equally;
c. 9 3 % of 2026 → 2027–2028 equally;
c. 10 11 % of 2025 → 2026–2029 equally;
c. 11 4.70 % of 2026 → 2027–2029 equally;
c. 12 3.80 % of 2027 → 2028–2029 equally.
Computed in units of 1/30000 of the stock to keep thirds exact. -/
def deduzione362 (stock : Euro) (y : Nat) : Euro :=
  let b := fun (z : Nat) => 3 * pianoBase362 z  -- in 1/30000
  let quote : Int :=
    (if y == 2018 || y == 2019 || y == 2022 then 0 else b y)
    + (if y == 2022 then 3 * 530 else 0) + (if y == 2026 then 3 * 470 else 0)           -- c. 5
    + (if 2022 ≤ y && y ≤ 2025 then 3 * 300 else 0)                                    -- c. 6
    + (if 2023 ≤ y && y ≤ 2026 then 3 * 300 else 0)                                    -- c. 7
    - (if y == 2024 then 3 * 100 else 0) + (if y == 2027 || y == 2028 then 3 * 50 else 0) -- c. 8
    - (if y == 2026 then 3 * 300 else 0) + (if y == 2027 || y == 2028 then 3 * 150 else 0) -- c. 9
    - (if y == 2025 then 3 * 1100 else 0) + (if 2026 ≤ y && y ≤ 2029 then 3 * 275 else 0) -- c. 10
    - (if y == 2026 then 3 * 470 else 0) + (if 2027 ≤ y && y ≤ 2029 then 470 else 0)    -- c. 11
    - (if y == 2027 then 3 * 380 else 0) + (if y == 2028 || y == 2029 then 3 * 190 else 0) -- c. 12
  stock * quote / 30000

theorem svalutazioni_totale :
    ((List.range 14).map fun i => deduzione362 30000 (2016 + i)).foldl (· + ·) 0 = 30000 := by decide
theorem svalutazioni_2025_zero : deduzione362 30000 2025 = 0 := by decide

/-- @fonte tu_imposte_redditi 362 13
12.36 % of the art. 112 c. 5 deduction for the period in progress at
31.12.2027 is deferred in equal shares to 2028 and 2029.
@fonte tu_imposte_redditi 362 14
9.50 % of the art. 285 cc. 1–2 (IFRS 9) deduction for 2027 is deferred
likewise. Returns the adjustment to the deduction of year `y`. -/
def differimento362_13_14 (pctBp : Int) (stock : Euro) (y : Nat) : Euro :=
  let q := pct stock pctBp 10000
  if y == 2027 then -q else if y == 2028 || y == 2029 then q / 2 else 0

def deduzioneArt112c5Con362 (stock deduzioneOrdinaria : Euro) (y : Nat) : Euro :=
  deduzioneOrdinaria + differimento362_13_14 1236 stock y

def deduzioneIfrs9Con362 (ammontare : Euro) (p0 y : Nat) : Euro :=
  deduzioneIfrs9 ammontare p0 y + differimento362_13_14 950 ammontare y

/-- @fonte tu_imposte_redditi 362 15
Losses (art. 93) and ACE excess (art. 5 D.Lgs. 216/2023) may offset income
of a) 2026 only up to 35 % of the higher income due to cc. 10–11, art. 112
c. 7 and art. 285 c. 5; b) 2027 up to 42 % of the higher income due to cc.
12–14 — within the ordinary limits for the rest.
@parziale the ordinary art. 93 limits on the remaining income are taken as a parameter -/
def perditeUtilizzabili362 (y : Nat) (maggiorReddito perditeOrdinarieUtilizzabili : Euro) : Euro :=
  if y == 2026 then min perditeOrdinarieUtilizzabili (pct maggiorReddito 35 100)
  else if y == 2027 then min perditeOrdinarieUtilizzabili (pct maggiorReddito 42 100)
  else perditeOrdinarieUtilizzabili

/-- @fonte tu_imposte_redditi 362 16
For the national and worldwide consolidation, the group income of 2026 and
2027 is deemed formed first by that higher income, and c. 15 applies.
Part of the group income that is the higher income. -/
def quotaMaggiorRedditoConsolidato (redditoGlobale maggiorRedditoSomma : Euro) : Euro :=
  min redditoGlobale maggiorRedditoSomma

/-- Basis for the advance payment, c. 17. -/
inductive BaseAcconto362
  /-- a) 2026: prior-year tax recomputed applying cc. 15 a) and 16 -/
  | applicandoC15aEC16
  /-- b) 2027: prior-year tax as if cc. 2, 4, art. 112 c. 5, art. 285 cc. 1–2
  did not apply, applying cc. 12–14, 15 b) and 16 -/
  | senzaDeduzioniConC12a16
  /-- c) 2028 and 2029: ignoring the shares deferred by cc. 12–14 -/
  | senzaQuoteDifferite
  | ordinaria
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 362 17
Prior-year tax to use for the advance payments of the period in progress
at 31 December of `y`. -/
def baseAcconto362 (y : Nat) : BaseAcconto362 :=
  if y == 2026 then .applicandoC15aEC16
  else if y == 2027 then .senzaDeduzioniConC12a16
  else if y == 2028 || y == 2029 then .senzaQuoteDifferite else .ordinaria

/-! ## Art. 363 — IMU on business property -/

/-- Local property taxes covered. -/
inductive ImpostaImmobiliare | imu | imiBolzano | imisTrento | iliaFvg
  deriving DecidableEq, Repr

/-- Taxes for which the deduction is asked. -/
inductive ImpostaDeduzione | redditoImpresaOLavoroAutonomo | irap
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 363 1
IMU (and IMI, IMIS, ILIA) on instrumental property «e' deducibile ai fini
della determinazione del reddito di impresa e del reddito derivante
dall'esercizio di arti e professioni»; non-deductible for IRAP. -/
def imuDeducibile (_i : ImpostaImmobiliare) (strumentale : Bool) : ImpostaDeduzione → Bool
  | .redditoImpresaOLavoroAutonomo => strumentale
  | .irap => false

/-! ## Art. 364 — Super-depreciation 2026–2028 -/

/-- @fonte tu_imposte_redditi 364 1
Acquisition cost (for depreciation and lease instalments only) increased
by 180 % up to 2.5 million euro, 100 % from 2.5 to 10 million, 50 % from
10 to 20 million, for c. 3 investments made 1.1.2026–30.9.2028 in Italian
production sites. Returns the increase on the investment `costo` (by
bands). -/
def maggiorazioneCosto (costo : Euro) (data : Data) (strutturaInItalia : Bool) : Euro :=
  if !(strutturaInItalia && Data.le ⟨2026, 1, 1⟩ data && Data.le data ⟨2028, 9, 30⟩) then 0
  else
    let m := 100000000  -- 1 million euro in cents
    let f1 := min costo (5 * m / 2)
    let f2 := max 0 (min costo (10 * m) - 5 * m / 2)
    let f3 := max 0 (min costo (20 * m) - 10 * m)
    pct f1 180 100 + pct f2 100 100 + pct f3 50 100

theorem iper_3milioni : maggiorazioneCosto 300000000 ⟨2026, 6, 1⟩ true = 450000000 + 50000000 := by decide

/-- @fonte tu_imposte_redditi 364 2
Not for companies in voluntary liquidation, bankruptcy, compulsory
liquidation, concordato without continuity or other insolvency procedure
(or with one pending), nor those with D.Lgs. 231/2001 disqualification
sanctions; and subject to workplace safety and correct social-security
contribution payments. -/
def beneficio364Spettante (proceduraConcorsualeOLiquidazione sanzioniInterdittive231
    sicurezzaLavoroRispettata contributiVersati : Bool) : Bool :=
  !proceduraConcorsualeOLiquidazione && !sanzioniInterdittive231 && sicurezzaLavoroRispettata && contributiVersati

/-- Kinds of investment, c. 3. -/
inductive InvestimentoIper
  /-- a) new tangible/intangible goods of allegati E and F, interconnected -/
  | beniAllegatiEF (interconnesso : Bool)
  /-- b) new goods for renewable self-generation for self-consumption (also
  remote, art. 30 c. 1 a) 2) D.Lgs. 199/2021), including storage; for solar,
  only modules of art. 12 c. 1 b), c) DL 181/2023 -/
  | autoproduzioneRinnovabile (solare moduliArt12 : Bool)
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 364 3
Eligible investments. Membership of allegati E and F is an input here;
`Allegati.investimentoEFAmmesso` (AllegatoE.lean) computes it from the good. -/
def investimentoIperAmmesso : InvestimentoIper → Bool
  | .beniAllegatiEF i => i
  | .autoproduzioneRinnovabile solare moduli => !solare || moduli

/-- @fonte tu_imposte_redditi 364 4
Access requires sending communications and certifications through the GSE
platform on standard forms. -/
def accesso364 (comunicazioniGSE : Bool) : Bool := comunicazioniGSE

/-- @fonte tu_imposte_redditi 364 5
Cumulable with other national/EU aid on the same costs if not covering the
same cost shares and not exceeding the cost; the base is net of other grants;
not for investments under art. 1 c. 446 L. 207/2024. Returns the base. -/
def baseMaggiorazione (costo altreSovvenzioni : Euro) (agevolatoL207c446 : Bool) : Euro :=
  if agevolatoL207c446 then 0 else max 0 (costo - altreSovvenzioni)

/-- @fonte tu_imposte_redditi 364 6
On sale or transfer abroad during the benefit period, the remaining shares
continue if in the same period the asset is replaced by a new asset with
similar or better technology; if cheaper, up to the new cost. Returns the
residual increase still usable. -/
def quoteResidueDopoRealizzo (maggiorazioneResidua costoOriginario costoSostitutivo : Euro)
    (sostituitoNelloStessoPeriodo : Bool) : Euro :=
  if !sostituitoNelloStessoPeriodo then 0
  else if costoSostitutivo ≥ costoOriginario then maggiorazioneResidua
  else if costoOriginario = 0 then 0 else maggiorazioneResidua * costoSostitutivo / costoOriginario

/-- @fonte tu_imposte_redditi 364 8
The advance for the period in progress at 31.12.2026 is computed without
cc. 1–10. -/
def maggiorazioneNellAcconto (y : Nat) (maggiorazione : Euro) : Euro := if y == 2026 then 0 else maggiorazione

/-! ## Art. 365 — Rent-controlled land and buildings -/

/-- @fonte tu_imposte_redditi 365 1
Agricultural land let under a legal rent regime: if the rent is more than
one fifth below the cadastral income, the reddito dominicale equals the
rent. -/
def redditoDominicaleVincolato (renditaCatastale canone : Euro) : Euro :=
  if 5 * canone < 4 * renditaCatastale then canone else renditaCatastale

/-- @fonte tu_imposte_redditi 365 2
Buildings let under a legal rent regime: income = rent − 15 % (25 % in
Venice centre, Giudecca, Murano, Burano), notwithstanding art. 39. -/
def redditoFabbricatoVincolato (canone : Euro) (venezia : Bool) : Euro :=
  canone - pct canone (if venezia then 25 else 15) 100

/-! ## Art. 366 — Società civili -/

/-- @fonte tu_imposte_redditi 366 1
Società civili existing when the civil code entered into force are treated
as snc or società semplici depending on commercial object; those in the
form of SpA are taxed as SpA. -/
def equiparazioneSocietaCivile (formaSpa oggettoCommerciale : Bool) : TipoSoggetto :=
  if formaSpa then .societaDiCapitali else if oggettoCommerciale then .snc else .societaSemplice

/-! ## Art. 367 — Eredità giacente -/

/-- Regime used for the provisional determination. -/
inductive RegimeProvvisorio | irpef | ires
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 367 1
If the vacant inheritance lasts beyond the period of the opening, income is
determined provisionally under parte I titolo I (heir a natural person or
unknown) or titolo II capo IV (other heir); after acceptance it enters the
heir's income for each period, and art. 7 c. 3 income is provisionally
taxed separately at the first-bracket rate of art. 11.
@fonte tu_imposte_redditi 367 2
Also for conditional delation or delation to an unborn child. -/
def regimeEreditaGiacente (chiamatoPersonaFisicaONonNoto : Bool) : RegimeProvvisorio :=
  if chiamatoPersonaFisicaONonNoto then .irpef else .ires

def tassazioneProvvisoriaArt7c3 (reddito : Euro) (aliquotaPrimoScaglionePct : Int) : Euro :=
  pct reddito aliquotaPrimoScaglionePct 100

/-! ## Art. 368 — Campione d'Italia -/

/-- @fonte tu_imposte_redditi 368 7
The reduction percentage is set yearly by the Agency director (by 15
February, after Bank of Italy opinion), adjusted by the average exchange
movement, «non puo' comunque essere inferiore al 30 per cento». -/
def percentualeCampione (percentualeProvvedimento : Nat) : Nat := max 30 percentualeProvvedimento

/-- @fonte tu_imposte_redditi 368 1
Non-business income of individuals registered in Campione (and
self-employment income of professionals with offices there) produced in CHF
there or in Switzerland is converted at the art. 9 c. 2 rate reduced by
30 % (the c. 7 percentage).
@fonte tu_imposte_redditi 368 2
Same for business income in CHF of enterprises registered in Como with seat
or unit in Campione; separate accounts if active also outside; mixed costs
by revenue ratio. -/
def redditoChfInEuro (importoChf : Int) (cambio : Rapporto) (percentuale : Nat) : Euro :=
  let euro := cambio.applica importoChf
  euro - pct euro (percentualeCampione percentuale) 100

/-- @fonte tu_imposte_redditi 368 2
Mixed costs count for Campione income «per la parte … che corrisponde al
rapporto» between Campione revenues and total revenues. -/
def costiPromiscuiCampione (costi ricaviCampione ricaviTotali : Euro) : Euro :=
  if ricaviTotali = 0 then 0 else costi * ricaviCampione / ricaviTotali

/-- @fonte tu_imposte_redditi 368 3
They pay their tax in euro. -/
def valutaPagamentoCampione : String := "EUR"

/-- @fonte tu_imposte_redditi 368 4
Also deemed registered: individuals with tax domicile there, former
residents, registered in Campione's AIRE and resident in Ticino. -/
def iscrittoCampione (anagrafe domicilioFiscale giaResidente aire residenteTicino : Bool) : Bool :=
  anagrafe || (domicilioFiscale && giaResidente && aire && residenteTicino)

/-- @fonte tu_imposte_redditi 368 5
Income produced in euro enters net of the same percentage reduction, with
a minimum reduction of 26,000 euro (business income in euro as c. 2). -/
def redditoEuroCampione (reddito : Euro) (percentuale : Nat) : Euro :=
  max 0 (reddito - max 2600000 (pct reddito (percentualeCampione percentuale) 100))

/-- @fonte tu_imposte_redditi 368 6
The reliefs apply within the EU de minimis regulations (2023/2831,
1408/2013, 717/2014). -/
def agevolazioneCampioneEntroDeMinimis (aiutiDeMinimisNelTriennio massimale beneficio : Euro) : Bool :=
  aiutiDeMinimisNelTriennio + beneficio ≤ massimale

/-! ## Art. 369 — References to abolished taxes -/

/-- @fonte tu_imposte_redditi 369 1
References to income subject to taxes abolished on 1.1.1974 mean the net
income of the corresponding IRPEF category. -/
def redditoRiferimentoImposteAbolite (redditoNettoCategoriaIrpef : Euro) : Euro := redditoNettoCategoriaIrpef

/-- Income for the art. 369 tests: IRPEF total net income + exempt income
(other than art. 34 cc. 1–3 DPR 601/1973) + income subject to final
withholding. -/
def redditoTest369 (complessivoNetto esenti ritenutaTitoloImposta : Euro) : Euro :=
  complessivoNetto + esenti + ritenutaTitoloImposta

/-- @fonte tu_imposte_redditi 369 2
Non-liability to the imposta complementare: test income ≤ 495.80 euro, +
185.92 euro per employment income (artt. 51, 52 c. 1 a), b)). -/
def nonAssoggettabileComplementare (test : Euro) (redditiLavoroDipendente : Nat) : Bool :=
  test ≤ 49580 + 18592 * redditiLavoroDipendente

/-- @fonte tu_imposte_redditi 369 3
Total net income for the complementare not above an amount set by law: test
income ≤ that amount (+ 185.92 per employment income). -/
def entroLimiteComplementare (test limite : Euro) (redditiLavoroDipendente : Nat) : Bool :=
  test ≤ limite + 18592 * redditiLavoroDipendente

/-- @fonte tu_imposte_redditi 369 4
Taxable complementare on the roll: test income ≤ amount + 123.95 for the
taxpayer + 51.65 per dependant at 31 December + 185.92 per employment
income. -/
def entroImponibileComplementareRuolo (test limite : Euro) (familiariACarico redditiLavoroDipendente : Nat) : Bool :=
  test ≤ limite + 12395 + 5165 * familiariACarico + 18592 * redditiLavoroDipendente

/-- @fonte tu_imposte_redditi 369 5
The complementare exempt quota (or a multiple) = 123.95 euro (or the
multiple). -/
def quotaEsenteComplementare (multiplo : Nat) : Euro := 12395 * multiplo

/-- Ricchezza mobile categories. -/
inductive CategoriaRM | b | c1 | c2
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 369 6
Ricchezza mobile categories B and C/1 = net self-employment and business
income − 185.92 (for art. 5 entities, the share of the entity's income −
185.92); C/2 = employment income − 433.82. -/
def redditoRicchezzaMobile (c : CategoriaRM) (reddito : Euro) : Euro :=
  match c with
  | .b | .c1 => reddito - 18592
  | .c2 => reddito - 43382

/-- @fonte tu_imposte_redditi 369 7
Not on the ricchezza mobile rolls: no business or self-employment income over
185.92 euro, nor income from loans or redditi diversi. -/
def nonIscrittoRicchezzaMobile (impresaOAutonomo : Euro) (mutuiODiversi : Bool) : Bool :=
  impresaOAutonomo ≤ 18592 && !mutuiODiversi

/-- @fonte tu_imposte_redditi 369 8
Benefits consisting of sums that are IRPEF income are ignored when
checking the limits for granting them. -/
def redditoPerVerificaBeneficio (reddito sommeDalBeneficio : Euro) : Euro := reddito - sommeDalBeneficio

/-- @fonte tu_imposte_redditi 369 9
Requests for certificates must declare withholding-tax income and exempt
income (other than art. 34 cc. 1–3 DPR 601/1973).
@fonte tu_imposte_redditi 369 10
Certificates may be issued on a declaration to an official (DPR 445/2000);
the fees of TU tributi minori all. 5 tab. A tit. I n. 1 are always due.
@fonte tu_imposte_redditi 369 11
Same for certificates on filed returns and the resulting income. -/
def certificatoRilasciabile (dichiaraRedditiRitenutaEdEsenti dirittiPagati : Bool) : Bool :=
  dichiaraRedditiRitenutaEdEsenti && dirittiPagati

/-! ## Art. 370 — Tax reliefs -/

/-- @fonte tu_imposte_redditi 370 1
«Restano ferme le agevolazioni tributarie previste dal decreto del
Presidente della Repubblica 29 settembre 1973, n. 601, e da leggi
speciali.» Reliefs under those acts still apply alongside this code. -/
def agevolazioneSpeciale (previstaDaDpr601OLeggeSpeciale : Bool) : Bool := previstaDaDpr601OLeggeSpeciale

end LeanLeggi.Codice.ImposteRedditi.ParteD
