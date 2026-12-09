import LeanLeggi.Codice.ImposteRedditi.Art308_321
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 322–326
Pillar Two: qualifying income or loss (reddito o perdita rilevante),
international shipping, permanent establishments, flow-through entities.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteD
open LeanLeggi.Codice

/-! ## Art. 322 — Computation procedure -/

/-- @fonte tu_imposte_redditi 322 1
«Il reddito o perdita rilevante … si determina apportando all'utile o
perdita contabile netta dell'esercizio le variazioni in aumento o in
diminuzione» of artt. 323–326; the net accounting result is per the UPE's
consolidated standards, before intragroup eliminations. -/
def redditoRilevante (utileContabileNetto variazioniAumento variazioniDiminuzione : Euro) : Euro :=
  utileContabileNetto + variazioniAumento - variazioniDiminuzione

/-- @fonte tu_imposte_redditi 322 2
Other accepted/authorized standards may be used, if not reasonably
possible to use the UPE's, provided a) the accounts are actually drawn
under them, b) they are reliable, c) permanent differences do not exceed
1 million euro in aggregate; otherwise the transactions causing them must be
recomputed under the UPE's standards. Returns (other standards admitted,
transactions must be recomputed). -/
def principiAlternativi (nonPossibilePrincipiCapogruppo bilancioRedattoConAltri affidabile : Bool)
    (differenzePermanenti : Euro) : Bool × Bool :=
  let ammessi := nonPossibilePrincipiCapogruppo && bilancioRedattoConAltri && affidabile
  (ammessi, ammessi && differenzePermanenti > 100000000)

/-- @fonte tu_imposte_redditi 322 3
A UPE not using accepted standards (allegato B n. 3 c)) «e' tenuta a
rimuovere le distorsioni competitive rilevanti».
@fonte tu_imposte_redditi 322 5
If a standard causes a material competitive distortion, the facts «devono
essere rilevati in conformita' ai principi contabili internazionali». -/
def principioDaApplicare (distorsioneCompetitivaRilevante : Bool) (principioUsato principiIfrs : α) : α :=
  if distorsioneCompetitivaRilevante then principiIfrs else principioUsato

/-- Accounting basis for the deemed consolidated statement. -/
inductive BaseConsolidato | effettivo | ipoteticoConforme | ipoteticoAutorizzatoSenzaDistorsioni
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 322 4
Without consolidated accounts under allegato B n. 3 a)–c), the deemed
consolidated statement is the one the UPE would draw under accepted or
authorized standards, the latter only with distortions removed. -/
def baseConsolidato (redigeConsolidatoABC usaConformi : Bool) : BaseConsolidato :=
  if redigeConsolidatoABC then .effettivo
  else if usaConformi then .ipoteticoConforme else .ipoteticoAutorizzatoSenzaDistorsioni

/-! ## Art. 323 — Adjustments -/

/-- c. 1 a): components of the net tax expense. -/
structure OnereFiscale where
  imposteRilevantiContabilizzate : Euro      -- 1)
  impostaAnticipataPerdite : Euro             -- 2)
  imposteMinimeNazionali : Euro               -- 3)
  impostePillar2 : Euro                       -- 4)
  imposteAccreditabiliNonRilevanti : Euro     -- 5)

/-- @fonte tu_imposte_redditi 323 1 a
«onere fiscale netto»: algebraic sum of items 1)–5). -/
def onereFiscaleNetto (o : OnereFiscale) : Euro :=
  o.imposteRilevantiContabilizzate + o.impostaAnticipataPerdite + o.imposteMinimeNazionali
  + o.impostePillar2 + o.imposteAccreditabiliNonRilevanti

/-- An equity interest for c. 1 b), c). -/
structure Partecipazione where
  /-- percent of profits, capital, reserves or votes held by the group -/
  quotaGruppoPct : Nat
  /-- months of economic ownership by the recipient at the distribution date -/
  mesiProprieta : Nat
  /-- investment entity or insurance investment entity under the art. 350 option -/
  entitaInvestimentoArt350 : Bool

/-- «partecipazione di portafoglio»: below 10 %. -/
def portafoglio (p : Partecipazione) : Bool := p.quotaGruppoPct < 10

/-- @fonte tu_imposte_redditi 323 1 b
«dividendo escluso»: dividends on any interest other than a portfolio
interest held for less than one year, or an interest in an investment entity
under the art. 350 option. -/
def dividendoEscluso (p : Partecipazione) : Bool :=
  !(portafoglio p && p.mesiProprieta < 12) && !p.entitaInvestimentoArt350

/-- Kind of equity gain or loss for c. 1 c). -/
inductive TipoUtilePartecipazione | fairValue | patrimonioNetto | alienazione
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 323 1 c
«plusvalenze o minusvalenze escluse su partecipazioni»: fair-value changes
and disposals of non-portfolio interests; equity-method results. -/
def plusvalenzaEsclusa (t : TipoUtilePartecipazione) (p : Partecipazione) : Bool :=
  match t with
  | .patrimonioNetto => true
  | .fairValue | .alienazione => !portafoglio p

/-- @fonte tu_imposte_redditi 323 1 d
«utile o perdita netta imponibile da rivalutazione»: net revaluation on
property, plant and equipment, ± related covered taxes, under a standard
that 1) adjusts to fair value periodically, 2) records changes in OCI, 3)
never recycles them to P&L. Returns the amount, or 0 if the standard does
not meet 1)–3). -/
def rivalutazioneImponibile (aggiustamentiFairValue inOCI senzaRiciclo : Bool) (valoreNetto imposteRelative : Euro) : Euro :=
  if aggiustamentiFairValue && inOCI && senzaRiciclo then valoreNetto + imposteRelative else 0

/-- Currencies of an FX gain/loss (c. 1 e)). -/
inductive CoppiaValute
  | contabileFiscale    -- fluctuations between accounting and tax functional currencies
  | terzaContabile      -- between a third currency and the accounting functional currency
  | terzaFiscale        -- between a third currency and the tax functional currency
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 323 1 e
«utili o perdite asimmetrici su cambi esteri» for an entity whose tax
functional currency differs from its accounting one: 1) in taxable income
only, contabile/fiscale; 2) in accounts only, contabile/fiscale; 3) in
accounts only, terza/contabile; 4) any terza/fiscale. -/
def cambioAsimmetrico (valuteDiverse nelReddito nelContabile : Bool) (c : CoppiaValute) : Bool :=
  valuteDiverse && match c with
    | .contabileFiscale => (nelReddito && !nelContabile) || (nelContabile && !nelReddito)
    | .terzaContabile => nelContabile && !nelReddito
    | .terzaFiscale => true

/-- @fonte tu_imposte_redditi 323 1 f
«oneri illeciti e sanzioni non deducibili»: illegal costs of any amount, or
penalties of at least 50,000 euro (or equivalent). -/
def onereIllecitoOSanzione (illecito sanzione : Bool) (importo : Euro) : Bool :=
  illecito || (sanzione && importo ≥ 5000000)

/-- @fonte tu_imposte_redditi 323 1 g
«errori relativi a esercizi precedenti e cambiamenti di principi
contabili»: opening equity changes due to 1) correction of a prior-year
error affecting includible items (subject to art. 332 when covered taxes
fall materially) or 2) changes in accounting principles or policies
affecting the income. -/
def erroreOCambiamento (correzioneErroreRilevante cambiamentoPrincipi : Bool) : Bool :=
  correzioneErroreRilevante || cambiamentoPrincipi

/-- @fonte tu_imposte_redditi 323 1 h
«oneri pensionistici maturati»: accrued pension expense minus contributions
actually paid to a pension fund in the year. -/
def oneriPensionisticiMaturati (competenza versati : Euro) : Euro := competenza - versati

/-- Adjustment items of c. 2 a)–i) (signed as they appear in the accounts:
gains positive, losses negative; expenses positive). -/
structure Variazioni323 where
  onereFiscaleNetto : Euro             -- a) expense
  dividendiEsclusi : Euro              -- b) income
  plusMinusPartecipazioni : Euro       -- c) net gain (+) / loss (−)
  rivalutazione : Euro                 -- d) net gain (+) / loss (−), recorded in OCI
  plusMinusArt342 : Euro               -- e) net gain (+) / loss (−) excluded by art. 342
  cambiAsimmetrici : Euro              -- f) net amount to remove (+ gain in accounts / − gain in tax base)
  oneriIlleciti : Euro                 -- g) expense
  erroriECambiamenti : Euro            -- h) equity increase (+) / decrease (−)
  oneriPensionistici : Euro            -- i) accrued − paid

/-- @fonte tu_imposte_redditi 323 2
Qualifying income = net accounting result «rettificato per tener conto»
of a)–i): add back taxes, illegal costs, penalties and accrued pensions;
remove excluded dividends, excluded equity gains/losses, art. 342 gains;
include revaluation and error/change items; remove asymmetric FX.
@parziale the text does not state the direction of each adjustment; signs follow the definitions of c. 1 and OECD GloBE art. 3.2.1 -/
def redditoRettificato323 (utileContabile : Euro) (v : Variazioni323) : Euro :=
  utileContabile + v.onereFiscaleNetto - v.dividendiEsclusi - v.plusMinusPartecipazioni
  + v.rivalutazione - v.plusMinusArt342 - v.cambiAsimmetrici + v.oneriIlleciti
  + v.erroriECambiamenti + v.oneriPensionistici

/-- @fonte tu_imposte_redditi 323 3
Election: the tax value of share-based payment expense replaces the book
value, for all entities of the country and five years. On revocation, for
unpaid awards, the excess of tax value used over book value is added back.
Returns (expense used, recapture on revocation). -/
def pagamentiAzioni (opzione revocaNellEsercizio : Bool) (valoreContabile valoreFiscale
    fiscaleCumulatoNonPagati contabileCumulatoNonPagati : Euro) : Euro × Euro :=
  (if opzione then valoreFiscale else valoreContabile,
   if revocaNellEsercizio then max 0 (fiscaleCumulatoNonPagati - contabileCumulatoNonPagati) else 0)

/-- @fonte tu_imposte_redditi 323 3
The share-based payment election runs five years from the first. -/
def opzionePagamentiAzioniVincolante (annoOpzione y : Nat) : Bool := annoOpzione ≤ y && y < annoOpzione + 5

/-- @fonte tu_imposte_redditi 323 4
Unexercised awards: the book expense that reduced the income is added back
in the year the right lapses; in the year of the c. 3 election, for unpaid
awards, the excess of book over tax value previously deducted is added. -/
def ripresaPagamentiAzioni (dirittoEstinto : Bool) (oneriDedottiPrecedenti : Euro)
    (annoOpzione : Bool) (contabileCumulato fiscaleIpotetico : Euro) : Euro :=
  (if dirittoEstinto then oneriDedottiPrecedenti else 0)
  + (if annoOpzione then max 0 (contabileCumulato - fiscaleIpotetico) else 0)

/-- @fonte tu_imposte_redditi 323 5
Cross-border intragroup transactions are recorded symmetrically at arm's
length; if not, the income is adjusted; a loss on a transfer of an asset
between entities in the same country, if included, is recomputed at arm's
length. Adjustment to the income. -/
def rettificaLiberaConcorrenza (stessoPaese perditaTrasferimento : Bool) (registrato liberaConcorrenza : Euro) : Euro :=
  if !stessoPaese || perditaTrasferimento then liberaConcorrenza - registrato else 0

/-- Tax credit kinds (allegato B nn. 2, 7, 8, 9, 10). -/
inductive TipoCredito
  | rimborsabileQualificato | negoziabile | nonNegoziabile | rimborsabileNonQualificato | altro
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 323 6
QRTCs: nominal value in income in the year the right accrues; MTTCs:
nominal value in income for the originator; credits for acquiring an asset
follow the accounting (cost reduction or deferred income); non-qualified
refundable, non-marketable and other credits are not income (save art. 328
c. 3 f)). Income amount in the accrual year for the original holder (transfers and
expiry below). -/
def creditoNelReddito (t : TipoCredito) (legatoAImmobilizzazione : Bool) (nominale quotaContabileEsercizio : Euro) : Euro :=
  match t with
  | .rimborsabileQualificato | .negoziabile => if legatoAImmobilizzazione then quotaContabileEsercizio else nominale
  | _ => 0

/-- @fonte tu_imposte_redditi 323 6
Transfer of a marketable credit by the originator: within 15 months of the
end of the grant year the price replaces the nominal value in the grant
year; later, the difference between residual nominal value and price enters
in the year of transfer; for asset-related credits the difference is spread
over the asset's remaining useful life. Returns (adjustment of this year,
whether it goes back to the grant year). -/
def creditoNegoziabileCessione (mesiDallaFineEsercizio : Nat) (legatoAImmobilizzazione : Bool)
    (nominaleResiduo prezzo : Euro) (anniVitaResidua : Nat) : Euro × Bool :=
  let diff := prezzo - nominaleResiduo
  if legatoAImmobilizzazione then (if anniVitaResidua = 0 then diff else diff / anniVitaResidua, false)
  else (diff, mesiDallaFineEsercizio ≤ 15)

/-- @fonte tu_imposte_redditi 323 6
Purchaser of a marketable credit: income = (nominal − purchase price) in
proportion to the credit used against covered taxes. -/
def creditoNegoziabileAcquirente (nominale prezzoAcquisto utilizzato : Euro) : Euro :=
  if nominale = 0 then 0 else (nominale - prezzoAcquisto) * utilizzato / nominale

/-- @fonte tu_imposte_redditi 323 6
Purchaser selling a marketable credit: «la differenza tra il prezzo di
vendita e il valore nominale residuo del credito ridotto della quota di utile
… che non ha concorso» earlier. -/
def creditoNegoziabileRivendita (prezzoVendita nominaleResiduo utileNonConcorso : Euro) : Euro :=
  prezzoVendita - (nominaleResiduo - utileNonConcorso)

/-- @fonte tu_imposte_redditi 323 6
Expiry unused: for asset-related credits the unused value enters (as a
loss) in the year of expiry; for others the nominal value reduced by the
purchase gain not yet included. -/
def creditoNegoziabileScaduto (legatoAImmobilizzazione : Bool) (valoreNonUtilizzato utileNonConcorso : Euro) : Euro :=
  if legatoAImmobilizzazione then -valoreNonUtilizzato else -(valoreNonUtilizzato - utileNonConcorso)

/-- @fonte tu_imposte_redditi 323 7
Election (realization principle): fair-value and impairment changes in the
consolidated accounts are excluded and the gain or loss counts only on
realization; opening value = book value at the later of acquisition and the
first day of the election year. Returns the item counted this year. -/
def criterioRealizzo (opzione realizzo : Bool) (variazioneFairValue plusvalenzaRealizzo : Euro) : Euro :=
  if opzione then (if realizzo then plusvalenzaRealizzo else 0) else variazioneFairValue

/-- @fonte tu_imposte_redditi 323 8
The c. 7 election covers all entities of the country, unless limited to
tangible assets or to investment entities; on revocation the difference at
the start of the year between fair value and the residual c. 7 value enters
the income. -/
def revocaCriterioRealizzo (fairValueInizio valoreResiduoC7 : Euro) : Euro := fairValueInizio - valoreResiduoC7

/-- @fonte tu_imposte_redditi 323 10
The country's net real-estate gain is first offset against the net losses
of each of the four preceding years, «a partire dall'esercizio piu'
risalente». Input: net losses of years −4…−1 (positive numbers, oldest
first). Returns (residual gain, offset per year). -/
def compensaPlusvalenzaImmobili (plusvalenzaNetta : Euro) (minusvalenzePrecedenti : List Euro) : Euro × List Euro :=
  minusvalenzePrecedenti.foldl (fun (res, acc) m =>
    let c := min res (max 0 m)
    (res - c, acc ++ [c])) (plusvalenzaNetta, [])

/-- @fonte tu_imposte_redditi 323 11
The residual gain is spread evenly over the five years (election year and
four preceding), each share split among entities in proportion to their net
gain in the election year (if none of them existed in a year, evenly among
the group entities then located there).
@fonte tu_imposte_redditi 323 9
Election (art. 352 c. 2) for all entities of a country, not for intragroup
sales: net gain on Italian-country real estate spread over five years with
ETR and top-up recomputed (art. 336 c. 1). Share for one year. -/
def quotaAnnualePlusvalenzaImmobili (residuo plusvalenzaImpresa plusvalenzaComplessiva : Euro) : Euro :=
  if plusvalenzaComplessiva = 0 then 0 else residuo / 5 * plusvalenzaImpresa / plusvalenzaComplessiva

theorem immobili_compensazione : compensaPlusvalenzaImmobili 100 [30, 0, 50, 40] = (0, [30, 0, 50, 20]) := by decide

/-- @fonte tu_imposte_redditi 323 12
Covered taxes on the net real-estate gains or losses of the election year
«sono escluse dal calcolo delle imposte rilevanti rettificate». -/
def imposteRettificateSenzaImmobili (imposte imposteSuPlusvalenzeImmobili : Euro) (opzione : Bool) : Euro :=
  if opzione then imposte - imposteSuPlusvalenzeImmobili else imposte

/-- @fonte tu_imposte_redditi 323 13
Election: equity gains and losses of c. 2 c) are included, with their
taxes under art. 328 c. 4 second period. -/
def includePlusvalenzePartecipazioni (opzione : Bool) (plusMinus : Euro) : Euro :=
  if opzione then plusMinus else 0

/-- @fonte tu_imposte_redditi 323 14
Costs of an intragroup financing arrangement do not count for the borrower
if a) it is (or would be without them) in a low-tax country, b) they are
expected to be included without raising the lender's taxable income, and c)
the lender is in a country that is not (or would not be) low-tax. -/
def costoFinanziamentoEscluso (finanziataBassaImposizione asimmetriaAttesa finanziatoreNonBassa : Bool) : Bool :=
  finanziataBassaImposizione && asimmetriaAttesa && finanziatoreNonBassa

/-- @fonte tu_imposte_redditi 323 15
Election by the UPE for consolidated treatment of entities in a domestic
tax group: all intragroup items between them are eliminated (with
adjustments on entry and exit to avoid double (non-)inclusion). -/
def componenteInfragruppoRilevante (opzione entrambiNelRegimeDiGruppo : Bool) : Bool :=
  !(opzione && entrambiNelRegimeDiGruppo)

/-- @fonte tu_imposte_redditi 323 16
An insurer excludes amounts charged to policyholders for taxes on their
returns; policyholder returns credited or debited count only if they
entered the accounting result. -/
def assicurazione323 (utile addebitoImposteAssicurati : Euro) : Euro := utile - addebitoImposteAssicurati

/-- Second period of 323 c. 16: policyholder results count only if they
entered the insurer's accounting result. -/
def rendimentoAssicuratiRilevante (nelRisultatoContabile : Bool) : Bool := nelRisultatoContabile

/-- @fonte tu_imposte_redditi 323 17
Distributions on AT1 / RT1 instruments recorded in equity: paid ones are a
cost, received ones income. -/
def at1Rilevante (distribuzioniPagate distribuzioniRicevute : Euro) : Euro :=
  distribuzioniRicevute - distribuzioniPagate

/-- @fonte tu_imposte_redditi 323 18
Prior-year errors and changes (c. 2 h)) count in the current year when they
raise covered taxes, or lower them if the art. 332 election was made; other
decreases count in that prior year. Returns true if they go to the current
year. -/
def erroreNellEsercizioCorrente (aumentoImposte opzioneArt332 : Bool) : Bool :=
  aumentoImposte || opzioneArt332

/-- @fonte tu_imposte_redditi 323 19
Further adjustments of capi VI and VII of the title are also applied. -/
def redditoConCapiVIeVII (reddito rettificheCapiVIeVII : Euro) : Euro := reddito + rettificheCapiVIeVII

/-! ## Art. 324 — International shipping -/

/-- @fonte tu_imposte_redditi 324 4
Direct costs go to the activity they belong to; indirect costs in the ratio
of the activity's revenues to total revenues. -/
def costiAttivita (costiDiretti costiIndiretti ricaviAttivita ricaviTotali : Euro) : Euro :=
  costiDiretti + (if ricaviTotali = 0 then 0 else costiIndiretti * ricaviAttivita / ricaviTotali)

/-- @fonte tu_imposte_redditi 324 1
Shipping and ancillary income are excluded if the place of effective
management (where strategic or commercial decisions on the ships are taken)
is in the country of location.
@fonte tu_imposte_redditi 324 2
A negative combined result is also excluded.
@fonte tu_imposte_redditi 324 3
Ancillary income above 50 % of the country's shipping income is included.
@fonte tu_imposte_redditi 324 5
Costs attributed under c. 4 do not count. Returns the amount that stays in
the qualifying income. -/
def trasportoMarittimoIncluso (direzioneEffettivaNelPaese : Bool) (utileTrasporto utileAccessorio
    utileTrasportoPaese utileAccessorioPaese : Euro) : Euro :=
  if !direzioneEffettivaNelPaese then utileTrasporto + utileAccessorio
  else if utileTrasporto + utileAccessorio < 0 then 0
  else
    let eccedenzaPaese := max 0 (utileAccessorioPaese - utileTrasportoPaese / 2)
    if utileAccessorioPaese = 0 then 0 else eccedenzaPaese * utileAccessorio / utileAccessorioPaese

theorem marittimo_eccedenza : trasportoMarittimoIncluso true 100 70 100 70 = 20 := by decide

/-! ## Art. 325 — Permanent establishments -/

/-- @fonte tu_imposte_redditi 325 1
A PE of n. 52 a)–c) uses its separate accounts under accepted (or
authorized, distortions removed) standards; failing them, what it would
have recorded under the UPE's standards. -/
def utilePE (rendicontoSezionale : Option Euro) (utileIpoteticoPrincipiCapogruppo : Euro) : Euro :=
  rendicontoSezionale.getD utileIpoteticoPrincipiCapogruppo

/-- @fonte tu_imposte_redditi 325 2
For n. 52 a)–b) PEs the result is adjusted to the items attributable under
the treaty (or domestic law), regardless of taxable amounts; for c) under
art. 7 of the OECD Model.
@fonte tu_imposte_redditi 325 3
For n. 52 d) PEs: only income exempt in the main entity's country and
attributable to activities abroad, and expenses not deducted there. -/
def utilePERettificato (t : TipoStabileOrganizzazione) (attribuibili : Euro)
    (componentiEsenti costiNonDedotti : Euro) : Euro :=
  match t with
  | .esente => componentiEsenti - costiNonDedotti
  | _ => attribuibili

/-- @fonte tu_imposte_redditi 325 4
The PE's result does not count for the main entity, except
@fonte tu_imposte_redditi 325 5
a PE loss is a cost of the main entity to the extent its country treats it
as deductible and it is not offset by income taxable in both countries;
later PE income up to that loss goes to the main entity. Returns (to the
main entity, to the PE). -/
def ripartizionePE (utilePE perditaDeducibileNonCompensata perditeRecuperabili : Euro) : Euro × Euro :=
  if utilePE < 0 then
    let alla := min (-utilePE) (max 0 perditaDeducibileNonCompensata)
    (-alla, utilePE + alla)
  else
    let recupero := min utilePE (max 0 perditeRecuperabili)
    (recupero, utilePE - recupero)

/-! ## Art. 326 — Flow-through entities -/

/-- @fonte tu_imposte_redditi 326 1
The result of a flow-through entity is reduced by the share of non-group
owners (directly or through other transparent entities), except when the
entity is the UPE or is held (directly or through transparent entities) by
a UPE that is a flow-through entity. -/
def utileDopoTerzi (utile : Euro) (quotaTerzi : Rapporto) (capogruppoODetenutaDaCapogruppo : Bool) : Euro :=
  if capogruppoODetenutaDaCapogruppo then utile else utile - quotaTerzi.applica utile

/-- @fonte tu_imposte_redditi 326 2
It is reduced by the portion allocated to other entities. -/
def utileDopoImputazioni (utile imputatoAdAltre : Euro) : Euro := utile - imputatoAdAltre

/-- Allocation of the residual result. -/
inductive DestinazioneTrasparente | stabileOrganizzazione | proprietari | entitaStessa
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 326 3
Business through a PE: the residual goes to the PE (art. 325).
@fonte tu_imposte_redditi 326 4
Otherwise, if not the UPE, to the owners in proportion to profit shares,
rescaled to the part left after c. 1.
@fonte tu_imposte_redditi 326 5
A fiscally transparent UPE or a reverse hybrid keeps the residual.
@fonte tu_imposte_redditi 326 6
cc. 3–5 apply separately for each interest. -/
def destinazioneTrasparente (tramitePE capogruppoTrasparenteOIbridaInversa : Bool) : DestinazioneTrasparente :=
  if tramitePE then .stabileOrganizzazione
  else if capogruppoTrasparenteOIbridaInversa then .entitaStessa else .proprietari

/-- @fonte tu_imposte_redditi 326 4
Share of an owner: its profit share over the shares of the owners that
receive an allocation (rescaled to one). -/
def quotaProprietario (residuo : Euro) (quotaUtiliProprietario sommaQuoteProprietariGruppo : Int) : Euro :=
  if sommaQuoteProprietariGruppo = 0 then 0 else residuo * quotaUtiliProprietario / sommaQuoteProprietariGruppo

end LeanLeggi.Codice.ImposteRedditi.ParteD
