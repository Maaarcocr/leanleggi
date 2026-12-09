import LeanLeggi.Codice.ImposteRedditi.Art333_339bis
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 340–347
Pillar Two: mergers and demergers of groups, changes in perimeter,
transfers of assets, joint ventures, multi-parented groups, flow-through
UPE, deductible-dividend regimes, distribution tax regimes.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteD
open LeanLeggi.Codice

/-! ## Art. 340 — Revenue threshold on mergers and demergers -/

/-- @fonte tu_imposte_redditi 340 1 a
«fusione»: 1) at least 90 % of the entities of two or more groups come under
single control forming one group; 2) an entity outside any group joins a
group; 3) two or more entities unify in one group. -/
def fusioneGruppi (quotaEntitaSottoUnicoControlloPct : Nat) (entitaEsternaEntra unificazione : Bool) : Bool :=
  quotaEntitaSottoUnicoControlloPct ≥ 90 || entitaEsternaEntra || unificazione

/-- @fonte tu_imposte_redditi 340 1 b
«scissione»: the group splits into two or more groups no longer consolidated
by the same UPE.
@fonte tu_imposte_redditi 340 1 c
«gruppo beneficiario»: a group arising from the demerger.
@fonte tu_imposte_redditi 340 1 d
«gruppo scisso»: the residual group. -/
inductive RuoloScissione | beneficiario | scisso
  deriving DecidableEq, Repr

def scissioneGruppo (separatiInDueOPiuGruppi stessaCapogruppo : Bool) : Bool :=
  separatiInDueOPiuGruppi && !stessaCapogruppo

/-- @fonte tu_imposte_redditi 340 2
For a merger in one of the last four years, the pre-merger years' revenues
are the sum of each group's consolidated revenues.
@fonte tu_imposte_redditi 340 3
If a non-group entity merges, its separate (or consolidated) revenues are
added for each of the four years.
@fonte tu_imposte_redditi 340 4
@fonte tu_imposte_redditi 340 5
With non-matching periods, the revenues of the statements ending with or
within the year of the post-merger consolidated statement are used (inputs
already selected so). Revenues of one pre-merger year. -/
def ricaviPreFusione (ricaviPartecipanti : List Euro) : Euro := ricaviPartecipanti.foldl (· + ·) 0

/-- @fonte tu_imposte_redditi 340 6
Demerger of an in-scope group: a) in the demerger year each resulting group
meets art. 310 if it reaches the threshold prorated on the year's length;
b) in the three following years, if it reaches the threshold in the second
year (counting the demerger year) in which it reaches it. `annoNelPeriodo`
is 0 for the demerger year, 1–3 after; `superamenti` counts years so far
(including this one) reaching the threshold. -/
def ambitoPostScissione (annoNelPeriodo : Nat) (ricavi : Euro) (mesi : Nat) (superamenti : Nat) : Bool :=
  if annoNelPeriodo == 0 then ricavi ≥ sogliaProporzionale mesi
  else annoNelPeriodo ≤ 3 && superamenti ≥ 2

/-! ## Art. 341 — Changes in perimeter -/

/-- @fonte tu_imposte_redditi 341 1
A target that joins or leaves the group (or becomes a new UPE) in the
acquisition year is part of the group if part of its items is consolidated
line by line in that year. -/
def targetNelGruppo (parzialmenteConsolidataVoceVoce : Bool) : Bool := parzialmenteConsolidataVoceVoce

/-- @fonte tu_imposte_redditi 341 2
In the acquisition year only the target's result and adjusted taxes included
in the consolidated accounts count.
@fonte tu_imposte_redditi 341 4
Only payroll costs in the consolidated accounts count.
@fonte tu_imposte_redditi 341 5
Tangible-asset value is prorated on the time in the group. -/
def valoriTargetAnnoAcquisizione (utileConsolidato imposteConsolidate salariConsolidati valoreBeni : Euro)
    (giorniNelGruppo giorniEsercizio : Nat) : Euro × Euro × Euro × Euro :=
  (utileConsolidato, imposteConsolidate, salariConsolidati,
   if giorniEsercizio = 0 then 0 else valoreBeni * giorniNelGruppo / giorniEsercizio)

/-- @fonte tu_imposte_redditi 341 3
In the acquisition year and after, the target's income and taxes use its own
pre-transfer carrying values (no push-down). -/
def valoreContabileTarget (valorePreTrasferimento _valorePurchaseAccounting : Euro) : Euro := valorePreTrasferimento

/-- @fonte tu_imposte_redditi 341 6
Transferred deferred taxes (other than the art. 330 loss DTA) are taken by
the acquirer as if it had controlled the target when they arose. -/
def differiteTrasferite (eAnticipataArt330 : Bool) (importo : Euro) : Euro := if eAnticipataArt330 then 0 else importo

/-- @fonte tu_imposte_redditi 341 7
Target DTLs are treated as reversed and paid by the seller and booked by the
acquirer in the acquisition year; the acquirer reduces covered taxes in the
year of recapture (not the fifth preceding). Returns the year in which the
acquirer's recapture reduces taxes. -/
def recuperoDifferiteAcquirente (annoRecupero : Nat) (imposteAnnoRecupero recupero : Euro) : Nat × Euro :=
  (annoRecupero, imposteAnnoRecupero - recupero)

/-- @fonte tu_imposte_redditi 341 8
A target parent in two or more groups in the acquisition year computes its
IIR separately for each group. -/
def iirTargetPerGruppo (r : RuoloControllante) (p : PrecedenzaIIR) (impresePerGruppo : List (List ImpresaBassaImposizione)) : List Euro :=
  impresePerGruppo.map (iirImpreseEstere r p)

/-- @fonte tu_imposte_redditi 341 9
A purchase or sale of a controlling interest is a transfer of assets and
liabilities if the country treats it alike and taxes the seller on the
difference between tax basis and consideration or fair value. -/
def acquisizioneComeTrasferimentoAttivita (trattatoComeCessioneAttivita impostaVenditoreSuDifferenza : Bool) : Bool :=
  trattatoComeCessioneAttivita && impostaVenditoreSuDifferenza

/-! ## Art. 342 — Transfers of assets and liabilities -/

/-- Conditions of a «riorganizzazione», c. 1 a). -/
structure Riorganizzazione where
  /-- 1) consideration wholly or mainly equity of the acquirer or connected entity,
  or cancelled interest in a liquidation, or no consideration where issuing would be meaningless -/
  corrispettivoInPartecipazioni : Bool
  /-- 2) gain or loss not (wholly or partly) taxed at the transferor -/
  nonImponibileTrasferente : Bool
  /-- 3) the acquirer takes over the transferor's tax basis -/
  subentroValoriFiscali : Bool

/-- @fonte tu_imposte_redditi 342 1 a
A reorganization requires 1)–3). -/
def eRiorganizzazione (r : Riorganizzazione) : Bool :=
  r.corrispettivoInPartecipazioni && r.nonImponibileTrasferente && r.subentroValoriFiscali

/-- @fonte tu_imposte_redditi 342 1 b
«utile o perdita non qualificante»: the lower of the taxed gain/loss of the
transferor and the accounting gain/loss on the reorganization. -/
def utileNonQualificante (utileTassato utileContabile : Euro) : Euro := min utileTassato utileContabile

/-- @fonte tu_imposte_redditi 342 2
Ordinary transfer: the transferor includes the gain or loss; the acquirer
uses the carrying value under the UPE's standards.
@fonte tu_imposte_redditi 342 3
Reorganization: no gain or loss for the transferor; the acquirer uses the
transferor's carrying value.
@fonte tu_imposte_redditi 342 4
Reorganization with a non-qualifying gain/loss: the transferor includes the
gain up to it; the acquirer uses the transferor's value adjusted for it.
Returns (gain included by the transferor, acquirer's base). -/
def trasferimentoAttivita (riorganizzazione : Bool) (utileTrasferimento nonQualificante
    valoreUpe valoreTrasferente : Euro) : Euro × Euro :=
  if !riorganizzazione then (utileTrasferimento, valoreUpe)
  else if nonQualificante = 0 then (0, valoreTrasferente)
  else
    let incluso := if utileTrasferimento ≥ 0 then min utileTrasferimento nonQualificante
      else max utileTrasferimento nonQualificante
    (incluso, valoreTrasferente + nonQualificante)

/-- @fonte tu_imposte_redditi 342 5
Election when the entity must or may step up assets to fair value for tax:
a) include fair value after the triggering event − carrying value before,
less any non-qualifying gain; b) use fair value afterwards; c) include it
all in the event year or in equal shares over that year and up to four
following.
@fonte tu_imposte_redditi 342 6
If the entity leaves the group within those five years, the remainder is
included in that year. Amount included in year `i` (0 = event year). -/
def quotaAllineamentoFairValue (fairValueDopo valoreContabilePrima nonQualificante : Euro)
    (rateizzato : Bool) (i : Nat) (uscitaDalGruppoInI : Bool) : Euro :=
  let tot := fairValueDopo - valoreContabilePrima - nonQualificante
  if !rateizzato then (if i == 0 then tot else 0)
  else if i ≥ 5 then 0
  else if uscitaDalGruppoInI then tot - tot / 5 * i
  else tot / 5

/-! ## Art. 343 — Joint ventures -/

/-- @fonte tu_imposte_redditi 343 1
A parent holding a JV or JV subsidiary applies the IIR for its attributed
top-up (artt. 313–317).
@fonte tu_imposte_redditi 343 2
The JV group's top-up is computed separately, treating the JV and its
subsidiaries as a separate group with the JV as UPE.
@fonte tu_imposte_redditi 343 3
The JV top-up is reduced by the amounts attributed to the parents; the
remainder is added to the total UTPR (art. 321 c. 2). Returns (IIR of the
parents, residual to UTPR). -/
def imposizioneJV (topupJV : Euro) (attribuiteControllanti : List Euro) : Euro × Euro :=
  let att := attribuiteControllanti.foldl (· + ·) 0
  (att, max 0 (topupJV - att))

/-! ## Art. 344 — Multi-parented groups -/

/-- @fonte tu_imposte_redditi 344 1 b
«struttura vincolata»: 1) ≥ 50 % of the UPEs' interests stapled (traded only
together, single listing), 2) one UPE prepares audited consolidated
accounts of all as one group. -/
def strutturaVincolata (quotaVincolataPct : Nat) (bilancioUnicoRevisionato : Bool) : Bool :=
  quotaVincolataPct ≥ 50 && bilancioUnicoRevisionato

/-- @fonte tu_imposte_redditi 344 1 c
«accordo tra gruppi quotati» (dual-listed): 1)–5) all hold. -/
def accordoGruppiQuotati (unitarieContrattualmente ripartizioneFissa gestioneUnitaria quotazioniAutonome
    bilancioConsolidatoUnico : Bool) : Bool :=
  unitarieContrattualmente && ripartizioneFissa && gestioneUnitaria && quotazioniAutonome && bilancioConsolidatoUnico

/-- @fonte tu_imposte_redditi 344 1 a
«gruppo a controllante multipla»: groups whose UPEs entered a stapled or
dual-listed arrangement including at least one entity or PE located in a
different country from the others.
@fonte tu_imposte_redditi 344 2
Their entities are treated as members of the multi-parented group. -/
def gruppoControllanteMultipla (vincolataODualListed paesiDiversi : Bool) : Bool :=
  vincolataODualListed && paesiDiversi

/-- @fonte tu_imposte_redditi 344 3
An entity (not excluded) is a member if consolidated line by line or, if not,
controlled by one or more group entities. -/
def impresaGruppoMultiplo (esclusa consolidata controllataDaEntitaDelGruppo : Bool) : Bool :=
  !esclusa && (consolidata || controllataDaEntitaDelGruppo)

/-- @fonte tu_imposte_redditi 344 4
Its consolidated accounts are those of c. 1 b) 2) or c) 5), under accepted
standards, which are the UPE's standards for the title.
@fonte tu_imposte_redditi 344 5
All the UPEs are the UPEs of the group; references to a UPE mean all of
them. -/
def controllantiCapogruppo (upeDeiGruppi : List Nat) : List Nat := upeDeiGruppi

/-- @fonte tu_imposte_redditi 344 6
Italian parents (incl. UPEs) apply the IIR for their attributed top-up.
@fonte tu_imposte_redditi 344 7
Italian entities apply the UTPR counting the top-up of each low-taxed member. -/
def impostaGruppoMultiplo (controllanteItaliana impresaItaliana : Bool) : List ImpostaP2 :=
  (if controllanteItaliana then [.integrativa] else []) ++ (if impresaItaliana then [.suppletiva] else [])

/-- @fonte tu_imposte_redditi 344 8
The UPEs must file the art. 351 c. 2 return unless a single designated filing
entity was appointed; it covers each group. -/
def obbligoComunicazioneUpeMultiple (unicaDichiaranteDesignata : Bool) : Bool := !unicaDichiaranteDesignata

/-! ## Art. 345 — Flow-through UPE -/

/-- An owner of a flow-through UPE. -/
structure TitolareUpeTrasparente where
  quotaReddito : Euro
  /-- taxed on its share in a period ending within 12 months after the year -/
  tassatoEntro12Mesi : Bool
  /-- nominal rate on the share (percent) -/
  aliquotaNominalePct : Nat
  /-- taxes due by the owner on its share -/
  imposteTitolare : Euro
  /-- c. 2 a): individual resident in the UPE country with ≤ 5 % -/
  personaFisicaResidenteMax5 : Bool
  /-- c. 2 b): governmental, international org, non-profit or pension fund resident there with ≤ 5 % -/
  entitaQualificataResidenteMax5 : Bool

/-- @fonte tu_imposte_redditi 345 1
Income reduced by each owner's share if taxed within 12 months and a) at a
nominal rate ≥ 15 % or b) UPE adjusted taxes + owner taxes ≥ share × 15 %.
@fonte tu_imposte_redditi 345 2
Also reduced for owners of c. 2 a)–b) (residence = place of incorporation
and management). Returns the reduction for one owner. -/
def riduzioneUpeTrasparente (t : TitolareUpeTrasparente) (imposteUpeSullaQuota : Euro) : Euro :=
  let c1 := t.tassatoEntro12Mesi &&
    (t.aliquotaNominalePct ≥ 15 || 100 * (imposteUpeSullaQuota + t.imposteTitolare) ≥ 15 * t.quotaReddito)
  if c1 || t.personaFisicaResidenteMax5 || t.entitaQualificataResidenteMax5 then t.quotaReddito else 0

/-- @fonte tu_imposte_redditi 345 3
A loss of a flow-through UPE is reduced by an owner's share to the extent the
owner may use it in its taxable income. -/
def riduzionePerditaUpeTrasparente (quotaPerdita utilizzabileDalTitolare : Euro) : Euro :=
  min quotaPerdita utilizzabileDalTitolare

/-- @fonte tu_imposte_redditi 345 4
The UPE's covered taxes are reduced in proportion to the income reduction. -/
def imposteUpeRidotte (imposte reddito riduzione : Euro) : Euro :=
  if reddito = 0 then imposte else imposte - imposte * riduzione / reddito

/-- @fonte tu_imposte_redditi 345 5
cc. 1–4 also apply to a) PEs of the flow-through UPE and b) PEs of a fiscally
transparent entity held by the UPE directly or through a transparent
structure. -/
def ambito345 (peDellaUpe peDiTrasparenteDetenutaDallaUpe : Bool) : Bool :=
  peDellaUpe || peDiTrasparenteDetenutaDallaUpe

/-! ## Art. 346 — Deductible-dividend regime -/

/-- @fonte tu_imposte_redditi 346 1 a
«regime del dividendo deducibile»: single level of tax at the owners via
deduction of distributed profits; cooperative exemption regimes are
assimilated.
@fonte tu_imposte_redditi 346 1 c
«cooperativa»: buys or sells for its members under a tax-neutral regime.
@fonte tu_imposte_redditi 346 1 d
«cooperativa di consumo»: buys on the market and resells to members. -/
def regimeDividendoDeducibile (deduzioneUtiliDistribuiti esenzioneCooperativa : Bool) : Bool :=
  deduzioneUtiliDistribuiti || esenzioneCooperativa

/-- @fonte tu_imposte_redditi 346 1 b
«dividendo deducibile»: 1) a distribution deductible at the entity, or 2)
patronage dividends / distributions to cooperative members. -/
def dividendoDeducibile (deducibileNelPaese ristornoCooperativa : Bool) : Bool :=
  deducibileNelPaese || ristornoCooperativa

/-- A recipient of a deductible dividend. -/
structure PercettoreDividendo where
  importo : Euro
  tassatoEntro12Mesi : Bool
  aliquotaPct : Nat
  imposteDovute : Euro
  /-- c) individual receiving a supply-cooperative distribution (taxed if it
  reduces his deductible expenses: c. 6) -/
  personaFisicaCooperativaConsumoTassata : Bool
  /-- c. 3 a): resident individual with ≤ 5 % -/
  personaFisicaResidenteMax5 : Bool
  /-- c. 3 b): resident governmental entity, international org., non-profit, pension fund (not a pension services entity) -/
  entitaQualificataResidente : Bool

/-- @fonte tu_imposte_redditi 346 2
The UPE's income is reduced, up to zero, by deductible dividends paid within
12 months after the year, if taxed at the recipient within 12 months and a)
at ≥ 15 %, or b) UPE taxes + recipients' taxes ≥ gross income × 15 %, or c)
an individual's supply-cooperative distribution.
@fonte tu_imposte_redditi 346 3
Also for dividends to c. 3 a)–b) recipients.
@fonte tu_imposte_redditi 346 6
A supply-cooperative distribution is taxed at the member to the extent it
reduces his deductible expenses (encoded in the recipient flag). -/
def riduzioneDividendoDeducibile (redditoLordo imposteUpe : Euro) (percettori : List PercettoreDividendo) : Euro :=
  let tasseTot := imposteUpe + (percettori.map (·.imposteDovute)).foldl (· + ·) 0
  let condB := 100 * tasseTot ≥ 15 * redditoLordo
  let ok := fun (p : PercettoreDividendo) =>
    (p.tassatoEntro12Mesi && (p.aliquotaPct ≥ 15 || condB || p.personaFisicaCooperativaConsumoTassata))
    || p.personaFisicaResidenteMax5 || p.entitaQualificataResidente
  min (max 0 redditoLordo) (((percettori.filter ok).map (·.importo)).foldl (· + ·) 0)

/-- @fonte tu_imposte_redditi 346 4
The UPE reduces its covered taxes (other than those whose base was reduced
by the dividends) in the ratio deductible dividend / profit of the year, and
reduces its income by the same amount. -/
def riduzioneImposteDividendo (imposteAltre dividendo utile : Euro) : Euro :=
  if utile = 0 then 0 else imposteAltre * dividendo / utile

/-- @fonte tu_imposte_redditi 346 5
cc. 2–4 also apply to each entity in the UPE's country under the regime
held directly or through a chain of such entities, to the extent its income
is distributed to qualifying recipients. -/
def ambito346 (stessoPaeseUpe soggettaRegime catenaRegime : Bool) : Bool :=
  stessoPaeseUpe && soggettaRegime && catenaRegime

/-! ## Art. 347 — Eligible distribution tax systems -/

/-- @fonte tu_imposte_redditi 347 1 a
«imposta sulle distribuzioni presunte»: the lower of 1) the amount needed
to raise the ETR to the minimum rate and 2) the tax that would be due if all
profit under the regime had been distributed. -/
def impostaDistribuzioniPresunte (perRaggiungereMinimo seDistribuitoTutto : Euro) : Euro :=
  min perRaggiungereMinimo seDistribuitoTutto

/-- @fonte tu_imposte_redditi 347 1 b
Annual deemed-distribution account: opened at zero plus the deemed tax; at
the end of each following year, starting from the oldest, its balance is
reduced (up to zero) first by 1) taxes paid on actual or deemed
distributions, then 2) net GloBE loss × 15 %, then 3) the loss carry-forward
account (c. 3). Returns (new balance, used taxes, used loss amount, used
loss account). -/
def riduzioneConto (saldo impostePagate perditaNetta contoPerdite : Euro) : Euro × Euro × Euro × Euro :=
  let u1 := min saldo (max 0 impostePagate)
  let s1 := saldo - u1
  let u2 := min s1 (pct (max 0 perditaNetta) 15 100)
  let s2 := s1 - u2
  let u3 := min s2 (max 0 contoPerdite)
  (s2 - u3, u1, u2, u3)

/-- @fonte tu_imposte_redditi 347 1 c
@fonte tu_imposte_redditi 347 3
Loss carry-forward account: when net loss × 15 % exceeds the balance after
reduction, the excess opens the account; it reduces the annual account
(c. 1 b) 3)) and is reduced by that use. -/
def contoPerditeRiportabili (perditaNetta saldoDopoRiduzioni : Euro) : Euro :=
  max 0 (pct (max 0 perditaNetta) 15 100 - saldoDopoRiduzioni)

/-- @fonte tu_imposte_redditi 347 2
Annual election, for all entities under the regime in the country: the
deemed tax is included in adjusted covered taxes. -/
def imposteConDistribuzioniPresunte (opzione : Bool) (imposteRettificate impostaPresunta : Euro) : Euro :=
  if opzione then imposteRettificate + impostaPresunta else imposteRettificate

/-- @fonte tu_imposte_redditi 347 4
A positive balance at the end of the fourth following year reduces the
adjusted taxes of the year the account was opened (recomputation under art.
336 c. 1). Returns (year to recompute, reduction). -/
def ricalcoloSaldoResiduo (annoApertura : Nat) (saldoQuartoAnno : Euro) : Nat × Euro :=
  (annoApertura, max 0 saldoQuartoAnno)

/-- @fonte tu_imposte_redditi 347 5
Taxes paid on distributions do not count in adjusted taxes to the extent
they reduce the account under c. 1 b) 1). -/
def impostePagateRilevanti (impostePagate usateNelConto : Euro) : Euro := impostePagate - usateNelConto

/-- @fonte tu_imposte_redditi 347 6
If an entity under the election leaves the group or transfers its assets to
a non-group person outside the country, the balances of earlier accounts
reduce the adjusted taxes of those years (art. 336 c. 1);
@fonte tu_imposte_redditi 347 7
the resulting additional top-up for the country = total × (entity's income /
country net income), for each year with a balance. -/
def addizionaleUscita (addizionaleTotale redditoImpresa redditoNettoPaese : Euro) : Euro :=
  if redditoNettoPaese = 0 then 0 else addizionaleTotale * redditoImpresa / redditoNettoPaese

end LeanLeggi.Codice.ImposteRedditi.ParteD
