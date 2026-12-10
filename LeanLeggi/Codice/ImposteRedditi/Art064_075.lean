import LeanLeggi.Codice.ImposteRedditi.Art055_063
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 64–75
Redditi d'impresa (persone fisiche e società di persone); imprese minori.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteA
set_option linter.constructorNameAsVariable false
open LeanLeggi.Codice

/-! ## Art. 64 — Redditi d'impresa -/

/-- @fonte tu_imposte_redditi 64 1
Business income comes from commercial businesses: the habitual, even if not
exclusive, exercise of art. 2195 c.c. activities, and of art. 34 c. 2 b),
c), d), e) activities beyond their limits, even if not organised as a
business. -/
def impresaCommerciale (abituale attivita2195 : Bool) (agricolaOltreLimiti : Bool) : Bool :=
  abituale && (attivita2195 || agricolaOltreLimiti)

/-- @fonte tu_imposte_redditi 64 2
Also business income: a) organised services outside art. 2195; b) mines,
quarries, peat, salt-works, lakes, ponds and inland waters; c) land income
from agricultural activities (even within limits) of snc, sas and PEs of
non-resident individuals. -/
def impresaComma2 (serviziOrganizzati sfruttamentoMinierePerAcque : Bool) (t : TipoSoggetto) (agricolaSO : Bool)
    (redditoTerreniAgricolo : Bool) : Bool :=
  serviziOrganizzati || sfruttamentoMinierePerAcque
    || (redditoTerreniAgricolo && (t == .snc || t == .sas || agricolaSO))

/-- @fonte tu_imposte_redditi 64 3
Rules referring to commercial activities apply, unless otherwise stated, to
all activities of this article. -/
def attivitaCommercialeAiFiniFiscali (impresaArt64 : Bool) : Bool := impresaArt64

/-! ## Art. 65 — Determinazione del reddito d'impresa -/

/-- @fonte tu_imposte_redditi 65 1
Business income follows parte I, titolo II, capo II, sezione I (IRES rules),
save this capo; those rules and parte II, titolo III, capo II for art. 82
c. 1 a), b) companies apply to snc and sas too. Input: the result under
those rules. -/
def redditoImpresaDaSezioneI (risultatoRegoleIres : Euro) : Euro := risultatoRegoleIres

/-- @fonte tu_imposte_redditi 65 2
A loss, net of exempt proceeds exceeding the negative items not deducted
under artt. 72 and 118 c. 10, is offset under art. 8; partnership losses
under art. 8 c. 2. -/
def perditaComputabile (perdita proventiEsenti negativiNonDedotti : Euro) : Euro :=
  max 0 (perdita - max 0 (proventiEsenti - negativiNonDedotti))

/-- @fonte tu_imposte_redditi 65 3
Besides art. 100 c. 1 a), b) proceeds, not income: a) agency termination
indemnities of individuals and partnerships; b) art. 19 c. 1 h)–p) items
when separate taxation is requested. -/
def esclusoRedditoImpresa (indennitaAgenzia separataRichiestaHP : Bool) : Bool :=
  indennitaAgenzia || separataRichiestaHP

/-- @fonte tu_imposte_redditi 65 4
For c. 2 the exempt part of art. 96 proceeds (determined in this capo) is
ignored. -/
def proventiEsentiPerC2 (proventiEsenti quotaEsenteArt96 : Euro) : Euro := proventiEsenti - quotaEsenteArt96

/-- @fonte tu_imposte_redditi 65 5
Livestock beyond the art. 34 c. 2 b) limit: income = excess heads × average
agrarian income per head × a cost coefficient (biennial decree), no
deductions; not for art. 64 c. 2 c) income; no coefficient for farmers
using only family members (no family business); opt-out in the return;
scaled to the length of the period. -/
def redditoAllevamentoEccedente (capiEccedenti : Int) (redditoMedioCapo : Euro) (coefficiente4 : Int)
    (soloFamiliari : Bool) (mesiPeriodo : Int) : Euro :=
  let base := capiEccedenti * redditoMedioCapo
  let r := if soloFamiliari then base else applica4 base coefficiente4
  r * mesiPeriodo / 12

/-! ## Art. 66 — Altre attività agricole -/

/-- @fonte tu_imposte_redditi 66 1
Plant production beyond art. 34 c. 2 b), c) limits: business income equal to
the agrarian income of the surface (or of the reference surface of the art.
34 c. 4 decree) in proportion to the excess surface. -/
def redditoVegetaliEccedenti (agrarioSuperficie : Euro) (superficieEccedente superficieTotale : Int) : Euro :=
  if superficieTotale = 0 then 0 else agrarioSuperficie * superficieEccedente / superficieTotale

/-- @fonte tu_imposte_redditi 66 2
Handling, processing, sale of products other than those of art. 34 c. 2 e),
mainly from the farm: 15% of VAT-registered receipts. -/
def redditoManipolazioneAltri (corrispettivi : Euro) : Euro := pct corrispettivi 15 100

/-- @fonte tu_imposte_redditi 66 3
Services of art. 2135 c. 3 c.c.: 25% of receipts. -/
def redditoServiziAgricoli (corrispettivi : Euro) : Euro := pct corrispettivi 25 100

/-- @fonte tu_imposte_redditi 66 4
Florists reselling plants bought from other nursery farmers, within 10% of
turnover: 5% of receipts. -/
def redditoFlorovivaisti (corrispettivi volumeAffari acquistiRivenduti : Euro) : Option Euro :=
  if 10 * acquistiRivenduti ≤ volumeAffari then some (pct corrispettivi 5 100) else none

/-- @fonte tu_imposte_redditi 66 5
Environmental goods (art. 34 c. 2 d)) beyond its limit: 25% of receipts. -/
def redditoBeniAmbientaliEccedenti (corrispettiviEccedenti : Euro) : Euro := pct corrispettiviEccedenti 25 100

/-- @fonte tu_imposte_redditi 66 6
The article applies to sole traders, società semplici and those who opted
under art. 287 c. 1. -/
def soggettoArt66 (t : TipoSoggetto) (opzioneArt287 : Bool) : Bool :=
  t == .personaFisica || t == .societaSemplice || opzioneArt287

/-- @fonte tu_imposte_redditi 66 7
The taxpayer may opt out (ordinary rules), under DPR 442/1997 on options. -/
def redditoArt66 (forfettario ordinario : Euro) (opzioneOrdinaria : Bool) : Euro :=
  if opzioneOrdinaria then ordinario else forfettario

/-! ## Art. 67–75 -/

/-- @fonte tu_imposte_redditi 67 1
Partnerships and Srl formed by farmers, exclusively handling, processing and
selling products sold by their members, are farmers and may opt for 25% of
revenue. -/
def redditoSocietaAgricolaTrasformazione (ricavi : Euro) (costituitaDaImprenditoriAgricoli esclusivamenteProdottiSoci opzione : Bool)
    (ordinario : Euro) : Euro :=
  if costituitaDaImprenditoriAgricoli && esclusivamenteProdottiSoci && opzione then pct ricavi 25 100 else ordinario

/-- @fonte tu_imposte_redditi 68 1
Revenue of art. 94 includes the normal value of goods taken for the
entrepreneur's personal or family consumption. -/
def ricaviConAutoconsumo (ricavi valoreNormaleAutoconsumo : Euro) : Euro := ricavi + valoreNormaleAutoconsumo

/-- @fonte tu_imposte_redditi 69 1
Gains on selling a business: art. 95 c. 4 does not apply when separate
taxation (art. 19 c. 2) is requested; transfer of a business on death or by
gift is not a realisation and the values carry over, also if within five
years of the succession the heirs' company is dissolved and one heir keeps
the business. -/
def realizzoTrasferimentoAzienda (mortisCausaOGratuito sciogliementoEntro5AnniUnicoErede : Bool) (oneroso : Bool) : Bool :=
  oneroso && !mortisCausaOGratuito && !sciogliementoEntro5AnniUnicoErede

/-- @fonte tu_imposte_redditi 69 1
First period: «Per le plusvalenze derivanti da cessione delle aziende, le
disposizioni dell'articolo 95, comma 4, non si applicano quando e' richiesta
la tassazione separata a norma dell'articolo 19, comma 2»: the option of
art. 95 c. 4 to spread the gain of a business held at least three years in
equal parts over up to five periods is unavailable when separate taxation
is requested. Returns the yearly parts to be taxed as business income
(`[]` when the gain is taxed separately). -/
def plusvalenzaCessioneAzienda (plusvalenza : Euro) (separataRichiesta : Bool) (anniPossesso : Nat)
    (quoteScelte : Nat) : List Euro :=
  if separataRichiesta then []
  else if anniPossesso ≥ 3 && 1 ≤ quoteScelte && quoteScelte ≤ 5 then
    List.replicate quoteScelte (plusvalenza / quoteScelte)
  else [plusvalenza]

/-- @fonte tu_imposte_redditi 69 2
Gains of art. 96 are exempt for 41.86%. Returns the taxable part. -/
def plusvalenzaPexImponibile (plusvalenza : Euro) : Euro := plusvalenza - pct plusvalenza 4186 10000

/-- @fonte tu_imposte_redditi 69 3
Gains on business assets count also when assigned to personal or family
consumption or non-business purposes. -/
def plusvalenzaDestinazione (destinatoAUsoPersonale : Bool) : Bool := destinatoAUsoPersonale

/-- @fonte tu_imposte_redditi 69 4
«La rideterminazione della percentuale di cui al comma 2 non si applica ai
soggetti di cui all'articolo 5»: art. 5 subjects keep 41.86% whatever new
percentage may be set (no rule in c. 2 provides for a redetermination: see
report). -/
def percentualeEsenzione (soggettoArt5 : Bool) (rideterminata : Option Int) : Int :=
  if soggettoArt5 then 4186 else rideterminata.getD 4186

/-- @fonte tu_imposte_redditi 70 1
Dividends from art. 82 entities, art. 46 c. 2 a) instruments and art. 118
c. 15 b) contracts count for 58.14% in the year received; art. 49 applies
otherwise. -/
def dividendoImpresa (utile : Euro) : Euro := pct utile 5814 10000

/-- @fonte tu_imposte_redditi 71 1
No deduction for pay of the entrepreneur, spouse, minor or disabled
children, ascendants, or family-business members (art. 5 c. 4). -/
def compensoDeducibileImpresa (familiareOImprenditore : Bool) (compenso : Euro) : Euro :=
  if familiareOImprenditore then 0 else compenso

/-- @fonte tu_imposte_redditi 72 1
Business interest is deductible in the ratio of revenue and proceeds that
are taxable (or excluded) to total revenue and proceeds. -/
def interessiDeducibili (interessi ricaviImponibiliOEsclusi ricaviTotali : Euro) : Euro :=
  if ricaviTotali = 0 then 0 else interessi * ricaviImponibiliOEsclusi / ricaviTotali

/-- @fonte tu_imposte_redditi 72 2
The non-deductible part gives no detrazione under art. 14 c. 1 a), b). -/
def interessiDetraibili (interessi deducibili : Euro) (letteraAoB : Bool) : Euro :=
  if letteraAoB then 0 else interessi - deducibili

/-- @fonte tu_imposte_redditi 73 1
Losses on holdings meeting art. 96 c. 1 b), c), d), held since the first
day of the 12th month before the sale (LIFO), and related costs, are
non-deductible for the art. 69 c. 2 percentage (41.86%). -/
def minusvalenzaPexDeducibile (minus : Euro) (requisitiPex : Bool) (mesiPossesso : Nat) : Euro :=
  if requisitiPex && mesiPossesso ≥ 12 then minus - pct minus 4186 10000 else minus

/-- @fonte tu_imposte_redditi 73 2
Mixed-use movables: 50% of depreciation (or cost under art. 111 c. 10),
leases and running costs; mixed-use property: 50% of rendita or rent if the
taxpayer has no other property used only for the business. -/
def deduzionePromiscuoImpresa (importo : Euro) (immobile altroImmobileEsclusivo : Bool) : Euro :=
  if immobile && altroImmobileEsclusivo then 0 else pct importo 50 100

/-- @fonte tu_imposte_redditi 74 1
Sole traders: business assets are art. 94 c. 1 a), b) goods, instrumental
assets, business receivables, and the entrepreneur's assets listed in the
inventory (art. 2217 c.c.); art. 45 c. 2 property only if in the inventory
(for art. 75 firms, the register of depreciable assets or DPR 435/2001,
DPR 695/1996 methods). -/
def beneRelativoImpresaIndividuale (merceArt94 strumentale credito inInventario immobileArt45c2 : Bool) : Bool :=
  if immobileArt45c2 then inInventario else merceArt94 || strumentale || credito || inInventario

/-- @fonte tu_imposte_redditi 74 2
snc and sas: all their assets are business assets, save c. 3. -/
def beneRelativoSocieta (societaDiFatto : Bool) : Bool := !societaDiFatto

/-- @fonte tu_imposte_redditi 74 3
Società di fatto: art. 94 c. 1 a), b) goods, business receivables and
instrumental assets, including those registered to partners used only as
instrumental. -/
def beneRelativoSocietaDiFatto (merceArt94 credito strumentale : Bool) : Bool := merceArt94 || credito || strumentale

/-- @fonte tu_imposte_redditi 74 4
Instrumental assets coming from the entrepreneur's personal estate get the
cost under artt. 30–43 TU adempimenti, entered in the inventory (or the
register for art. 75 firms); depreciation from the year of entry. -/
def costoBenePersonale (costoTUAdempimenti : Euro) (annoIscrizione : Anno) : Euro × Anno :=
  (costoTUAdempimenti, annoIscrizione)

/-- @fonte tu_imposte_redditi 75 1
Simplified accounting: revenue (art. 94) and proceeds (art. 98) received
minus expenses paid, plus art. 68 revenue, art. 99 c. 1 proceeds, art. 95
gains, art. 97 contingent gains, minus art. 110 losses. -/
def redditoImpresaMinore (ricavi proventi spese autoconsumo proventiArt99 plusvalenze sopravvenienzeAttive
    minusESopravvenienzePassive : Euro) : Euro :=
  ricavi + proventi - spese + autoconsumo + proventiArt99 + plusvalenze + sopravvenienzeAttive
    - minusESopravvenienzePassive

/-- @fonte tu_imposte_redditi 75 2
Depreciation (artt. 73 c. 2, 111, 112) deductible only if the register of
depreciable assets is kept (or DPR 435/2001, 695/1996 methods); losses on
assets and receivables under art. 110; no provisions except those of art.
114 entered in the art. 18 registers. -/
def ammortamentoImpresaMinore (quota : Euro) (registroTenuto : Bool) : Euro := if registroTenuto then quota else 0

def accantonamentoImpresaMinore (accantonamento : Euro) (art114 iscrittoRegistri : Bool) : Euro :=
  if art114 && iscrittoRegistri then accantonamento else 0

/-- @fonte tu_imposte_redditi 75 3
Also apply: artt. 65 c. 5, 74, 99 c. 2, 100, 104, 108 cc. 1, 5, 109, 117,
118 cc. 10, 13, 15 b), 119 cc. 1, 4, 6, 7, 9; and the last period of art.
118 c. 9 for revenue and gains not recorded in the art. 18 registers.
@parziale list of applicable provisions outside the range: recorded only -/
def disposizioniApplicabiliImpreseMinori : List String :=
  ["65.5", "74", "99.2", "100", "104", "108.1", "108.5", "109", "117", "118.10", "118.13",
   "118.15.b", "119.1", "119.4", "119.6", "119.7", "119.9", "118.9 ultimo periodo"]

/-- @fonte tu_imposte_redditi 75 4
The income of the period in which cc. 1–3 apply is reduced by the final
inventories that counted in the previous year on an accrual basis. -/
def riduzioneRimanenze (reddito rimanenzeFinaliPrecedenti : Euro) (primoAnnoCassa : Bool) : Euro :=
  if primoAnnoCassa then reddito - rimanenzeFinaliPrecedenti else reddito

/-- @fonte tu_imposte_redditi 75 5
On passing between simplified and ordinary regimes, revenue, fees and costs
that already counted under the previous regime are ignored. -/
def componenteRilevante (giaConcorsoRegimePrecedente : Bool) : Bool := !giaConcorsoRegimePrecedente

/-- @fonte tu_imposte_redditi 75 6
Agents, commercial representatives and the activities of D.M. 13 Oct 1979:
flat deduction of 3% of revenue up to 6,197.48, 1% from 6,197.48 to
77,468.53, 0.5% from 77,468.53 to 92,962.24. -/
def deduzioneForfetariaAgenti (ricavi : Euro) : Euro :=
  pct (min ricavi 619748) 3 100
    + pct (max 0 (min ricavi 7746853 - 619748)) 1 100
    + pct (max 0 (min ricavi 9296224 - 7746853)) 5 1000

/-- @fonte tu_imposte_redditi 75 7
Road hauliers: flat deduction for trips by the entrepreneur outside the
municipality (amount within budget allocations: input), 35% of it inside;
once per day of transport; plus 154.94 euro a year per vehicle up to 3,500
kg; a log of trips must be kept until the assessment period ends.
@parziale the daily amount depends on budget allocations: input -/
def deduzioneAutotrasportatori (importoGiornaliero : Euro) (giorniFuoriComune giorniNelComune : Int)
    (veicoliLeggeri : Int) (prospettoConservato : Bool) : Euro :=
  if !prospettoConservato then 0 else
  importoGiornaliero * giorniFuoriComune + pct importoGiornaliero 35 100 * giorniNelComune
    + 15494 * veicoliLeggeri

theorem agenti_esempio : deduzioneForfetariaAgenti 619748 = 18592 := by decide

end LeanLeggi.Codice.ImposteRedditi.ParteA
