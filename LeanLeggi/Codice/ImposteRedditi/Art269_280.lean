import LeanLeggi.Codice.ImposteRedditi.VocabolarioC
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 269–280

Cooperatives (mutualita' prevalente, agricultural, labour, social), confidi,
change of accounting standards and realignment, deferred tax assets turned
into tax credits (DTA) and the DTA fee.

Non-normative commi of this file:

@nonnormativo tu_imposte_redditi 278 7 only allows a ministerial decree to set implementing modalities
@nonnormativo tu_imposte_redditi 280 12 only delegates implementing rules to a provvedimento of the Agenzia
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteC
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.VocC

namespace Cooperative

/-- Kinds of cooperatives for artt. 269–270. -/
inductive TipoCoop
  | agricolaOPiccolaPesca
  | consorzioAgrario
  | consumo
  | altra
  deriving DecidableEq, Repr

/-! ## Art. 269 — Mutualita' prevalente -/

/-- @fonte tu_imposte_redditi 269 1
For cooperatives with prevailing mutuality on the Albo, art. 263 c. 1 does
not apply to a) 20 % of net profit (agricultural and small fishing), b) 40 %
(others), c) 50 % (consorzi agrari), d) 65 % (consumer cooperatives), save
artt. 263 c. 3, 266 c. 2, 267 c. 2. Returns the taxable share in percent. -/
def quotaTassataPrevalente : TipoCoop → Int
  | .agricolaOPiccolaPesca => 20
  | .altra => 40
  | .consorzioAgrario => 50
  | .consumo => 65

/-! ## Art. 270 — Mutualita' non prevalente -/

/-- @fonte tu_imposte_redditi 270 1
From the year in progress at 31 Dec 2004, for cooperatives without prevailing
mutuality art. 263 c. 1 is limited to 30 % of net profit (23 % for consumer
cooperatives) if allocated to an indivisible statutory reserve; art. 263 c. 3
(10 % of the allocation to the minimum reserve stays taxed) still applies. Returns the exempt share in
percent. -/
def quotaEsenteNonPrevalente (t : TipoCoop) (riservaStatutariaIndivisibile : Bool) : Int :=
  if !riservaStatutariaIndivisibile then 0
  else if t == .consumo then 23 else 30

/-- Taxable profit of a cooperative, given the amount actually allocated to
indivisible reserves and, within it, to the compulsory minimum reserve
(art. 263 cc. 1, 3; artt. 269–270). Of the exempt amount, 10 % of the
minimum-reserve allocation stays taxed (art. 263 c. 3, recalled by both
artt. 269 and 270). With the legal 30 % allocation this gives 43 % taxed
for an «altra» prevailing-mutuality cooperative and 73 % without
prevailing mutuality. -/
def utileTassato (prevalente : Bool) (t : TipoCoop) (utileNetto accantonatoIndivisibile
    destinatoRiservaMinima : Euro) (riservaStatutaria : Bool) : Euro :=
  let minimoTassato := if prevalente then pct utileNetto (quotaTassataPrevalente t) 100 else 0
  let esenteMax := if prevalente then utileNetto - minimoTassato
                   else pct utileNetto (quotaEsenteNonPrevalente t riservaStatutaria) 100
  let esente := min (max 0 accantonatoIndivisibile) esenteMax
  let esente := max 0 (esente - pct (max 0 destinatoRiservaMinima) 10 100)
  utileNetto - esente

theorem coop_altra : utileTassato true .altra 1000 1000 300 true = 430 := by decide
theorem coop_non_prev : utileTassato false .altra 1000 1000 300 true = 730 := by decide

/-! ## Art. 271 — Agricole e piccola pesca -/

/-- @fonte tu_imposte_redditi 271 1
IRES-exempt: income of agricultural cooperatives from breeding with feed «per
almeno un quarto» from members' land, and from handling, processing and sale
of produce and animals contributed mainly by members. -/
def esenteAgricola (mangimiDaSoci mangimiTotali : Euro) (allevamento : Bool)
    (trasformazioneProdottiPrevalentementeDeiSoci : Bool) : Bool :=
  (allevamento && 4 * mangimiDaSoci ≥ mangimiTotali) || trasformazioneProdottiPrevalentementeDeiSoci

/-- @fonte tu_imposte_redditi 271 2
Income of small-fishing cooperatives (professional sea fishing only with
category 3-4 vessels, or inland fishing) is IRES-exempt. -/
def piccolaPesca (soloNaviCat3o4 acqueInterne : Bool) : Bool := soloNaviCat3o4 || acqueInterne

/-- @fonte tu_imposte_redditi 271 3
Cc. 1, 2 do not apply to the 20 % share of art. 269 c. 1 a) (it stays taxed).
@parziale the interplay with art. 269 a) is approximated by subtracting the 20 % share of net profit from the exempt income -/
def redditoEsente (redditoQualificato utileNetto : Euro) : Euro :=
  max 0 (redditoQualificato - pct utileNetto 20 100)

/-! ## Art. 272 — Produzione e lavoro -/

/-- @fonte tu_imposte_redditi 272 1
IRES-exempt if wages to members working continuously (with c. 3 top-ups) are
at least 50 % of all other costs except raw materials; halved if between 25 %
and 50 %. Returns the IRES due. -/
def ires (retribuzioniSoci altriCosti : Euro) (iresOrdinaria : Euro) : Euro :=
  if 2 * retribuzioniSoci ≥ altriCosti then 0
  else if 4 * retribuzioniSoci ≥ altriCosti then iresOrdinaria / 2
  else iresOrdinaria

/-- @fonte tu_imposte_redditi 272 2
For production cooperatives, c. 1 requires the members to meet all the
requirements of art. 23 D.Lgs.C.P.S. 1577/1947 for labour-cooperative members. -/
def requisitiSoci (cooperativaDiProduzione sociConRequisitiArt23 : Bool) : Bool :=
  !cooperativaDiProduzione || sociConRequisitiArt23

/-- @fonte tu_imposte_redditi 272 3
Wage top-ups to member workers are deductible «fino al limite dei salari
correnti aumentati del 20 per cento». Returns the deductible amount. -/
def integrazioneDeducibile (retribuzione integrazione salarioCorrente : Euro) : Euro :=
  max 0 (min integrazione (salarioCorrente + pct salarioCorrente 20 100 - retribuzione))

/-- @fonte tu_imposte_redditi 272 4
Cc. 1-3 apply only to the taxable income arising from the non-deductibility
of IRAP. -/
def baseAgevolata (redditoDaIndeducibilitaIRAP : Euro) : Euro := redditoDaIndeducibilitaIRAP

/-- IRES of a production-and-labour cooperative combining cc. 1 and 4: the
c. 1 exemption or halving reaches only the part of the taxable income that
derives from the non-deductibility of IRAP; the rest is taxed ordinarily.
`aliquota` is the IRES rate. -/
def iresDovuta (retribuzioniSoci altriCosti redditoImponibile redditoDaIndeducibilitaIRAP : Euro)
    (aliquota : Frazione) : Euro :=
  let agevolato := min (max 0 redditoImponibile) (max 0 (baseAgevolata redditoDaIndeducibilitaIRAP))
  quota (redditoImponibile - agevolato) aliquota +
    ires retribuzioniSoci altriCosti (quota agevolato aliquota)

theorem lavoro_c4 : iresDovuta 60 100 1000 200 (24, 100) = 192 := by decide

/-! ## Art. 273 — Cooperative sociali -/

/-- @fonte tu_imposte_redditi 273 1
Artt. 269, 271 c. 3 and 272 c. 4 do not apply to social cooperatives (L.
381/1991); the exemption and deductibility of art. 265 cc. 1-2 stay. -/
def limitazioniApplicabili (cooperativaSociale : Bool) : Bool := !cooperativaSociale

/-! ## Art. 274 — Condizioni -/

/-- @fonte tu_imposte_redditi 274 1
The benefits of artt. 266 c. 1, 267 c. 3, 271 c. 1, 272 cc. 1-3 apply to
cooperatives governed by mutuality principles and entered in the register. -/
def agevolazioniSpettanti (mutualita iscrittaAlbo : Bool) : Bool := mutualita && iscrittaAlbo

/-- @fonte tu_imposte_redditi 274 2
Mutuality holds when the statutes expressly and unalterably contain the
clauses of art. 2514 c.c. and these were observed in the period and the five
before (or since the statutes were approved). -/
def mutualita (clausoleStatutarie : Bool) (osservateNegliAnni : List Bool) (anniDaStatuto : Nat) : Bool :=
  clausoleStatutarie && (osservateNegliAnni.take (min 6 (anniDaStatuto + 1))).all id

/-- @fonte tu_imposte_redditi 274 3
The conditions are checked by the tax administration «sentiti gli organi di
vigilanza» (art. 1 c. 2 D.Lgs. 220/2002). -/
def accertamentoValido (sentitiOrganiVigilanza : Bool) : Bool := sentitiOrganiVigilanza

/-! ## Art. 275 — Confidi -/

/-- @fonte tu_imposte_redditi 275 1
Contributions under art. 13 cc. 22-23 DL 269/2003 and other contributions to
interconsortium or central guarantee funds are not income of the managing
companies, and are deductible by the confidi or other payers in the year of
accrual. -/
def redditoGestore (altriRedditi _contributiFondi : Euro) : Euro := altriRedditi

def deducibileErogante (contributi : Euro) : Euro := contributi

/-- @fonte tu_imposte_redditi 275 2
«i confidi, comunque costituiti, si considerano enti commerciali». -/
def tipoConfidi : TipoSoggetto := .enteCommerciale

/-- @fonte tu_imposte_redditi 275 3
Operating surpluses in reserves are taxed in the year the reserve is used for
purposes other than covering losses or increasing the fund or capital;
business income is computed without the upward adjustments of part I title I
chapter VI and title II chapter II. -/
def tassatoAllUtilizzo (utilizzo : Euro) (perPerditeOAumentoCapitale : Bool) : Euro :=
  if perPerditeOAumentoCapitale then 0 else utilizzo

/-- @fonte tu_imposte_redditi 275 4
Members' shares and contributions are contribution charges under art. 108
c. 5; for the entities of art. 13 c. 10 DL 269/2003 the deduction is capped at
2 % of declared business income (further deductions saved). -/
def deducibileArt13c10 (contributi redditoImpresa : Euro) : Euro :=
  min contributi (pct redditoImpresa 2 100)

/-- @fonte tu_imposte_redditi 275 5
Transformations and mergers of confidi under art. 13 cc. 38-43 DL 269/2003
«non danno luogo in nessun caso a recupero di tassazione» of tax-suspended
funds. -/
def recuperoFondiSospensione (operazioneArt13c38_43 : Bool) (fondi : Euro) : Euro :=
  if operazioneArt13c38_43 then 0 else fondi

end Cooperative

/-! ## Art. 276 — Cambiamento dei principi contabili -/
namespace A276

/-- @fonte tu_imposte_redditi 276 1
«Le disposizioni del presente articolo si applicano alle seguenti
fattispecie» a)–g): exactly the constructors below. -/
inductive Fattispecie
  | a_primaApplicazioneIAS | b_variazioneIAS | c_daIASANazionali | d_variazionePrincipiNazionali
  | e_cambioObblighiPerDimensioni | f_microImpreseArt92 | g_operazioniStraordinarieNeutrali
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 276 2
Items in the accounts of that year count for tax under the new standards
(art. 92); but past operations differently qualified, classified or timed
keep the old tax rules if the new treatment is inconsistent with the
deductions or taxation already applied. -/
def regolaApplicabile (operazionePregressa trattamentoNonCoerente : Bool) : String :=
  if operazionePregressa && trattamentoNonCoerente then "disciplina previgente" else "nuovi principi (art. 92)"

/-- @fonte tu_imposte_redditi 276 3
Higher or lower values from revaluing assets and liabilities in these cases
«non assumono rilevanza fiscale al momento della loro rilevazione
contabile». -/
def rilevanzaImmediata (_maggioreOMinoreValore : Euro) : Euro := 0

/-- @fonte tu_imposte_redditi 276 4
Art. 4 DM 8 June 2011 applies anyway. -/
def rinvioDM2011 : String := "DM 8 giugno 2011, art. 4"

/-- @fonte tu_imposte_redditi 276 5
Taxpayers «possono riallineare», for IRES, IRAP and surcharges, the
divergences arising under cc. 1-4, under art. 277. -/
def riallineabile (divergenzaDaCommi1_4 strutturale : Bool) : Bool := divergenzaDaCommi1_4 && !strutturale

/-- Kinds of divergence (c. 6). -/
inductive Divergenza
  | operazionePregressaDiversamenteTrattata
  | maggioreOMinoreValore
  /-- c. 7: definitive non-recognition of the accounting criteria -/
  | strutturale
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 276 6
Divergences are those from past operations treated differently than under
the previous regime, and higher/lower asset or liability values against tax
values. -/
def eDivergenza : Divergenza → Bool
  | .strutturale => false
  | _ => true

/-- @fonte tu_imposte_redditi 276 7
The article «non si applica alle divergenze strutturali», those due to the
definitive non-recognition for tax of the accounting criteria. -/
def applicabile (d : Divergenza) : Bool := d != .strutturale

inductive Imposta | ires | irap
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 276 8
Cc. 1-7 also apply, as compatible, to the IRAP base (not only to IRES). -/
def commiApplicabili : Imposta → List Nat
  | .ires => [1, 2, 3, 4, 5, 6, 7]
  | .irap => [1, 2, 3, 4, 5, 6, 7]

/-- @fonte tu_imposte_redditi 276 9
Divergences are taken «distintamente» for IRES and IRAP: separate amounts. -/
structure DivergenzeSeparate where
  ires : Euro
  irap : Euro

end A276

/-! ## Art. 277 — Riallineamento -/
namespace A277

/-- @fonte tu_imposte_redditi 277 1
Realignment of all positive and negative divergences (not structural) at the
start or arising in the period (or at the effective date of c. 1 g)
operations): a positive algebraic sum is taxed separately at ordinary IRES
and IRAP rates (with surcharges), paid with the balance; a negative one is
deducted in equal shares over the longest residual life of the items «e,
comunque, in misura non inferiore a dieci periodi d'imposta». Returns
(tax, yearly deduction). -/
def globale (sommaAlgebrica : Euro) (aliquotaOrdinaria : Frazione) (durataResidua : Nat) : Euro × Euro :=
  if sommaAlgebrica ≥ 0 then (quota sommaAlgebrica aliquotaOrdinaria, 0)
  else (0, (-sommaAlgebrica) / (max 10 durataResidua))

theorem negativo_dieci : globale (-1000) (24, 100) 3 = (0, 100) := by decide

/-- @fonte tu_imposte_redditi 277 2
Alternatively, realignment item by item (excluding structural divergences and
values that already coincide at year end): each positive balance bears a
substitute tax of 18 % (IRES) and 3 % (IRAP) plus surcharges and the regional
IRAP differential; a negative balance «non e' deducibile». Returns the
substitute tax on one balance. -/
def singola (saldo : Euro) (maggiorazioniIres differenzialeIrap : Frazione) : Euro :=
  if saldo ≤ 0 then 0
  else pct saldo 18 100 + pct saldo 3 100 + quota saldo maggiorazioniIres + quota saldo differenzialeIrap

/-- @fonte tu_imposte_redditi 277 3
Without the c. 1 realignment, higher values on fixed assets from c. 1 g)
operations can be recognised «esclusivamente ai sensi dell'articolo 176,
comma 4». -/
def viaRiconoscimento (riallineamentoComma1 : Bool) : String :=
  if riallineamentoComma1 then "art. 277 c. 1" else "art. 176 c. 4"

/-- @fonte tu_imposte_redditi 277 4
Income-tax rules for liquidation, assessment, collection, litigation and
penalties. -/
def disciplina : Disciplina := .imposteSuiRedditi

end A277

/-! ## Art. 278 — DTA convertibili in crediti d'imposta -/
namespace A278

/-- @fonte tu_imposte_redditi 278 1
DTAs on undeducted loan write-downs (art. 115 c. 3; IRAP artt. 6 c. 1 c-bis,
7 c. 1 b-bis D.Lgs. 446/1997) and on goodwill and intangibles deductible over
several periods «sono trasformate in crediti d'imposta qualora nel bilancio
individuale … venga rilevata una perdita d'esercizio». -/
def trasformazioneAttivata (perditaEsercizio : Euro) : Bool := perditaEsercizio > 0

/-- @fonte tu_imposte_redditi 278 2
From the approval of the accounts, the amount converted is the loss × (DTA /
(capital + reserves)); the corresponding negative components stop being
deductible from the period in progress at approval. -/
def importoTrasformato (perdita dta capitaleERiserve : Euro) : Euro :=
  if perdita ≤ 0 then 0 else min dta (quota perdita (dta, capitaleERiserve))

theorem esempio_dta : importoTrasformato 100 50 500 = 10 := by decide

/-- @fonte tu_imposte_redditi 278 3
The DTA share relating to tax losses (art. 93) from those components «e'
trasformata per intero» from the filing of the return; the carried-forward
loss is reduced by the components behind the converted DTA. Returns
(credit, residual loss to carry forward). -/
def daPerditaFiscale (dtaQuotaPerdita perditaFiscale componentiConvertiti : Euro) : Euro × Euro :=
  (dtaQuotaPerdita, max 0 (perditaFiscale - componentiConvertiti))

/-- @fonte tu_imposte_redditi 278 4
With a negative IRAP net production value, the DTA share relating to the
components behind it is converted in full from the IRAP return filing. -/
def daValoreProduzioneNegativo (vpn dtaQuota : Euro) : Euro := if vpn < 0 then dtaQuota else 0

/-- @fonte tu_imposte_redditi 278 5
Cc. 1-4 also apply to liquidation and insolvency accounts; a final account
with positive net equity on cessation converts all DTAs; voluntary
liquidations are subject to art. 10-bis L. 212/2000 (abuse of law). -/
def bilancioFinale (patrimonioNetto dtaTotali : Euro) : Euro := if patrimonioNetto > 0 then dtaTotali else 0

/-- @fonte tu_imposte_redditi 278 6
The credit bears no interest; may be set off without limit (art. 3 TU
versamenti) or sold at face value (art. 86); it is shown in the return, not
taxable for IRES or IRAP; any residue after set-off is refundable. Returns
(set off, refunded). -/
def utilizzoCredito (credito debitiCompensabili : Euro) : Euro × Euro :=
  let c := min credito (max 0 debitiCompensabili)
  (c, credito - c)

def interessi : Euro := 0

end A278

/-! ## Art. 279 — Blocco della trasformazione -/
namespace A279

/-- @fonte tu_imposte_redditi 279 1
Art. 278 cc. 1, 3, 4, 5 do not apply to DTAs on goodwill and intangibles first
booked from the accounts of the year in progress at 27 June 2015. -/
def trasformabile (avviamentoOImmateriali : Bool) (annoPrimaIscrizione : Nat) : Bool :=
  !(avviamentoOImmateriali && annoPrimaIscrizione ≥ 2015)

end A279

/-! ## Art. 280 — Canone DTA -/
namespace A280

/-- @fonte tu_imposte_redditi 280 1
Firms subject to art. 278 may opt to keep conversion on the DTA amount of
c. 2, irrevocably, from 1 Jan 2016 with the first payment, for years from the
one in progress at 31 Dec 2016 to the one at 31 Dec 2030, paying an annual
fee deductible in the year paid. -/
def periodoCanone (anno : Nat) : Bool := anno ≥ 2016 && anno ≤ 2030

/-- @fonte tu_imposte_redditi 280 3
DTA base = (eligible DTAs at year end − those at end of the year in progress
at 31 Dec 2007) + DTAs converted into credits. -/
def baseDTA (dtaFine dta2007 dtaTrasformate : Euro) : Euro := dtaFine - dta2007 + dtaTrasformate

/-- @fonte tu_imposte_redditi 280 4
Taxes paid: IRES and surcharges from 2008, IRAP from 2013, and the
substitute taxes of art. 15 cc. 10-10-ter DL 185/2008 and art. 176 c. 4 paid
from 2008 to 2014. -/
def impostePagate (iresDal2008 irapDal2013 sostitutive2008_2014 : Euro) : Euro :=
  iresDal2008 + irapDal2013 + sostitutive2008_2014

/-- @fonte tu_imposte_redditi 280 2
Fee = 1.5 % of (DTA base − taxes paid) at the end of the previous year. -/
def canone (dta imposte : Euro) : Euro := pct (max 0 (dta - imposte)) 15 1000

/-- @fonte tu_imposte_redditi 280 5
If taxes paid exceed the DTA base, «il canone non e' dovuto». -/
theorem nessunCanone : canone 100 200 = 0 := by decide

def canoneDovuto (dta imposte : Euro) : Bool := imposte < dta

/-- @fonte tu_imposte_redditi 280 6
In a tax group, taxes paid = IRES paid by the member or as head, surcharges,
IRAP and substitute taxes of the participating firms; DTAs = sum of each
participating firm's c. 3 amount. -/
def consolidato (dtaPartecipanti impostePartecipanti : List Euro) : Euro :=
  canone (somma dtaPartecipanti) (somma impostePartecipanti)

/-- @fonte tu_imposte_redditi 280 7
Paid each year by the balance deadline of the previous period (first year by
31 July 2016, without art. 17 c. 2 DPR 435/2001); in a tax group, by the head
company. -/
def versante (inConsolidato : Bool) : String := if inConsolidato then "consolidante" else "impresa"

def termine : Termine := .saldoImposteRedditi

/-- @fonte tu_imposte_redditi 280 8
Firms that grew their DTAs through mergers or demergers from 2008 also count
the 2007 DTAs, converted DTAs and taxes paid of the merged or demerged
companies. -/
def baseConFusioni (dtaFine dta2007Propria dta2007Incorporate trasformate trasformateIncorporate : Euro) : Euro :=
  dtaFine - (dta2007Propria + dta2007Incorporate) + trasformate + trasformateIncorporate

/-- @fonte tu_imposte_redditi 280 9
From the year after 2015, firms that did not opt and then merge or receive a
demerger may opt «entro un mese dalla chiusura dell'esercizio» in which the
operation takes effect. -/
def opzioneTardivaAmmessa (operazioneStraordinaria : Bool) (mesiDallaChiusura : Nat) : Bool :=
  operazioneStraordinaria && mesiDallaChiusura ≤ 1

/-- @fonte tu_imposte_redditi 280 10
Without the option, art. 278 applies to DTAs reduced by the positive c. 2
difference; in a tax group the difference is split in proportion to the
members' DTAs. -/
def dtaConvertibiliSenzaOpzione (dtaBilancio dta imposte : Euro) : Euro :=
  dtaBilancio - max 0 (dta - imposte)

/-- @fonte tu_imposte_redditi 280 11
Income-tax rules for assessment, penalties, collection and litigation of the
fee. -/
def disciplina : Disciplina := .imposteSuiRedditi

end A280

end LeanLeggi.Codice.ImposteRedditi.ParteC
