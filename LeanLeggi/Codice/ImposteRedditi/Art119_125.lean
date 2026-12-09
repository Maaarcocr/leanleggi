import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), IRES: artt. 119–125
Valuations, insurers, derivatives, bank debt-equity swaps, Banca d'Italia,
tax transparency.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 119 — Norme generali sulle valutazioni -/
namespace A119

/-- Elements of an asset's cost. -/
structure Costo where
  acquisto : Euro
  oneriAccessori : Euro
  interessiCapitalizzatiPerLegge : Euro
  costiIndirettiFabbricazione : Euro
  interessiCostruzioneImmobiliMerce : Euro
  /-- revaluation gains booked (c): excluded unless by law not taxable) -/
  rivalutazioniIscritte : Euro
  rivalutazioniNonImponibiliPerLegge : Euro

/-- Kind of good for art. 119 c. 1 b). -/
inductive Bene | strumentale | prodotto | immobileMerce | altro
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 119 1 a
«il costo e' assunto al lordo delle quote di ammortamento gia' dedotte»
@fonte tu_imposte_redditi 119 1 b
direct ancillary costs included, interest and overheads excluded; but interest
capitalised by law on capital goods, indirect manufacturing costs, and
interest on loans for building real estate held for sale are included
@fonte tu_imposte_redditi 119 1 c
revalued goods (other than art. 94 c. 1 a), b), e)) exclude booked gains,
unless non-taxable by law. Returns the fiscal cost (gross of depreciation). -/
def costoFiscale (b : Bene) (c : Costo) (beneArt94abe : Bool) (includeCostiIndiretti : Bool) : Euro :=
  c.acquisto + c.oneriAccessori
  + (if b == .strumentale then c.interessiCapitalizzatiPerLegge else 0)
  + (if b == .prodotto && includeCostiIndiretti then c.costiIndirettiFabbricazione else 0)
  + (if b == .immobileMerce then c.interessiCostruzioneImmobiliMerce else 0)
  + (if beneArt94abe then c.rivalutazioniIscritte else c.rivalutazioniNonImponibiliPerLegge)

/-- @fonte tu_imposte_redditi 119 1 d
The cost of shares and similar instruments excludes booked write-ups and
write-downs, which do not enter income.
@fonte tu_imposte_redditi 119 2 a
IAS adopters: d) only for shares that are fixed assets under art. 94 c. 4.
Returns whether a booked valuation change of shares is ignored for tax. -/
def valutazioneAzioniIrrilevante (ias immobilizzazioneArt94c4 : Bool) : Bool :=
  !ias || immobilizzazioneArt94c4

/-- @fonte tu_imposte_redditi 119 1 e
Fixed-income financial fixed assets: the difference between purchase cost and
redemption value «concorre a formare il reddito per la quota maturata
nell'esercizio». -/
def quotaScarto (costoAcquisto valoreRimborso : Euro) (giorniEsercizio giorniResidui : Int) : Euro :=
  if giorniResidui = 0 then 0 else (valoreRimborso - costoAcquisto) * giorniEsercizio / giorniResidui

/-- @fonte tu_imposte_redditi 119 2 b
IAS adopters: shares held less than the art. 96 c. 1 a) period but meeting the
other requirements have their cost reduced by the excluded part of dividends
received while held. -/
def costoRidotto (costo dividendiEsclusi : Euro) (mesiPossesso : Nat) (altriRequisiti : Bool) : Euro :=
  if mesiPossesso < 12 && altriRequisiti then costo - dividendiEsclusi else costo

/-- @fonte tu_imposte_redditi 119 3
IAS adopters: valuation components of liabilities under IAS «assumono
rilievo anche ai fini fiscali». -/
def valutazionePassivitaIas (ias : Bool) (componente : Euro) : Euro := if ias then componente else 0

/-- @fonte tu_imposte_redditi 119 4
Normal value and foreign-currency items follow art. 9, but items received or
paid earlier are valued at that date; foreign PE balances are converted at
the accounting rate and the differences on balances do not enter income;
systematic foreign-currency firms may keep multi-currency books. -/
def dataCambio (dataCompetenza : Giorno) (dataIncassoOPagamento : Option Giorno) : Giorno :=
  match dataIncassoOPagamento with
  | some d => if d < dataCompetenza then d else dataCompetenza
  | none => dataCompetenza

/-- @fonte tu_imposte_redditi 119 5
Valuation components of crypto-assets at the period end «non concorrono alla
formazione del reddito», whatever the P&L treatment. -/
def valutazioneCripto (_componente : Euro) : Euro := 0

/-- @fonte tu_imposte_redditi 119 6
Income under art. 99 and the negative items of artt. 111 cc. 1, 11, 113, 115,
116 cc. 1–2 «sono ragguagliati alla durata dell'esercizio» if not 12 months. -/
def ragguaglio (importoAnnuo : Euro) (mesiEsercizio : Nat) : Euro := importoAnnuo * mesiEsercizio / 12

/-- @fonte tu_imposte_redditi 119 7
A total or partial change of valuation criteria must be communicated in the
return or an annex. -/
def obbligoComunicazioneCriteri (criteriMutati : Bool) : Bool := criteriMutati

/-- @fonte tu_imposte_redditi 119 8
Transfer pricing: transactions with controlling, controlled or sister
non-resident companies are taken at arm's-length conditions «se ne deriva un
aumento del reddito»; a decrease only under art. 116 TU adempimenti.
@parziale the ministerial guidelines are not modelled -/
def transferPricing (redditoDichiarato redditoArmLength : Euro) (diminuzioneAmmessaArt116 : Bool) : Euro :=
  if redditoArmLength > redditoDichiarato then redditoArmLength
  else if diminuzioneAmmessaArt116 then redditoArmLength else redditoDichiarato

/-- @fonte tu_imposte_redditi 119 9
An office adjustment of valuations «ha effetto anche per gli esercizi
successivi»; the office must adjust those too. -/
def valoreIniziale (valoreRettificatoUfficio : Option Euro) (valoreDichiarato : Euro) : Euro :=
  valoreRettificatoUfficio.getD valoreDichiarato

/-- @fonte tu_imposte_redditi 119 10
Monthly exchange rates are set by the Agenzia (Banca d'Italia opinion) by the
following month; alternative rates of independent international providers
used in the accounts are allowed if publicly verifiable. -/
def cambioMensile (cambioAgenzia : Int) (cambioAlternativo : Option Int) (pubblicoVerificabile : Bool) : Int :=
  match cambioAlternativo with
  | some c => if pubblicoVerificabile then c else cambioAgenzia
  | none => cambioAgenzia

/-- @fonte tu_imposte_redditi 119 11
Costs from executed transactions with firms in non-cooperative jurisdictions
(EU list, annex I) are deductible «nei limiti del loro valore normale».
@fonte tu_imposte_redditi 119 12
Not when the resident proves effective economic interest and execution; such
costs are shown separately in the return; the office must first give 90 days
to provide the proof.
@fonte tu_imposte_redditi 119 13
Not for transactions with CFC-regime subjects (art. 186).
@fonte tu_imposte_redditi 119 14
Also for services of professionals domiciled there. Returns the deductible
amount. -/
def costiBlacklist (spesa valoreNormale : Euro) (giurisdizioneNonCooperativa provaInteresseEconomico
    soggettoCfc : Bool) : Euro :=
  if giurisdizioneNonCooperativa && !provaInteresseEconomico && !soggettoCfc then min spesa valoreNormale
  else spesa

/-- Days given to the taxpayer before the assessment (c. 12). -/
def terminePerProve : Nat := 90

/-- @fonte tu_imposte_redditi 119 15
Online advertising companies must use, for c. 8 transactions, profit
indicators other than those applicable to the costs of their activity, save
an advance pricing agreement (art. 115 TU adempimenti). -/
def indicatoreCostPlusAmmesso (pubblicitaOnline accordoPreventivo : Bool) : Bool :=
  !pubblicitaOnline || accordoPreventivo

end A119

/-! ## Art. 120 — Imprese di assicurazioni -/
namespace A120

/-- @fonte tu_imposte_redditi 120 1
The change in mandatory technical reserves enters income «fino alla misura
massima stabilita a norma di legge». -/
def variazioneRiserve (variazione massimoLegale : Euro) : Euro := min variazione massimoLegale

/-- @fonte tu_imposte_redditi 120 2
Life reserves: the change counts in the ratio of taxable revenues to total
revenues (including exempt dividends and pex gains), the ratio being «non
inferiore al 95 per cento e non superiore al 98,5 per cento». Ratio in
thousandths. -/
def rapportoVita (ricaviImponibili ricaviTotali : Euro) : Int :=
  let r := if ricaviTotali = 0 then 1000 else ricaviImponibili * 1000 / ricaviTotali
  max 950 (min 985 r)

def variazioneVita (variazione ricaviImponibili ricaviTotali : Euro) : Euro :=
  variazione * rapportoVita ricaviImponibili ricaviTotali / 1000

/-- @fonte tu_imposte_redditi 120 3
Dividends, write-ups/downs on shares and pex gains/losses on investments for
unit-linked policyholders bearing the risk enter income in full; for art.
185 dividends count in the art. 98 taxable amount. -/
def unitLinked (importo : Euro) (rischioAssicurati : Bool) (quotaImponibileOrdinaria : Euro) : Euro :=
  if rischioAssicurati then importo else quotaImponibileOrdinaria

/-- @fonte tu_imposte_redditi 120 4
Non-life claims reserve: the long-term component (75 % of the reserve change)
is deductible «in quote costanti nell'esercizio … e nei quattro successivi».
Returns (deduction now, each of the next four years). -/
def riservaSinistri (variazione : Euro) : Euro × Euro :=
  let lungo := pct variazione 75 100
  let q := lungo / 5
  (variazione - lungo + q, q)

/-- @fonte tu_imposte_redditi 120 5
Residual quotas of the pre-25.6.2008 claims reserve changes (part exceeding
60 %) not yet deducted are deducted in equal parts up to the 18th year after
formation. -/
def quotaResidua (residuo : Euro) (anniRimanentiFinoAl18 : Nat) : Euro :=
  if anniRimanentiFinoAl18 = 0 then residuo else residuo / anniRimanentiFinoAl18

/-- @fonte tu_imposte_redditi 120 6
Composite insurers value securities «separatamente» for life and non-life. -/
def valutazioneSeparata (dannieVita : Bool) : Bool := dannieVita

/-- @fonte tu_imposte_redditi 120 7
Commissions on multi-year contracts: equal parts in the year and the next
two; life contracts: wholly in the year; if booked as assets covering
reserves, within the premium loadings and over at most the contract term,
max ten years. Returns the number of years of spreading. -/
def anniProvvigioni (vita iscritteAttivoRiserve : Bool) (durataContratto : Nat) : Nat :=
  if iscritteAttivoRiserve then min durataContratto 10
  else if vita then 1 else 3

end A120

/-! ## Art. 121 — Strumenti finanziari derivati -/
namespace A121

/-- How the year-end value is set (c. 2). -/
inductive Valore
  | a_quotazione (ultima : Euro)
  | b_titoli (valoreArt103 : Euro)
  | c_valute (cambioPronti cambioTermine : Euro) (aTermine : Bool)
  | d_altro (valoreArt9c4c : Euro)

def valoreChiusura : Valore → Euro
  | .a_quotazione v => v
  | .b_titoli v => v
  | .c_valute p t termine => if termine then t else p
  | .d_altro v => v

/-- @fonte tu_imposte_redditi 121 1
Valuation components of derivatives at year-end enter income.
@fonte tu_imposte_redditi 121 2
Negative components are capped at the drop in value from inception or the
previous year-end to year-end, with the year-end value:
@fonte tu_imposte_redditi 121 2 a
last price for listed futures;
@fonte tu_imposte_redditi 121 2 b
for securities contracts, art. 103 c. 4 «lettere a) e b)»;
@fonte tu_imposte_redditi 121 2 c
spot or forward exchange rate for currency deals;
@fonte tu_imposte_redditi 121 2 d
otherwise art. 9 c. 4 c).
@fonte tu_imposte_redditi 121 3
IAS and civil-code (non-micro) preparers: negative components booked under
the standards count. Returns the relevant negative component (positive
number). -/
def componenteNegativo (imputato valoreIniziale : Euro) (v : Valore) (principiContabili : Bool) : Euro :=
  if principiContabili then imputato else min imputato (max 0 (valoreIniziale - valoreChiusura v))

/-- @fonte tu_imposte_redditi 121 4
Hedging derivatives follow the rules of the hedged (or hedging) item.
@fonte tu_imposte_redditi 121 5
Interest-rate hedges: specific ones follow interest accrual; portfolio ones
the contract term.
@fonte tu_imposte_redditi 121 6
Hedge status follows the correct application of the accounting standards. -/
inductive Regime | valutazione | comeElementoCoperto | criterioInteressi | durataContratto
  deriving DecidableEq

def regime (copertura suInteressi specifica : Bool) : Regime :=
  if !copertura then .valutazione
  else if suInteressi then (if specifica then .criterioInteressi else .durataContratto)
  else .comeElementoCoperto

end A121

/-! ## Art. 122 — Partecipazioni acquisite per il recupero di crediti bancari -/
namespace A122

/-- Facts for the option of art. 122. -/
structure Recupero where
  /-- a) acquisition for credit recovery: convenience, timing, and, for direct
  holdings in the debtor, activity limited to realising its assets -/
  aRecuperoMotivato : Bool
  /-- b) debt-equity conversion: temporary difficulty, reasonable recovery,
  convenience, plan by several intermediaries with a high share of exposure -/
  bConversioneMotivata : Bool
  conversione : Bool

/-- @fonte tu_imposte_redditi 122 1
Intermediaries may opt out of art. 96 for holdings acquired for credit
recovery or from conversion of credits to firms in temporary difficulty.
@fonte tu_imposte_redditi 122 2 a
@fonte tu_imposte_redditi 122 2 b
Conditions of the option. -/
def opzioneAmmessa (r : Recupero) : Bool :=
  if r.conversione then r.bConversioneMotivata else r.aRecuperoMotivato

/-- @fonte tu_imposte_redditi 122 3
The option implies giving up, for the investee, the options of sections III
and IV (group taxation) and art. 124 while the holding lasts. -/
def opzioniGruppoConsentite (opzione122 : Bool) : Bool := !opzione122

/-- @fonte tu_imposte_redditi 122 4
For artt. 110 c. 9 and 115, the original creditors treat the holdings (and
those subscribed by rights) as the credits extinguished or converted,
provided the credits' value is transferred to the shares. -/
def equiparazioneCrediti (r : Recupero) (opzione valoreTrasferito : Bool) : Bool :=
  opzione && opzioneAmmessa r && valoreTrasferito

/-- @fonte tu_imposte_redditi 122 5
Intermediaries may ask a ruling (art. 11 c. 1 e) l. 212/2000) stating cc. 2–3
conditions.
@fonte tu_imposte_redditi 122 6
Without a favourable ruling, those not applying art. 96 must report the
essential elements in the return. -/
def obbligoSegnalazione (nonApplicaArt96 interpelloPositivo : Bool) : Bool :=
  nonApplicaArt96 && !interpelloPositivo

end A122

/-! ## Art. 123 — Banca d'Italia -/
namespace A123

/-- @fonte tu_imposte_redditi 123 1
For the Banca d'Italia, accounts drawn under ECB/SEBC rules are relevant and
«non si tiene conto degli utili e dei proventi da versare allo Stato».
@fonte tu_imposte_redditi 123 2
Artt. 119 c. 4 third period, 115 cc. 3 and 5, and 121 apply. -/
def redditoBancaItalia (risultatoBilancioSEBC utiliDaVersareAlloStato : Euro) : Euro :=
  risultatoBilancioSEBC - utiliDaVersareAlloStato

end A123

/-! ## Art. 124 — Opzione per la trasparenza fiscale -/
namespace A124

/-- A partner of the transparent company. -/
structure Socio where
  /-- art. 82 c. 1 a) company -/
  societaDiCapitali : Bool
  /-- voting share and profit share, in thousandths -/
  votiMillesimi : Nat
  utiliMillesimi : Nat
  /-- enjoys a reduced IRES rate -/
  aliquotaRidotta : Bool
  residente : Bool
  /-- c. 2: withholding due on dividends paid to it -/
  ritenutaSuiDividendi : Bool

/-- @fonte tu_imposte_redditi 124 1
The investee (art. 82 c. 1 a)) may opt if all partners are art. 82 c. 1 a)
companies each with votes and profit share «non inferiore al 10 per cento e
non superiore al 50 per cento», continuously from the first day of the
period until the end of the option; not if
@fonte tu_imposte_redditi 124 1 a
partners enjoy a reduced IRES rate, or
@fonte tu_imposte_redditi 124 1 b
the investee opted for artt. 126 or 137.
@fonte tu_imposte_redditi 124 2
Non-resident partners: only if no withholding on dividends. -/
def ammessa (soci : List Socio) (consolidato requisitiContinui : Bool) : Bool :=
  !soci.isEmpty && requisitiContinui && !consolidato &&
  soci.all fun s =>
    s.societaDiCapitali && 100 ≤ s.votiMillesimi && s.votiMillesimi ≤ 500 &&
    100 ≤ s.utiliMillesimi && s.utiliMillesimi ≤ 500 && !s.aliquotaRidotta &&
    (s.residente || !s.ritenutaSuiDividendi)

/-- @fonte tu_imposte_redditi 124 1
Income «e' imputato a ciascun socio, indipendentemente dall'effettiva
percezione, proporzionalmente alla sua quota di partecipazione agli utili».
@fonte tu_imposte_redditi 124 3
In the partner's period in progress at the investee's year-end; withholdings,
credits and advances are allocated by profit share; losses of option periods
go to partners pro rata «entro il limite della propria quota del patrimonio
netto contabile»; partners' pre-option losses cannot offset imputed income.
Returns (income or loss imputed, credits imputed). -/
def imputazione (reddito ritenuteECrediti : Euro) (utiliMillesimi : Nat) (quotaPatrimonioNetto : Euro) : Euro × Euro :=
  let q := reddito * utiliMillesimi / 1000
  let r := if reddito < 0 then max q (-quotaPatrimonioNetto) else q
  (r, ritenuteECrediti * utiliMillesimi / 1000)

/-- Partner's pre-option losses usable against imputed income: none. -/
def perditePregresseUtilizzabili (_perdite : Euro) : Euro := 0

/-- @fonte tu_imposte_redditi 124 4
Irrevocable «per tre esercizi sociali», exercised by all companies and
communicated in the return; tacitly renewed every three years unless revoked.
Returns whether the option is effective in the given year since the first. -/
def opzioneEfficace (anniDallInizio : Nat) (revocataAlTriennio : Option Nat) : Bool :=
  match revocataAlTriennio with
  | some t => anniDallInizio < 3 * t
  | none => true

/-- @fonte tu_imposte_redditi 124 5
Distributions of pre-option profits or art. 49 c. 5 reserves keep their
regime; during the option, imputed profits are deemed distributed first (and
used first to cover losses), save an explicit shareholders' resolution.
Returns (from imputed profits, from other reserves). -/
def distribuzione (importo utiliImputatiDisponibili : Euro) (deliberaDiversa : Bool) : Euro × Euro :=
  if deliberaDiversa then (0, importo)
  else let a := min importo utiliImputatiDisponibili; (a, importo - a)

/-- @fonte tu_imposte_redditi 124 6
«Nel caso vengano meno le condizioni per l'esercizio dell'opzione,
l'efficacia della stessa cessa dall'inizio dell'esercizio sociale in corso
della societa' partecipata. Gli effetti dell'opzione non vengono meno nel caso
di mutamento della compagine sociale … mediante l'ingresso di nuovi soci con i
requisiti di cui al comma 1 o 2.» `esercizioVenutaMeno` = investee's year in
which a condition lapsed (none if none did); a change due only to the entry of
qualifying partners is not a lapse. Returns the first year without the option. -/
def cessazione (esercizioVenutaMeno : Option Nat) (soloIngressoNuoviSociConRequisiti : Bool) : Option Nat :=
  if soloIngressoNuoviSociConRequisiti then none else esercizioVenutaMeno

/-- Whether the option is effective in year `n`, given its first year and the
year from which c. 6 ends it. -/
def efficaceNellEsercizio (n primoEsercizio : Nat) (fineEfficacia : Option Nat) : Bool :=
  primoEsercizio ≤ n && (match fineEfficacia with | some f => n < f | none => true)

/-- Situation of the investee for advance payments, c. 7. -/
inductive StatoAcconto
  | primoEsercizio | esercizioSuccessivo | cessataPerCondizioni | revocata
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 124 7
«Nel primo esercizio di efficacia dell'opzione gli obblighi di acconto
permangono anche in capo alla partecipata. Per la determinazione degli
obblighi di acconto … nel caso venga meno l'efficacia dell'opzione, si
applica quanto previsto dall'articolo 132, comma 2. Nel caso di revoca
dell'opzione, gli obblighi di acconto si determinano senza considerare gli
effetti dell'opzione sia per la societa' partecipata, sia per i soci.»
Returns the tax the investee's advance is based on (none: no advance, its
income being imputed to the partners). -/
def accontoPartecipata (s : StatoAcconto) (impostaSenzaOpzione impostaArt132c2 : Euro) : Option Euro :=
  match s with
  | .primoEsercizio => some impostaSenzaOpzione
  | .esercizioSuccessivo => none
  | .cessataPerCondizioni => some impostaArt132c2
  | .revocata => some impostaSenzaOpzione

/-- Amounts due on a partner's imputed income. -/
structure DebitoImputazione where
  imposta : Euro
  sanzioni : Euro
  interessi : Euro

/-- @fonte tu_imposte_redditi 124 8
«La societa' partecipata e' solidalmente responsabile con ciascun socio per
l'imposta, le sanzioni e gli interessi conseguenti all'obbligo di imputazione
del reddito.» Returns the amount the investee answers for jointly (0 for
debts of the partner not arising from the imputation). -/
def responsabileSolidale (d : DebitoImputazione) (conseguenteImputazione : Bool) : Euro :=
  if conseguenteImputazione then d.imposta + d.sanzioni + d.interessi else 0

/-- @fonte tu_imposte_redditi 124 10
Art. 256 c. 2 TU adempimenti applies to the c. 1 subjects (wired in
`Collegamenti.Redditi.regolaRettificaArt124`). -/
def rinvioArt256 : Bool := true

/-- @fonte tu_imposte_redditi 124 11
The cost of the holding increases by imputed income, decreases by imputed
losses and, up to imputed income, by profits distributed. -/
def costoPartecipazione (costo redditiImputati perditeImputate utiliDistribuiti : Euro) : Euro :=
  costo + redditiImputati - perditeImputate - min utiliDistribuiti redditiImputati

end A124

/-!
@nonnormativo tu_imposte_redditi 124 9 pure delegation: «Le disposizioni applicative … sono stabilite dallo stesso decreto ministeriale di cui all'articolo 136»
-/

/-! ## Art. 125 — Trasparenza delle società a ristretta base proprietaria -/
namespace A125

/-- @fonte tu_imposte_redditi 125 1
srl with revenues within the studi di settore thresholds and only natural
persons as partners, «in numero non superiore a 10 o a 20 nel caso di
societa' cooperativa», may opt for transparency (without the art. 124 c. 1
requirements). -/
def ammessa (srl cooperativa soloPersoneFisiche : Bool) (numeroSoci : Nat) (ricavi sogliaStudiSettore : Euro) : Bool :=
  srl && soloPersoneFisiche && ricavi ≤ sogliaStudiSettore &&
    numeroSoci ≤ (if cooperativa then 20 else 10)

/-- @fonte tu_imposte_redditi 125 2
Art. 124 c. 3 third and fourth periods and art. 8 c. 3 apply; pex gains and
dividends enter at the IRPEF shares of artt. 69 c. 2 and 70 (inputs). -/
def quotaImponibileSocioPF (plusvalenzaArt96 dividendo : Euro) (quotaArt69c2 quotaArt70 : Quota) : Euro :=
  applicaQuota plusvalenzaArt96 quotaArt69c2 + applicaQuota dividendo quotaArt70

end A125

end LeanLeggi.Codice.ImposteRedditi.ParteB
