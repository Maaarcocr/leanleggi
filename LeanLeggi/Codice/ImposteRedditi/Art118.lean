import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), IRES: art. 118
General rules on business income components (accrual, inherence, patent box).
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

namespace A118

/-- A component with its accrual year and certainty. -/
structure Componente where
  importo : Euro
  esercizioCompetenza : Nat
  /-- first year in which existence is certain and amount objectively determinable -/
  esercizioCertezza : Nat

/-- @fonte tu_imposte_redditi 118 1
Components enter income «nell'esercizio di competenza»; those whose existence
is not yet certain or amount not objectively determinable enter «nell'esercizio
in cui si verificano tali condizioni». -/
def esercizioImputazione (c : Componente) : Nat := max c.esercizioCompetenza c.esercizioCertezza

/-- Kind of transaction for c. 2. -/
inductive Operazione
  | a_beneMobile (consegnaOSpedizione effettoTraslativo : Nat)
  | a_immobileOAzienda (stipula effettoTraslativo : Nat)
  | b_servizio (ultimazione : Nat)
  | b_periodico (maturazione : Nat)

/-- @fonte tu_imposte_redditi 118 2 a
Sales: delivery or shipment (movables), deed (real estate and businesses), or
the later date of the transfer effect; retention-of-title clauses are ignored;
hire with binding transfer is a sale with retention of title.
@fonte tu_imposte_redditi 118 2 b
Services: date of completion, or accrual for periodic consideration (lease,
loan, insurance). Returns the year of the component. -/
def esercizioCompetenza : Operazione → Nat
  | .a_beneMobile c e => max c e
  | .a_immobileOAzienda s e => max s e
  | .b_servizio u => u
  | .b_periodico m => m

/-- @fonte tu_imposte_redditi 118 2 c
Bond issuers deduct the difference between redemption sums and issue
proceeds «per una quota determinata in conformita' al piano di ammortamento del
prestito»: the difference times the period's share of the plan. -/
def disaggio (sommeDovuteScadenza sommeRicevuteEmissione quotaPianoPeriodo totalePiano : Euro) : Euro :=
  if totalePiano = 0 then 0
  else (sommeDovuteScadenza - sommeRicevuteEmissione) * quotaPianoPeriodo / totalePiano

/-- @fonte tu_imposte_redditi 118 3
«I ricavi, gli altri proventi di ogni genere e le rimanenze concorrono a
formare il reddito anche se non risultano imputati al conto economico.» -/
def positivoRilevante (_imputatoAContoEconomico : Bool) : Bool := true

/-- @fonte tu_imposte_redditi 118 4
Losses on shares lacking the art. 96 requirements «non rilevano fino a
concorrenza dell'importo non imponibile dei dividendi … percepiti nei
trentasei mesi precedenti il realizzo»; also negative differences on c), d)
goods.
@fonte tu_imposte_redditi 118 5
Only for shares acquired in the 36 months before the sale that meet art. 96
c. 1 c) and d).
@fonte tu_imposte_redditi 118 7
Not for IAS adopters. Returns the deductible loss. -/
def dividendWashing (minus dividendiEsenti36Mesi : Euro) (acquisite36Mesi requisitiCeD ias : Bool) : Euro :=
  if !ias && acquisite36Mesi && requisitiCeD then max 0 (minus - dividendiEsenti36Mesi) else minus

/-- @fonte tu_imposte_redditi 118 6
Art. 10-bis l. 212/2000 (abuse of law) remains applicable also to negative
financial differentials on operations started in the period or the previous
one on the c. 4 shares. -/
def soggettoAntiabuso (operazioneIniziataPeriodoOPrecedente : Bool) : Bool := operazioneIniziataPeriodoOPrecedente

/-- @fonte tu_imposte_redditi 118 8
To disapply cc. 4–5 the taxpayer files a ruling under art. 11 c. 1 d)
l. 212/2000. -/
def disapplicazione (interpelloFavorevole : Bool) : Bool := interpelloFavorevole

/-- @fonte tu_imposte_redditi 118 9
Costs are deductible only if charged to the P&L of the accrual year (equity
items under the accounting standards count), except a) those charged earlier
with deferral allowed, b) those deductible by law though not chargeable; costs
specifically related to revenues taxed though not booked are deductible if
from certain and precise elements. -/
def deducibilePerImputazione (imputatoCEoPatrimonio rinvioConsentito deducibilePerLegge
    afferenteRicaviNonImputatiCertiPrecisi : Bool) : Bool :=
  imputatoCEoPatrimonio || rinvioConsentito || deducibilePerLegge || afferenteRicaviNonImputatiCertiPrecisi

/-- @fonte tu_imposte_redditi 118 10
Inherence: costs other than interest (except tax, social-security and
social-utility charges) are deductible if related to taxable or excluded
income; mixed costs pro rata of (taxable + excluded revenues) / all revenues,
ignoring art. 96 gains; hotel and meal costs (other than art. 104 c. 3) «nella
misura del 75 per cento». -/
def inerenza (spesa ricaviImponibiliOEsclusi ricaviTotali : Euro) (promiscua alberghiera : Bool) : Euro :=
  let base := if promiscua then (if ricaviTotali = 0 then 0 else spesa * ricaviImponibiliOEsclusi / ricaviTotali)
              else spesa
  if alberghiera then pct base 75 100 else base

/-- @fonte tu_imposte_redditi 118 11
Board, lodging and taxi/NCC costs in Italy, and analytic refunds, are
deductible only if paid by bank/postal transfer or traceable means.
@fonte tu_imposte_redditi 118 12
Same for those costs on services commissioned to self-employed workers. -/
def tracciabilita (spesa : Euro) (tracciabile : Bool) : Euro := if tracciabile then spesa else 0

/-- @fonte tu_imposte_redditi 118 13
«gli interessi di mora concorrono alla formazione del reddito nell'esercizio in
cui sono percepiti o corrisposti». -/
def esercizioInteressiMora (esercizioIncassoOPagamento : Nat) : Nat := esercizioIncassoOPagamento

/-- @fonte tu_imposte_redditi 118 14
The cost of usufruct or similar rights on a holding yielding art. 98 excluded
dividends is not deductible. -/
def usufruttoPartecipazione (costo : Euro) (utiliEsclusiArt98 : Bool) : Euro :=
  if utiliEsclusiArt98 then 0 else costo

/-- @fonte tu_imposte_redditi 118 15 a
Remuneration on art. 46 instruments is not deductible for the part tied to
the economic results of the issuer, group or venture.
@fonte tu_imposte_redditi 118 15 b
Nor that of associazione in partecipazione / art. 2554 c.c. contracts with a
contribution other than work or services. Returns the deductible part. -/
def remunerazioneDeducibile (importo quotaPartecipativa : Euro) (associazioneConApportoCapitale : Bool) : Euro :=
  if associazioneConApportoCapitale then 0 else importo - quotaPartecipativa

/-- @fonte tu_imposte_redditi 118 16
Pharmaceutical advertising through conferences is deductible «nella misura
del 20 per cento», subject to the ministerial authorisation (express or
silence-consent). -/
def pubblicitaFarmaci (spesa : Euro) (autorizzazione : Bool) : Euro :=
  if autorizzazione then pct spesa 20 100 else 0

/-- @fonte tu_imposte_redditi 118 17
Costs of goods or services for doctors, vets or pharmacists aimed at
promoting medicines «sono indeducibili». -/
def omaggiMedici (_spesa : Euro) : Euro := 0

/-- Facts for the patent box option, cc. 18–27. -/
structure PatentBox where
  opzione : Bool
  /-- c. 19: non-resident (art. 82 c. 1 d)) -/
  nonResidente : Bool
  /-- treaty in force and effective exchange of information -/
  convenzioneEScambio : Bool
  /-- c. 21: R&D done directly or via contracts with unrelated companies,
  universities or research bodies -/
  ricercaAmmessa : Bool
  /-- c. 20: software, patents, designs used in the business -/
  beneAmmesso : Bool

/-- @fonte tu_imposte_redditi 118 18
Option for five periods, «irrevocabile e rinnovabile».
@fonte tu_imposte_redditi 118 19
Non-residents may opt if resident in treaty countries with effective
exchange of information.
@fonte tu_imposte_redditi 118 21
Conditional on R&D done by the subject or via contracts with unrelated
parties, universities, research bodies.
@fonte tu_imposte_redditi 118 26
From the period at 22.10.2021 the old patent-box options (l. 190/2014,
art. 4 d.l. 34/2019) are no longer available; earlier optants may switch by
communication, unless they signed a ruling agreement (art. 115 TU
adempimenti) or used art. 4 d.l. 34/2019. -/
def ammesso (p : PatentBox) : Bool :=
  p.opzione && (!p.nonResidente || p.convenzioneEScambio) && p.ricercaAmmessa && p.beneAmmesso

/-- Switch from the old regime (c. 26 second and third periods). -/
def passaggioAlNuovoRegime (opzioneVecchiaAnteriore2021 accordoPreventivo regimeArt4dl34 comunicazione : Bool) : Bool :=
  opzioneVecchiaAnteriore2021 && comunicazione && !accordoPreventivo && !regimeArt4dl34

/-- Periods covered by an option exercised in `anno`. -/
def periodiOpzione (anno : Nat) : List Nat := (List.range 5).map (anno + ·)

/-- @fonte tu_imposte_redditi 118 20
R&D costs for qualifying assets «sono maggiorati del 110 per cento».
@fonte tu_imposte_redditi 118 22
The option also counts for IRAP. Returns the extra deduction. -/
def maggiorazione (p : PatentBox) (costiRS : Euro) : Euro :=
  if ammesso p then pct costiRS 110 100 else 0

/-- @fonte tu_imposte_redditi 118 25
«Le disposizioni … di cui ai commi da 18 a 27 si applicano alle opzioni
esercitate con riguardo al periodo d'imposta in corso alla data del 22 ottobre
2021 e ai successivi periodi d'imposta.» `annoPeriodoOpzione` = calendar year
in which the first period of the option is in progress. -/
def opzioneNelNuovoRegime (annoPeriodoOpzione : Nat) : Bool := annoPeriodoOpzione ≥ 2021

/-- The uplift for an option exercised for the period of year `anno`. -/
def maggiorazioneNelTempo (anno : Nat) (p : PatentBox) (costiRS : Euro) : Euro :=
  if opzioneNelNuovoRegime anno then maggiorazione p costiRS else 0

theorem maggiorazione_esempio : maggiorazione ⟨true, false, false, true, true⟩ 1000 = 1100 := by decide

/-- @fonte tu_imposte_redditi 118 23
The taxpayer may prepare documentation per the Agenzia's measure and must
declare holding it in the return for the period of the benefit (protection
from penalties is in other acts). -/
def documentazioneValida (predisposta comunicataInDichiarazione : Bool) : Bool :=
  predisposta && comunicataInDichiarazione

/-- @fonte tu_imposte_redditi 118 27
Costs incurred to create an intangible get the 110 % uplift from the period
the IP title is granted, but not for costs incurred before the eighth period
preceding that one. Returns the uplift recognised in the grant period. -/
def recapture (costiPerAnno : List (Nat × Euro)) (annoPrivativa : Nat) : Euro :=
  somma ((costiPerAnno.filter fun c => c.1 + 8 ≥ annoPrivativa && c.1 ≤ annoPrivativa).map fun c => pct c.2 110 100)

end A118

/-!
@nonnormativo tu_imposte_redditi 118 24 pure delegation: «Con provvedimento del direttore dell'Agenzia delle entrate sono adottate le disposizioni attuative dei commi da 18 a 27»
-/

end LeanLeggi.Codice.ImposteRedditi.ParteB
