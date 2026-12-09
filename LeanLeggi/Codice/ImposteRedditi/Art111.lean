import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), IRES: art. 111
Depreciation of tangible assets.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

namespace A111

/-- @fonte tu_imposte_redditi 111 1
«Le quote di ammortamento … sono deducibili a partire dall'esercizio di
entrata in funzione del bene.» -/
def ammortamentoAmmesso (esercizio esercizioEntrataInFunzione : Nat) : Bool :=
  esercizio ≥ esercizioEntrataInFunzione

/-- @fonte tu_imposte_redditi 111 2
Building cost is taken net of the land; land not bought separately is valued
at the greater of the book value and 20 % (30 % for industrial buildings) of
the total cost; also for the capital part of leasing instalments. Returns the
depreciable cost of the building. -/
def costoFabbricatoAmmortizzabile (costoComplessivo valoreAreaBilancio : Euro) (industriale : Bool)
    (areaAcquistataAutonomamente : Option Euro) : Euro :=
  let area := match areaAcquistataAutonomamente with
    | some a => a
    | none => max valoreAreaBilancio (pct costoComplessivo (if industriale then 30 else 20) 100)
  costoComplessivo - area

theorem area_20 : costoFabbricatoAmmortizzabile 100000 5000 false none = 80000 := by decide

/-- ATECO codes of c. 4 (as listed, with old codes in brackets). -/
def codiciAteco : List String :=
  ["47.11.02", "47.11.01", "47.12.10", "47.19.20", "47.21", "47.22", "47.23", "47.24", "47.26"]

/-- @fonte tu_imposte_redditi 111 4
The firm must carry on an activity with one of the listed ATECO codes
(hypermarkets, supermarkets, discount, minimarkets, frozen food, department
stores, non-specialised non-food, specialised fruit, meat, fish, bread,
beverages, tobacco, other food). -/
def settoreAmmesso (ateco : String) : Bool := codiciAteco.contains ateco

/-- @fonte tu_imposte_redditi 111 3
For buildings used in those sectors, depreciation up to «il coefficiente del 6
per cento» of cost.
@fonte tu_imposte_redditi 111 5
Real-estate companies in the same tax group may apply it to buildings let to
group members operating in those sectors.
@fonte tu_imposte_redditi 111 7
Cc. 3–6 apply for the period at 31.12.2023 and the following four (calendar
years 2023–2027). Returns the cap or `none` if c. 3 does not apply. -/
def quota6PerCento (anno : Nat) (ateco : String) (usatoNelSettore : Bool)
    (immobiliareInGruppoLocatoAMembroSettore : Bool) (costo : Euro) : Option Euro :=
  if 2023 ≤ anno && anno ≤ 2027 &&
     ((settoreAmmesso ateco && usatoNelSettore) || immobiliareInGruppoLocatoAMembroSettore)
  then some (pct costo 6 100) else none

/-- @fonte tu_imposte_redditi 111 8
Depreciation is capped at the ministerial coefficients, «ridotti alla meta' per
il primo esercizio». Coefficient in basis points (input from the decree). -/
def quotaMassima (costo : Euro) (coefficienteBp : Int) (primoEsercizio : Bool) : Euro :=
  let q := costo * coefficienteBp / 10000
  if primoEsercizio then q / 2 else q

/-- @fonte tu_imposte_redditi 111 9
On elimination of an asset not fully depreciated, «il costo residuo e'
ammesso in deduzione». -/
def eliminazione (costoResiduo : Euro) : Euro := costoResiduo

/-- @fonte tu_imposte_redditi 111 10
Assets with unit cost «non … superiore a euro 516,46» can be expensed in the
year of purchase. -/
def deduzioneIntegraleAmmessa (costoUnitario : Euro) : Bool := costoUnitario ≤ 51646

/-- @fonte tu_imposte_redditi 111 11
Maintenance not capitalised is deductible «nel limite del 5 per cento del
costo complessivo di tutti i beni materiali ammortizzabili» at the start of
the year (for new firms, at the end of the first year); the excess in equal
instalments over the next five years; periodic maintenance fees owed to
third parties are deductible in full and excluded from the base.
@parziale sector-specific criteria by ministerial decree are not modelled
Returns (deducted now, annual instalment for each of the next five years). -/
def manutenzione (spese costoBeni : Euro) (compensiContrattuali : Euro) : Euro × Euro :=
  let lim := pct costoBeni 5 100
  let ded := min spese lim
  (ded + compensiContrattuali, (spese - ded) / 5)

/-- @fonte tu_imposte_redditi 111 12
Lessors booking the instalments deduct depreciation per the financial plan;
lessees deduct over at least half of the depreciation period implied by the
c. 8 coefficient, buildings at least 12 years, art. 168 c. 1 b) vehicles over
the full period; implicit interest follows art. 105. Returns the minimum
deduction period in months for the lessee. -/
def durataMinimaLeasing (immobile veicoloArt168b : Bool) (mesiAmmortamentoCoefficiente : Nat) : Nat :=
  if immobile then 144
  else if veicoloArt168b then mesiAmmortamentoCoefficiente
  else mesiAmmortamentoCoefficiente / 2

/-- Annual deductible instalment for the lessee. -/
def canoneDeducibileAnnuo (canoniTotali : Euro) (mesiContratto mesiMinimi : Nat) : Euro :=
  canoniTotali * 12 / (max 1 (max mesiContratto mesiMinimi) : Nat)

/-- @fonte tu_imposte_redditi 111 13
For leased or usufruct businesses, depreciation goes to the tenant, on the
grantor's original cost, up to the undepreciated cost; if the grantor did not
keep the register, past quotas are deemed taken for 50 %; not when the parties
derogate art. 2561 c.c. Returns the residual depreciable cost for the tenant
(none: the rule does not apply). -/
def residuoAffittuario (costoOriginario ammortamentoContabilizzato quoteTeoricheDecorse : Euro)
    (registroTenuto derogaArt2561 : Bool) : Option Euro :=
  if derogaArt2561 then none
  else if registroTenuto then some (costoOriginario - ammortamentoContabilizzato)
  else some (costoOriginario - pct quoteTeoricheDecorse 50 100)

/-- @fonte tu_imposte_redditi 111 14
Costs of public electronic-communication terminals are deductible «nella
misura dell'80 per cento», 100 % for one phone system per vehicle of road
hauliers. -/
def telefonia (spesa : Euro) (impiantoVeicoloAutotrasporto : Bool) : Euro :=
  if impiantoVeicoloAutotrasporto then spesa else pct spesa 80 100

/-- @fonte tu_imposte_redditi 111 15
Cc. 1, 8, 12 do not apply to registered movables with tax depreciation ≥ 10
years and crew ≥ 6, leased with purchase obligation by a GEIE or by an spa/srl
that opted under art. 124 c. 4, to a firm using them in its usual business. -/
def esclusoTaxLease (anniAmmortamento equipaggio : Nat) (leasingConObbligoAcquisto locatoreGeieOTrasparente
    usoAbituale : Bool) : Bool :=
  anniAmmortamento ≥ 10 && equipaggio ≥ 6 && leasingConObbligoAcquisto && locatoreGeieOTrasparente && usoAbituale

/-- Regulated activities of c. 16. -/
inductive Regolata | a_gas | b_elettricita | nessuna
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 111 16
Regulated gas (a) and electricity (b) networks follow cc. 17–22, otherwise
cc. 1–14.
@fonte tu_imposte_redditi 111 16 a
@fonte tu_imposte_redditi 111 16 b
@fonte tu_imposte_redditi 111 21
Only for assets in the homogeneous categories of ARERA; others follow cc.
1–14. -/
def regimeRegolato (r : Regolata) (categoriaArera : Bool) : Bool := r != .nessuna && categoriaArera

/-- @fonte tu_imposte_redditi 111 17
Cap: cost divided by the ARERA tariff useful life, «riducendo il risultato del
20 per cento».
@fonte tu_imposte_redditi 111 17 a
gas: lives from tables 1–2 of delibere 166/2005, 170/2004; buildings booked by
the year at 31.12.2004: 50 years
@fonte tu_imposte_redditi 111 17 b
electricity: appendix 1 to delibera 5/2004
@fonte tu_imposte_redditi 111 19
ARERA changes to useful lives after 1.1.2006 count for tax too (the life is
an input). -/
def quotaRegolata (costo : Euro) (vitaUtileAnni : Nat) : Euro :=
  if vitaUtileAnni = 0 then 0 else let q := costo / vitaUtileAnni; q - pct q 20 100

/-- Useful life of buildings booked by the end of 2004 (gas). -/
def vitaFabbricatoGas (iscrittoEntro2004 : Bool) (vitaTabella : Nat) : Nat :=
  if iscrittoEntro2004 then 50 else vitaTabella

/-- @fonte tu_imposte_redditi 111 18
The useful life runs from first entry into service, even with previous users,
and is not changed by transfers; depreciation runs from entry into service
and, for assets handed to the grantor, until the transfer period, pro rata of
possession. Returns the residual life in years. -/
def vitaResidua (vitaUtile anniDallEntrataInFunzione : Nat) : Nat := vitaUtile - anniDallEntrataInFunzione

/-- Pro-rata depreciation in the transfer period. -/
def quotaAnnoTrasferimento (quota : Euro) (giorniPossesso giorniPeriodo : Int) : Euro :=
  if giorniPeriodo = 0 then 0 else quota * giorniPossesso / giorniPeriodo

/-- @fonte tu_imposte_redditi 111 20
For leased regulated assets, «la deduzione delle quote di ammortamento compete
all'impresa utilizzatrice»; the lessor is taxed only on the implicit financial
income per the financial plan. Returns (lessee deducts depreciation?,
lessor's income). -/
def leasingRegolato (proventiFinanziariImpliciti : Euro) : Bool × Euro := (true, proventiFinanziariImpliciti)

/-- @fonte tu_imposte_redditi 111 22
Improvements capitalised after entry into service are depreciated «in base
alla vita utile residua dei beni». -/
def quotaIncrementativa (costoIncrementativo : Euro) (vitaResiduaAnni : Nat) : Euro :=
  quotaRegolata costoIncrementativo vitaResiduaAnni

end A111

/-!
@nonnormativo tu_imposte_redditi 111 6 pure delegation: «Con provvedimento del direttore dell'Agenzia delle entrate sono adottate le disposizioni di attuazione dei commi da 3 a 5»
-/

end LeanLeggi.Codice.ImposteRedditi.ParteB
