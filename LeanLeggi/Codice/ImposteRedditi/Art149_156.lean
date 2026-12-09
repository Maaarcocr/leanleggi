import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), IRES: artt. 149–156
Non-resident commercial companies, resident non-commercial entities.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 149 — Società ed enti commerciali non residenti -/
namespace A149

/-- An income item of a non-resident. -/
structure Voce where
  importo : Euro
  /-- produced in Italy under art. 25 (c. 2) -/
  prodottoInItaliaArt25 : Bool
  esente : Bool
  ritenutaImpostaOSostitutiva : Bool
  /-- business income through a PE (art. 25 c. 1 e)): computed by art. 150 -/
  impresaStabileOrganizzazione : Bool

/-- @fonte tu_imposte_redditi 149 1
Income is «formato soltanto dai redditi prodotti nel territorio dello Stato,
a esclusione di quelli esenti … e di quelli soggetti a ritenuta … a titolo di
imposta o a imposta sostitutiva».
@fonte tu_imposte_redditi 149 2
Produced in Italy = the income listed in art. 25.
@fonte tu_imposte_redditi 149 5
Also for commercial companies of types not regulated by the civil code. -/
def concorre (v : Voce) : Bool := v.prodottoInItaliaArt25 && !v.esente && !v.ritenutaImpostaOSostitutiva

/-- @fonte tu_imposte_redditi 149 3
Items other than PE business income are determined under Titolo I by
category; art. 10 c. 1 a) and m) charges are deducted; refunds of deducted
charges are taxed in the year of refund; art. 110 c. 11 applies.
`redditoPE` is the art. 150 result. -/
def redditoComplessivo (voci : List Voce) (redditoPE oneriArt10am rimborsiOneri : Euro) : Euro :=
  somma ((voci.filter fun v => concorre v && !v.impresaStabileOrganizzazione).map (·.importo))
  + redditoPE - oneriArt10am + rimborsiOneri

/-- @fonte tu_imposte_redditi 149 4
Tax credit of 19 % of the charges of art. 14 c. 1 a), q), r), s), t), up to
the gross tax; on refund of a credited charge, the tax rises by 19 % of the
refund. -/
def impostaNetta (impostaLorda oneriArt14 oneriRimborsati : Euro) : Euro :=
  impostaLorda - min impostaLorda (pct oneriArt14 19 100) + pct oneriRimborsati 19 100

end A149

/-! ## Art. 150 — Stabile organizzazione di non residenti -/
namespace A150

/-- @fonte tu_imposte_redditi 150 1
PE income is determined on the profits and losses attributable to it, under
section I of capo II, on a separate P&L and balance sheet drawn under the
accounting rules for similar residents; the statement must get a certain
date by the return deadline (time-stamp) and its data be shown in the return.
@fonte tu_imposte_redditi 150 4
Also for commercial companies of types not regulated by the civil code.
Returns the PE income if the statement is valid. -/
def redditoPE (utiliAttribuibili variazioniFiscali : Euro) (rendicontoConDataCerta : Bool) : Option Euro :=
  if rendicontoConDataCerta then some (utiliAttribuibili + variazioniFiscali) else none

/-- @fonte tu_imposte_redditi 150 2
The PE is «entita' separata e indipendente» (functions, risks, assets); its
endowment fund follows OECD criteria.
@fonte tu_imposte_redditi 150 3
Dealings with the head office follow art. 119 c. 8 (arm's length).
Returns the PE income after the arm's-length test (upward adjustment only;
downward adjustments need art. 116 TU adempimenti, as in art. 119 c. 8). -/
def redditoConDealing (redditoDichiarato redditoArmLength : Euro) (diminuzioneAmmessa : Bool) : Euro :=
  if redditoArmLength > redditoDichiarato || diminuzioneAmmessa then redditoArmLength else redditoDichiarato

/-- @fonte tu_imposte_redditi 150 5
Endowment-fund methods are set by Agenzia measures; for periods begun before
the sector measure, upward adjustments from the endowment test «non da'
luogo all'applicazione di sanzioni». -/
def sanzioniApplicabili (periodoInizioPrimaDelProvvedimento : Bool) : Bool := !periodoInizioPrimaDelProvvedimento

end A150

/-! ## Art. 151 — Enti non commerciali: reddito complessivo -/
namespace A151

/-- @fonte tu_imposte_redditi 151 1
Income of art. 82 c. 1 c) entities is land, capital, business and other income
«ovunque prodotti» (excluding exempt and finally withheld); services outside
art. 2195 c.c. rendered for institutional aims without specific organisation
and for fees not exceeding direct costs are not commercial. -/
def attivitaNonCommerciale (art2195 conformeFinalita organizzazioneSpecifica : Bool)
    (corrispettivi costiDiretti : Euro) : Bool :=
  !art2195 && conformeFinalita && !organizzazioneSpecifica && corrispettivi ≤ costiDiretti

/-- Income categories that count for non-commercial entities. -/
def categoriaRilevante : Categoria → Bool
  | .fondiari | .capitale | .impresa | .diversi => true
  | _ => false

/-- @fonte tu_imposte_redditi 151 2
Determined under art. 8 (sum of category results). -/
def redditoComplessivo (redditiPerCategoria : List (Categoria × Euro)) : Euro :=
  somma ((redditiPerCategoria.filter (categoriaRilevante ·.1)).map (·.2))

/-- @fonte tu_imposte_redditi 151 3 a
Funds from occasional public collections at celebrations or campaigns, and
@fonte tu_imposte_redditi 151 3 b
public grants for social activities under agreement or accreditation
«non concorrono in ogni caso». -/
def escluso (raccoltaOccasionale contributoPubblicoConvenzionato : Bool) : Bool :=
  raccoltaOccasionale || contributoPubblicoConvenzionato

end A151

/-! ## Art. 152 — Determinazione dei redditi -/
namespace A152

/-- @fonte tu_imposte_redditi 152 1
Income determined per category on all sources; Titolo I rules apply;
historic buildings: ordinary income halved and art. 43 never applies; let
non-business buildings follow art. 99 c. 1 fourth and fifth periods. -/
def redditoMedioStorico (redditoMedioOrdinario : Euro) (storico : Bool) : Euro :=
  if storico then redditoMedioOrdinario - pct redditoMedioOrdinario 50 100 else redditoMedioOrdinario

/-- @fonte tu_imposte_redditi 152 2
Separate accounts for the commercial activity are mandatory,
@fonte tu_imposte_redditi 152 6
except for entities under public accounting rules that follow them. -/
def obbligoContabilitaSeparata (attivitaCommerciale contabilitaPubblicaOsservata : Bool) : Bool :=
  attivitaCommerciale && !contabilitaPubblicaOsservata

/-- @fonte tu_imposte_redditi 152 3
Business assets are identified under art. 74 cc. 1 and 4 (wired in
`Collegamenti.beniRelativiImpresaC`). -/
def beniRelativiImpresa (relativoSecondoArt74 : Bool) : Bool := relativoSecondoArt74

/-- @fonte tu_imposte_redditi 152 4
Mixed-use costs are deductible by the ratio of business revenues to all
revenues; for mixed-use buildings, the cadastral rent or rent/lease
instalment at that ratio. -/
def spesaPromiscua (spesa ricaviImpresa ricaviTotali : Euro) : Euro :=
  if ricaviTotali = 0 then 0 else spesa * ricaviImpresa / ricaviTotali

/-- @fonte tu_imposte_redditi 152 5
Religious entities (art. 26 l. 222/1985) value their members' continuous work
by those criteria (input). -/
def speseMembriReligiosi (importoCriteriL222 : Euro) : Euro := importoCriteriL222

end A152

/-! ## Art. 153 — Utili percepiti dagli enti non commerciali -/
namespace A153

/-- Sectors of c. 3. -/
inductive Settore | a_famigliaIstruzioneVolontariato | b_sicurezzaSaluteSport
  | c_ricercaAmbiente | d_arteCultura | altro
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 153 3 a
@fonte tu_imposte_redditi 153 3 b
@fonte tu_imposte_redditi 153 3 c
@fonte tu_imposte_redditi 153 3 d
The listed sectors of general interest. -/
def settoreAmmesso (s : Settore) : Bool := s != .altro

/-- @fonte tu_imposte_redditi 153 1
Dividends received by non-commercial entities enter income «nella misura
fissata con decreto del Ministro» (input share).
@fonte tu_imposte_redditi 153 2
For entities (or Italian PEs of foreign ones) carrying on, without profit,
mainly general-interest activities in the c. 3 sectors, dividends are excluded
«nella misura del 50 per cento» from the year at 1.1.2021, except from
privileged-tax States (art. 162 c. 1). Returns the taxable part. -/
def utiliImponibili (utili : Euro) (quotaDecreto : Quota) (settore : Settore) (senzaScopoLucroPrincipale paradiso : Bool) : Euro :=
  if settoreAmmesso settore && senzaScopoLucroPrincipale && !paradiso then
    applicaQuota (utili - pct utili 50 100) quotaDecreto
  else applicaQuota utili quotaDecreto

/-- @fonte tu_imposte_redditi 153 4
The IRES saved must fund the general-interest activities; the unspent part
goes to an «riserva indivisibile e non distribuibile».
@fonte tu_imposte_redditi 153 5
Banking foundations (d.lgs. 153/1999) put it in a fund for institutional
activity until spent. Returns the amount to set aside. -/
def accantonamento (impostaRisparmiata erogato : Euro) : Euro := max 0 (impostaRisparmiata - erogato)

end A153

/-! ## Art. 154 — Regime forfetario degli enti non commerciali -/
namespace A154

/-- @fonte tu_imposte_redditi 154 1
Non-commercial entities in simplified accounting may opt to compute business
income as revenues × coefficient, plus the positive items of artt. 69, 70,
95, 97, 98, 99:
@fonte tu_imposte_redditi 154 1 a
services: up to 15,493.71 euro 15 %; up to 309,874.14 euro 25 %;
@fonte tu_imposte_redditi 154 1 b
other activities: up to 25,822.84 euro 10 %; up to 516,456.90 euro 15 %.
Returns none when revenues exceed the top band (c. 3). -/
def coefficiente (servizi : Bool) (ricavi : Euro) : Option Nat :=
  if servizi then
    if ricavi ≤ 1549371 then some 15 else if ricavi ≤ 30987414 then some 25 else none
  else
    if ricavi ≤ 2582284 then some 10 else if ricavi ≤ 51645690 then some 15 else none

/-- @fonte tu_imposte_redditi 154 2
«Per i contribuenti che esercitano contemporaneamente prestazioni di servizi e
altre attivita' il coefficiente si determina con riferimento all'ammontare dei
ricavi relativi all'attivita' prevalente. In mancanza della distinta
annotazione dei ricavi si considerano prevalenti le attivita' di prestazioni di
servizi.» -/
def prevalenteServizi (ricaviServizi ricaviAltri : Euro) (annotazioneDistinta : Bool) : Bool :=
  !annotazioneDistinta || ricaviServizi ≥ ricaviAltri

/-- @fonte tu_imposte_redditi 154 2
The band (and so the coefficient) is fixed by the revenues of the prevailing
activity only; without distinct annotation all revenues count as services.
The coefficient is then applied to all commercial revenues (c. 1). -/
def reddito (ricaviServizi ricaviAltri componentiPositivi : Euro) (annotazioneDistinta : Bool) : Option Euro :=
  let s := prevalenteServizi ricaviServizi ricaviAltri annotazioneDistinta
  let ricavi := ricaviServizi + ricaviAltri
  let ricaviPrevalente := if !annotazioneDistinta then ricavi
    else if s then ricaviServizi else ricaviAltri
  (coefficiente s ricaviPrevalente).map fun c => pct ricavi c 100 + componentiPositivi

/-- Services 200,000 euro and other 150,000: the band is that of the
services' revenues (25 %), not of the 350,000 total. -/
theorem forfait_prevalente : reddito 20000000 15000000 0 true = some 8750000 := by decide

theorem forfait_esempio : reddito 1000000 0 0 true = some 150000 := by decide

/-- @fonte tu_imposte_redditi 154 3
The regime extends year by year while the limits are not exceeded.
@fonte tu_imposte_redditi 154 4
The option is made in the return, effective from the start of that period
until revoked «e comunque per un triennio»; revocation in the return,
effective from the start of the period of filing.
@fonte tu_imposte_redditi 154 5
Entities starting a business opt in the declaration of art. 68 TU IVA. -/
def regimeApplicabile (opzioneAttiva limitiRispettati : Bool) : Bool := opzioneAttiva && limitiRispettati

def revocaEfficace (anniDallOpzione : Nat) : Bool := anniDallOpzione ≥ 3

end A154

/-! ## Art. 155 — Oneri deducibili -/
namespace A155

/-- @fonte tu_imposte_redditi 155 1
Charges of art. 10 c. 1 a), l), m) are deducted if not deductible from the
business income; refunds are taxed in the year received. -/
def deduzione (oneriAlm : Euro) (giaDeducibiliNellImpresa : Bool) (rimborsi : Euro) : Euro :=
  (if giaDeducibiliNellImpresa then 0 else oneriAlm) - rimborsi

end A155

/-! ## Art. 156 — Detrazione d'imposta per oneri -/
namespace A156

/-- @fonte tu_imposte_redditi 156 1
19 % of the charges of art. 14 c. 1 a), q), r), s), t), cc) «nonche' al comma
4», up to the gross tax, if not deductible in computing single incomes; on
refund the tax rises by 19 % of the refund. -/
def impostaNetta (impostaLorda oneri oneriRimborsati : Euro) (deducibiliAltrove : Bool) : Euro :=
  let d := if deducibiliAltrove then 0 else pct oneri 19 100
  impostaLorda - min impostaLorda d + pct oneriRimborsati 19 100

end A156

end LeanLeggi.Codice.ImposteRedditi.ParteB
