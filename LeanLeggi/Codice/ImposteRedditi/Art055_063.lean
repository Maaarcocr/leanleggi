import LeanLeggi.Codice.ImposteRedditi.Art046_054
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 55–63
Redditi di lavoro autonomo.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteA
set_option linter.constructorNameAsVariable false
open LeanLeggi.Codice

/-! ## Art. 55 — Redditi di lavoro autonomo -/

/-- @fonte tu_imposte_redditi 55 1
Self-employment income comes from arts and professions: the habitual, even
if not exclusive, exercise of self-employed activities other than business
(capo VI), incl. associated practice (art. 5 c. 3 c)). -/
def artiEProfessioni (abituale lavoroAutonomo attivitaImpresa : Bool) : Bool :=
  abituale && lavoroAutonomo && !attivitaImpresa

/-- Other self-employment income, art. 55 c. 2 a)–f). -/
inductive Autonomo55
  /-- a) economic use of works of genius, patents, know-how by the author
  or inventor, outside business -/
  | a_dirittiAutore (inImpresa : Bool)
  /-- b) profit shares of art. 46 c. 1 g) when the contribution is labour only -/
  | b_associatoLavoro
  /-- c) profit shares of promoters and founders of SpA, SapA, Srl -/
  | c_promotori
  /-- d) agency termination indemnities -/
  | d_indennitaAgenzia
  /-- e) protest-raising by municipal secretaries (L. 349/1973) -/
  | e_levataProtesti
  /-- f) allowances of honorary justices of the peace and deputy prosecutors -/
  | f_giudiciOnorari
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 55 2
The letters a)–f) are also self-employment income (a) only outside
business). -/
def autonomoComma2 : Autonomo55 → Bool
  | .a_dirittiAutore imp => !imp
  | _ => true

/-! ## Art. 56 — Determinazione del reddito di lavoro autonomo -/

/-- @fonte tu_imposte_redditi 56 1
Income = all sums received in the period for the activity minus expenses
paid in the period (cash basis), save the rules of capo V; sums received in
the period after the one in which the withholding agent paid them are
attributed to the period of the withholding obligation. -/
def redditoProfessionale (compensi spese : Euro) : Euro := compensi - spese

def periodoImputazioneCompenso (annoPercezione annoObbligoRitenuta : Anno) (pagatoDaSostituto : Bool) : Anno :=
  if pagatoDaSostituto then annoObbligoRitenuta else annoPercezione

/-- @fonte tu_imposte_redditi 56 2
Not income: a) social contributions charged by law to the payer; b)
reimbursement of expenses for an assignment charged analytically to the
client; c) recharges of shared-premises costs. Returns the compensi net of
them. -/
def compensiImponibili (incassi contributiRivalsa rimborsiAnalitici riaddebitiImmobili : Euro) : Euro :=
  incassi - contributiRivalsa - rimborsiAnalitici - riaddebitiImmobili

/-- @fonte tu_imposte_redditi 56 3
By exception to c. 2 b), reimbursements of meals, lodging, travel and taxi
in Italy count as income if the payments were not traceable. -/
def rimborsoEscluso (spesaInItaliaVittoAlloggioViaggioTaxi tracciabile : Bool) : Bool :=
  !spesaInItaliaVittoAlloggioViaggioTaxi || tracciabile

/-- @fonte tu_imposte_redditi 56 4
Expenses of the assignment paid directly by the client are not payment in
kind for the professional. -/
def compensoInNatura (spesaSostenutaDalCommittente : Bool) (valore : Euro) : Euro :=
  if spesaSostenutaDalCommittente then 0 else valore

/-- Category to which an item goes. -/
inductive CategoriaVoce | autonomo | capitale | diversi
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 56 5
Interest and other financial proceeds of capo III earned in the profession
are capital income. -/
def categoriaInteressiProfessionista : CategoriaVoce := .capitale

/-- @fonte tu_imposte_redditi 56 6
Gains and losses on selling holdings in professional associations and
companies (STP and other regulated-profession companies of art. 178
included) are redditi diversi. -/
def categoriaCessioneQuotaStudio : CategoriaVoce := .diversi

/-- @fonte tu_imposte_redditi 56 6-bis
Positive differentials from selling or offsetting tax credits (other than
those from tax returns; incl. art. 121 c. 2 D.L. 34/2020 bonuses) are
income; on offsetting, against the part of the purchase cost proportional
to the sums offset. `incasso` is the price received (sale) or the sums
offset (offsetting); `nominaleUtilizzato` the nominal amount of credit sold
or offset (equal to `incasso` for an offset); the cost set against it is the
share of the purchase cost proportional to that nominal amount. -/
def differenzialeCredito (incasso nominaleUtilizzato costoAcquisto valoreNominale : Euro) : Euro :=
  if valoreNominale = 0 then 0
  else max 0 (incasso - costoAcquisto * nominaleUtilizzato / valoreNominale)

/-- Offsetting (second period): the sums offset are both the proceeds and
the nominal amount used. -/
theorem differenziale_compensazione :
    differenzialeCredito 10000 10000 8000 10000 = 2000 := by decide

/-- A sale of the whole credit at 90 bought at 80: differential 10. -/
theorem differenziale_cessione :
    differenzialeCredito 9000 10000 8000 10000 = 1000 := by decide

/-- @fonte tu_imposte_redditi 56 6-ter
Those differentials bear a substitute tax at the rate of art. 304 cc. 1–5,
paid with the balance of income taxes; not for credits received as fees,
which are income for the part offset each period. Returns (substitute
tax, ordinary income). -/
def tassazioneDifferenziale (differenziale compensatoNelPeriodo : Euro) (aliquotaArt304 : Int) (corrispettivoPrestazione : Bool) : Euro × Euro :=
  if corrispettivoPrestazione then (0, compensatoNelPeriodo)
  else (pct differenziale aliquotaArt304 100, 0)

/-! ## Art. 57 — Plusvalenze -/

/-- How a capital gain on a movable instrumental asset arises. -/
inductive RealizzoBene
  /-- a) sale for consideration -/
  | cessione
  /-- b) compensation for loss or damage -/
  | risarcimento
  /-- c) assignment to personal use or non-professional purposes -/
  | destinazionePersonale
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 57 1
Gains on movable instrumental assets (not art, antiques, collectibles of
art. 62 c. 2) are income if realised by a), b) or c). -/
def plusvalenzaRilevante (oggettoArte : Bool) (_ : RealizzoBene) : Bool := !oggettoArte

/-- @fonte tu_imposte_redditi 57 2
Gain = consideration/compensation (a, b) or normal value (c) minus
undepreciated cost, in the proportion of tax-deducted to total depreciation. -/
def plusvalenzaProfessionale (r : RealizzoBene) (corrispettivo valoreNormale costoNonAmmortizzato : Euro)
    (ammortamentoDedotto ammortamentoTotale : Euro) : Euro :=
  let base := (if r = .destinazionePersonale then valoreNormale else corrispettivo) - costoNonAmmortizzato
  if ammortamentoTotale = 0 then base else base * ammortamentoDedotto / ammortamentoTotale

/-- @fonte tu_imposte_redditi 57 3
Assignment of a finance lease on instrumental property (not art objects):
income = normal value less the redemption price and discounted remaining
instalments, and, for buildings, less the non-deductible land share of the
capital instalments already accrued. -/
def proventoCessioneLeasing (valoreNormale riscatto canoniResiduiAttualizzati quotaTerrenoIndeducibile : Euro) : Euro :=
  valoreNormale - riscatto - canoniResiduiAttualizzati - quotaTerrenoIndeducibile

/-! ## Art. 58 — Rimborsi e riaddebiti -/

/-- @fonte tu_imposte_redditi 58 1
Expenses of art. 56 c. 2 b), c) are not deductible by whoever bears them,
save this article. -/
def deducibileRimborsabile (casoComma2o5 : Bool) : Bool := casoComma2o5

/-- @fonte tu_imposte_redditi 58 2
Unreimbursed b) expenses become deductible from the date a) the client
entered an insolvency procedure (or an equivalent foreign one), b)
individual enforcement failed, c) the claim became time-barred. -/
def dataDeducibilita (dataProcedura dataEsecuzioneInfruttuosa dataPrescrizione : Option Giorno) : Option Giorno :=
  [dataProcedura, dataEsecuzioneInfruttuosa, dataPrescrizione].foldl
    (fun acc d => match acc, d with
      | some a, some b => some (min a b)
      | none, b => b
      | a, none => a) none

/-- Insolvency procedures of art. 58 c. 3. -/
inductive Procedura
  | a_liquidazioneGiudizialeOControllata | b_lca | c_amministrazioneStraordinaria
  | d_concordatoPreventivo | e_accordoOPianoOmologato | f_pianoAttestato
  | g_contrattoArt23 | h_concordatoSemplificato | i_concordatoMinore
  | l_ristrutturazioneConsumatore
  deriving DecidableEq, Repr

/-- Dates relevant to each procedure. -/
structure DateProcedura where
  sentenzaApertura : Option Giorno := none
  provvedimentoLCA : Option Giorno := none
  ammissione : Option Giorno := none
  decretoApertura : Option Giorno := none
  omologazione : Option Giorno := none
  dataCertaAtti : Option Giorno := none
  decreto25sexies : Option Giorno := none
  aperturaProcedura : Option Giorno := none
  pubblicazioneProposta : Option Giorno := none

/-- @fonte tu_imposte_redditi 58 3
Date from which the client counts as in the procedure: a) opening judgment;
b) order; c) admission; d) opening decree; e) homologation; f), g) certain
date of the deeds; h) decree of art. 25-sexies c. 4 CCII; i) opening; l)
publication of the proposal (art. 70 CCII). -/
def dataProcedura (p : Procedura) (d : DateProcedura) : Option Giorno :=
  match p with
  | .a_liquidazioneGiudizialeOControllata => d.sentenzaApertura
  | .b_lca => d.provvedimentoLCA
  | .c_amministrazioneStraordinaria => d.ammissione
  | .d_concordatoPreventivo => d.decretoApertura
  | .e_accordoOPianoOmologato => d.omologazione
  | .f_pianoAttestato | .g_contrattoArt23 => d.dataCertaAtti
  | .h_concordatoSemplificato => d.decreto25sexies
  | .i_concordatoMinore => d.aperturaProcedura
  | .l_ristrutturazioneConsumatore => d.pubblicazioneProposta

/-- @fonte tu_imposte_redditi 58 4
The same applies to equivalent foreign procedures in states with adequate
exchange of information. -/
def proceduraEsteraEquivalente (equivalente scambioInformazioni : Bool) : Bool :=
  equivalente && scambioInformazioni

/-- @fonte tu_imposte_redditi 58 5
b) expenses of at most 2,500 euro (fee included) not reimbursed within one
year of invoicing are deductible from the period in which that year ends. -/
def deducibileDopoUnAnno (importoConCompenso : Euro) (dataFattura oggi : Giorno) (rimborsata : Bool) : Bool :=
  importoConCompenso ≤ 250000 && !rimborsata && oggi ≥ dataFattura + 365

/-- @fonte tu_imposte_redditi 58 6
In the cases of cc. 2 and 5, meals, lodging, travel and taxi in Italy are
deductible only if paid traceably. -/
def deducibileTracciata (spesaVittoAlloggioViaggioTaxiItalia tracciabile : Bool) : Bool :=
  !spesaVittoAlloggioViaggioTaxiItalia || tracciabile

/-! ## Art. 59 — Minusvalenze -/

/-- @fonte tu_imposte_redditi 59 1
Losses on movable instrumental assets (not art objects), computed as gains,
are deductible if realised by sale or compensation (art. 57 c. 1 a), b)). -/
def minusvalenzaDeducibile (oggettoArte : Bool) (r : RealizzoBene) : Bool :=
  !oggettoArte && (r = .cessione || r = .risarcimento)

/-! ## Art. 60 — Beni mobili e immobili -/

/-- Kinds of instrumental asset. -/
inductive BeneStrumentale | immobile | oggettoArte | veicoloArt168 | altroMobile
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 60 1
Depreciation of instrumental assets (not buildings, not art objects) up to
the ministerial coefficients, halved in the first period; assets costing
≤ 516.40 euro deducted at once; residual cost of eliminated assets
deductible. Lease instalments (not art objects) deductible over at least a)
12 years for buildings; b) the depreciation period for art. 168 c. 1 b)
vehicles; c) half of it otherwise. -/
def quotaAmmortamento (b : BeneStrumentale) (costo : Euro) (coefficiente : Int) (primoPeriodo : Bool) : Euro :=
  if b = .immobile || b = .oggettoArte then 0
  else if costo ≤ 51640 then costo
  else pct costo coefficiente (if primoPeriodo then 200 else 100)

def costoResiduoEliminato (b : BeneStrumentale) (costoResiduo : Euro) : Euro :=
  if b = .immobile || b = .oggettoArte then 0 else costoResiduo

def durataMinimaLeasing (b : BeneStrumentale) (periodoAmmortamento : Int) : Option Int :=
  match b with
  | .immobile => some 12
  | .veicoloArt168 => some periodoAmmortamento
  | .oggettoArte => none
  | .altroMobile => some ((periodoAmmortamento + 1) / 2)

/-- @fonte tu_imposte_redditi 60 2
Lease instalments are deductible in the period they accrue (art. 111 c. 2
for buildings); modernisation, renovation and extraordinary maintenance of
buildings in equal parts over the period and the five following. -/
def quotaManutenzioneStraordinaria (spesa : Euro) : Euro := spesa / 6

/-- @fonte tu_imposte_redditi 60 3
Mixed-use movables (not art. 168 vehicles): 50% of depreciation or cost (if
≤ 516.40), leases and running costs; mixed-use property: 50% of the rendita
or rent, if no other property in the municipality is used only for the
profession; services and ordinary maintenance 50%; extraordinary works 50%
over six periods. -/
def deduzionePromiscuo (importo : Euro) (immobile altroImmobileEsclusivoNelComune : Bool) : Euro :=
  if immobile && altroImmobileEsclusivoNelComune then 0 else pct importo 50 100

/-- @fonte tu_imposte_redditi 60 4
Telephone and electronic-communication terminals: 80% of depreciation,
leases, running and maintenance costs. -/
def deduzioneTelefonia (importo : Euro) : Euro := pct importo 80 100

/-! ## Art. 61 — Beni immateriali -/

/-- @fonte tu_imposte_redditi 61 1
Depreciation of rights in works of genius, patents, know-how: at most 50%
of cost a year. -/
def ammortamentoBrevetti (quota costo : Euro) : Euro := min quota (pct costo 50 100)

/-- @fonte tu_imposte_redditi 61 2
Other multi-year rights: according to the contractual or legal duration. -/
def ammortamentoDiritti (costo : Euro) (anniDurata : Int) : Euro := if anniDurata ≤ 0 then costo else costo / anniDurata

/-- @fonte tu_imposte_redditi 61 3
Clientele and distinctive elements: at most one fifth of cost a year. -/
def ammortamentoClientela (quota costo : Euro) : Euro := min quota (costo / 5)

/-! ## Art. 62 — Altre spese -/

/-- @fonte tu_imposte_redditi 62 1
Hotel and food expenses: 75%, and in total at most 2% of fees received. -/
def deduzioneAlberghiRistoranti (spese compensi : Euro) : Euro :=
  min (pct spese 75 100) (pct compensi 2 100)

/-- @fonte tu_imposte_redditi 62 2
Entertainment expenses (incl. art objects and gifts) up to 1% of fees, if
paid traceably. -/
def deduzioneRappresentanza (spese compensi : Euro) (tracciabile : Bool) : Euro :=
  if tracciabile then min spese (pct compensi 1 100) else 0

/-- @fonte tu_imposte_redditi 62 3
Masters, training, conferences (travel and stay included) fully deductible
up to 10,000 euro a year; certification, guidance and self-employment
support services by accredited bodies up to 5,000. -/
def deduzioneFormazione (formazione servizi : Euro) : Euro := min formazione 1000000 + min servizi 500000

/-- @fonte tu_imposte_redditi 62 4
Insurance or mutual guarantees against non-payment of fees: fully
deductible. -/
def deduzioneGaranziaMancatoPagamento (oneri : Euro) : Euro := oneri

/-- @fonte tu_imposte_redditi 62 5
Labour costs include the TFR and co.co.co. indemnities (art. 19 c. 1 a),
c)) accrued in the period, save c. 6; employees' travel meals and lodging
outside the municipality within art. 104 c. 3. -/
def speseLavoro (retribuzioni quoteTFRMaturate vittoAlloggioEntroArt104 : Euro) : Euro :=
  retribuzioni + quoteTFRMaturate + vittoAlloggioEntroArt104

/-- Relationship of a paid family member to the professional (art. 62 c. 6). -/
inductive Parentela62 | coniuge | figlioMinoreOInabile | ascendente | altro
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 62 6
No deduction for pay to the spouse, minor or disabled children, or
ascendants of the professional, partners or associates; such pay is not
income of the recipient. Returns (deductible, income of recipient). -/
def compensoFamiliare (p : Parentela62) (compenso : Euro) : Euro × Euro :=
  if p = .altro then (compenso, compenso) else (0, 0)

/-- @fonte tu_imposte_redditi 62 7
Meals, lodging, travel and taxi in Italy, also as client or reimbursed to
employees or other self-employed, are deductible only if paid traceably. -/
def deducibileSpesaTrasferta (tracciabile : Bool) : Bool := tracciabile

/-! ## Art. 63 — Redditi assimilati al lavoro autonomo -/

/-- @fonte tu_imposte_redditi 63 1
Art. 55 c. 2 a): proceeds received less a flat 25% (40% if the recipient is
under 35); b), c), d) in full; e) less 15%; f) in full. -/
def redditoAssimilatoAutonomo (k : Autonomo55) (proventi : Euro) (eta : Nat) : Euro :=
  match k with
  | .a_dirittiAutore _ => proventi - pct proventi (if eta < 35 then 40 else 25) 100
  | .e_levataProtesti => proventi - pct proventi 15 100
  | _ => proventi

end LeanLeggi.Codice.ImposteRedditi.ParteA
