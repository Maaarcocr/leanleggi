import LeanLeggi.Codice.Iva.Art053_055
/-!
# TU IVA (D.Lgs. 10/2026), artt. 56–63: detrazione, pro rata, limitazioni
oggettive, rettifiche, enti non commerciali, scissioni, volume d'affari,
pluralità di attività
-/
namespace LeanLeggi.Codice.Iva
open LeanLeggi.Codice

/-! ## Art. 56 — Detrazione -/

/-- @fonte tu_iva 56 1
Tax due (art. 64 c. 1) or the excess (art. 114 c. 1) = output tax minus input
tax paid, due or charged on goods and services bought or imported in the
business. The right arises when the tax becomes chargeable and is exercised at
the latest in the return for the second year after (conditions as at birth). -/
def impostaDovutaPeriodo (impostaOperazioni impostaDetraibile : Euro) : Euro :=
  impostaOperazioni - impostaDetraibile

def detrazioneTempestiva (annoNascitaDiritto annoDichiarazione : Nat) : Bool :=
  annoDichiarazione ≥ annoNascitaDiritto && annoDichiarazione ≤ annoNascitaDiritto + 2

theorem detrazione_termine : detrazioneTempestiva 2026 2028 = true ∧
    detrazioneTempestiva 2026 2029 = false := by decide

/-- What an input is used for. -/
inductive Utilizzo
  | imponibili
  /-- exempt or out-of-scope operations, with the c. 3 exceptions -/
  | esentiONonSoggette (eccezioneC3 : Bool)
  /-- prize promotions: never deductible -/
  | manifestazioniPremio
  deriving DecidableEq, Repr

/-- The exceptions of art. 56 c. 3. -/
inductive EccezioneC3
  /-- a) operations of artt. 45, 48, 49 and assimilated, incl. artt. 16 and 39 -/
  | a_esportazioniEAssimilate
  /-- b) art. 37 c. 1 a)–d) operations; `controparteExtraUEOBeniEsportati` =
  made to persons established outside the EU or relating to goods to be
  exported outside the EU -/
  | b_finanziarie (controparteExtraUEOBeniEsportati : Bool)
  /-- c) operations outside Italy; `franchigiaTransfrontaliera` = under the
  cross-border franchigia of titolo XVII, capo II; `detraibileSeInItalia` = they
  would give the right to deduct if made in Italy -/
  | c_fuoriTerritorio (franchigiaTransfrontaliera detraibileSeInItalia : Bool)
  /-- d) art. 5 c. 3 a), b), d), e) -/
  | d_nonCessioniArt5
  /-- e) investment-gold supplies (art. 37 c. 1 n)); `produttoreOTrasformatore`
  = made by persons who produce investment gold or turn gold into it -/
  | e_oro (produttoreOTrasformatore : Bool)
  /-- f) art. 37 c. 3 supplies to platforms -/
  | f_versoPiattaforme
  /-- g) art. 139 c. 1 operations -/
  | g_art139
  deriving DecidableEq, Repr

/-- @fonte tu_iva 56 3
The c. 2 non-deductibility does not apply to operations a)–g): b) only towards
persons established outside the EU or for goods to be exported; c) only if
not under the cross-border franchigia and deductible if made in Italy; e) only
for producers or transformers of investment gold. -/
def eccezioneC3 : EccezioneC3 → Bool
  | .b_finanziarie q => q
  | .c_fuoriTerritorio franchigia detraibile => !franchigia && detraibile
  | .e_oro p => p
  | _ => true

/-- @fonte tu_iva 56 2
Input tax on goods and services for exempt or out-of-scope operations is not
deductible (save art. 59); never for prize promotions. -/
def detraibileUtilizzo : Utilizzo → Bool
  | .imponibili => true
  | .esentiONonSoggette ecc => ecc
  | .manifestazioniPremio => false

/-- @fonte tu_iva 56 4
For mixed use with out-of-scope operations, private or non-business use, or
the cross-border franchigia, the share attributable is not deductible,
determined by objective criteria (an input percentage). -/
def detrazioneUsoPromiscuo (imposta : Euro) (quotaNonDetraibilePct : Int) : Euro :=
  imposta - pct imposta quotaNonDetraibilePct 100

/-- @fonte tu_iva 56 5
For taxpayers with both deductible and art. 37 exempt operations, deduction is
pro rata: the art. 57 percentage; during the year provisionally the previous
year's percentage (new businesses: a presumed one), adjusted at year end.
Returns (provisional deduction, year-end adjustment). -/
def detrazioneProRata (impostaAcquisti : Euro) (percentualeProvvisoria percentualeDefinitiva : Int) : Euro × Euro :=
  let provv := pct impostaAcquisti percentualeProvvisoria 100
  (provv, pct impostaAcquisti percentualeDefinitiva 100 - provv)

/-- @fonte tu_iva 56 6
Except for producers/transformers of c. 3 e), the limits of cc. 1–5 do not
apply to tax on purchases of investment gold, on purchases and imports of other
gold to be turned into investment gold by or for them, and on services
changing the form, weight or purity of gold. -/
def oroFuoriLimiti (produttoreOTrasformatore acquistoOroQualificato : Bool) : Bool :=
  !produttoreOTrasformatore && acquistoOroQualificato

/-- @fonte tu_iva 56 7
Tax on intra-EU acquisitions in business is deductible under cc. 1–6 and the
limits of artt. 57–60. -/
def detraibileAcquistoIntra (esercizioImpresa : Bool) (u : Utilizzo) : Bool :=
  esercizioImpresa && detraibileUtilizzo u

/-- @fonte tu_iva 56 8
Undivided-ownership cooperatives may deduct tax on purchases for services to
member-assignees for the use of the property, from 1 January 1990 (yyyymmdd). -/
def detraibileCooperativaIndivisa (data : Nat) : Bool := data ≥ 19900101

/-! ## Art. 57 — Percentuale di detrazione -/

/-- Operations of a year for the pro-rata. -/
structure OperazioniAnno where
  /-- operations giving the right to deduct -/
  conDiritto : Euro
  /-- exempt operations -/
  esenti : Euro
  /-- excluded by c. 2: sales of depreciable assets, art. 63 c. 5 transfers,
  art. 5 c. 3 a), b), d), e), art. 37 c. 1 gg), and art. 37 c. 1 a)–m) when
  not the own activity or ancillary to taxable ones -/
  esclusiConDiritto : Euro := 0
  esclusiEsenti : Euro := 0

/-- Rounding of c. 1: «arrotondata all'unità superiore o inferiore a seconda che
la parte decimale superi o meno i cinque decimi». -/
def arrotondaPercentuale (num den : Int) : Int :=
  if den ≤ 0 then 0 else
  let q := num * 100 / den
  let resto := num * 100 - q * den
  if resto * 2 > den then q + 1 else q

/-- @fonte tu_iva 57 1
Percentage = deductible operations / (deductible + exempt) of the year,
rounded to the nearest unit (exactly .5 rounds down). -/
def percentualeDetrazioneLorda (conDiritto esenti : Euro) : Int :=
  arrotondaPercentuale conDiritto (conDiritto + esenti)

/-- @fonte tu_iva 57 2
Excluded from the computation: depreciable-asset sales, art. 63 c. 5
transfers, art. 5 c. 3 a), b), d), e), art. 37 c. 1 gg), and the art. 37 c. 1
a)–m) operations that are not own activity or are ancillary to taxable ones
(their dedicated inputs stay non-deductible). -/
def percentualeDetrazione (o : OperazioniAnno) : Int :=
  percentualeDetrazioneLorda (o.conDiritto - o.esclusiConDiritto) (o.esenti - o.esclusiEsenti)

theorem prorata_ex : percentualeDetrazioneLorda 755 245 = 75 ∧
    percentualeDetrazioneLorda 7551 2449 = 76 ∧ percentualeDetrazioneLorda 7449 2551 = 74 := by decide

/-! ## Art. 58 — Limitazioni oggettive -/

/-- Kinds of purchase for art. 58 c. 1. -/
inductive BeneArt58
  /-- a) aircraft, components and parts -/
  | a_aeromobile
  /-- b) table B goods, pleasure ships and boats, components -/
  | b_tabellaBDiporto
  /-- c) road motor vehicles (≤ 3,500 kg, ≤ 8 seats besides the driver), not table B d) -/
  | c_veicolo
  /-- d) fuel, lubricants, leasing, custody, repair, use (incl. tolls) of a)–c) -/
  | d_carburantiGestione (percentualeMezzo : Int) (pagamentoTracciato : Bool)
  /-- e) passenger transport -/
  | e_trasportoPersone
  /-- f) food and drink -/
  | f_alimentiBevande (mensaODistributori : Bool)
  /-- g) entertainment expenses as defined for income tax -/
  | g_rappresentanza (costoUnitario : Euro)
  /-- h) residential buildings: purchase, lease, maintenance, management -/
  | h_abitativo (costruttrice : Bool) (esentiLetteraHConProRata : Bool)
  | altro

/-- Facts on the acquirer for art. 58. -/
structure FattiAcquirente58 where
  /-- the good is the object of the business's own activity -/
  attivitaPropria : Bool
  /-- a): used exclusively as an instrumental asset in the own activity -/
  esclusivamenteStrumentale : Bool := false
  /-- c): used exclusively in the business, art or profession -/
  usoEsclusivo : Bool := false
  /-- c): commercial agent or representative -/
  agenteRappresentante : Bool := false
  /-- arts and professions (excluded from a), b)) -/
  professionista : Bool := false

/-- @fonte tu_iva 58 1
Deductible percentage of input tax: a) aircraft only if own activity or
exclusively instrumental, never for professionals; b) table B and pleasure craft
only if own activity, never for professionals; c) vehicles 40 % unless used
exclusively in the business (100 % if own activity or for agents); d) fuel etc.
at the same percentage as the vehicle, with traceable payment; e) passenger
transport only if own activity; f) food and drink only if own activity or
canteens/vending in the premises; g) entertainment only for goods «di costo
unitario non superiore ad euro cinquanta»; h) residential buildings only for
builders, or for those with art. 37 c. 1 h) exempt operations affecting the
pro rata. -/
def percentualeDetraibileArt58 (b : BeneArt58) (f : FattiAcquirente58) : Int :=
  match b with
  | .a_aeromobile =>
      if f.professionista then 0 else if f.attivitaPropria || f.esclusivamenteStrumentale then 100 else 0
  | .b_tabellaBDiporto => if f.professionista then 0 else if f.attivitaPropria then 100 else 0
  | .c_veicolo =>
      if f.attivitaPropria || f.agenteRappresentante || f.usoEsclusivo then 100 else 40
  | .d_carburantiGestione p tracciato => if tracciato then p else 0
  | .e_trasportoPersone => if f.attivitaPropria then 100 else 0
  | .f_alimentiBevande mensa => if f.attivitaPropria || mensa then 100 else 0
  | .g_rappresentanza c => if c ≤ 5000 then 100 else 0
  | .h_abitativo costr esentiH => if costr || esentiH then 100 else 0
  | .altro => 100

/-- Road motor vehicle as defined in art. 58 c. 1 c). -/
def veicoloStradaleMotore (trattoreAgricolo : Bool) (massaKg postiEsclusoConducente : Nat) : Bool :=
  !trattoreAgricolo && massaKg ≤ 3500 && postiEsclusoConducente ≤ 8

theorem auto40 : percentualeDetraibileArt58 .c_veicolo { attivitaPropria := false } = 40 := rfl

/-! ## Art. 59 — Rettifica della detrazione -/

/-- @fonte tu_iva 59 1
Non-depreciable goods and services: deduction is adjusted up or down if first
use differs from the deduction made; only the first use counts. Returns the
adjustment (+ = more deduction). -/
def rettificaNonAmmortizzabili (imposta : Euro) (percentualeIniziale percentualePrimoUtilizzo : Int) : Euro :=
  pct imposta percentualePrimoUtilizzo 100 - pct imposta percentualeIniziale 100

/-- @fonte tu_iva 59 2
Depreciable goods: adjustment for the different use in the year of entry into
service or the four following years, on as many fifths of the tax as years
missing to complete the five-year period. `anno` = 0 for the year of entry. -/
def rettificaCambioUtilizzo (imposta : Euro) (percentualeIniziale percentualeNuova : Int) (anno : Nat) : Euro :=
  if anno ≥ 5 then 0 else
  let quinti : Int := 5 - anno
  (pct imposta percentualeNuova 100 - pct imposta percentualeIniziale 100) * quinti / 5

/-- @fonte tu_iva 59 3
Pro-rata adjustment on depreciable goods (and their renovation services) in
each of the four years after entry into service, if the percentage changes by
more than ten points: one fifth of the difference between the deduction made
and that at the year's percentage. If purchase and entry years differ, the
first adjustment is on the whole tax at the entry year's percentage, whatever
the gap. By option (five years, stated in the return) also for gaps ≤ 10.
Returns the yearly adjustment. -/
def rettificaProRata (imposta : Euro) (percentualeOperata percentualeAnno : Int)
    (opzioneSempre : Bool) : Euro :=
  if (percentualeAnno - percentualeOperata > 10 || percentualeOperata - percentualeAnno > 10) || opzioneSempre then
    (pct imposta percentualeAnno 100 - pct imposta percentualeOperata 100) / 5
  else 0

def primaRettificaEntrataInFunzione (imposta : Euro) (percentualeOperata percentualeAnnoEntrata : Int) : Euro :=
  pct imposta percentualeAnnoEntrata 100 - pct imposta percentualeOperata 100

theorem rettifica_ex : rettificaProRata 10000 50 70 false = 400 ∧
    rettificaProRata 10000 50 55 false = 0 := by decide

/-- @fonte tu_iva 59 4
Not depreciable for this article: unit cost «non superiore a euro 516,45», or
income-tax depreciation rate above 25 %. -/
def ammortizzabileArt59 (ammortizzabileCivilistico : Bool) (costoUnitario : Euro) (coefficientePct : Nat) : Bool :=
  ammortizzabileCivilistico && costoUnitario > 51645 && coefficientePct ≤ 25

/-- @fonte tu_iva 59 5
Sale of a depreciable good during the adjustment period: single adjustment for
the remaining years, at 100 % if the sale is taxable, but the extra deduction
cannot exceed the tax on the sale. `anniMancanti` of `periodo` (5 or 10). -/
def rettificaCessione (imposta : Euro) (percentualeOperata : Int) (anniMancanti periodo : Nat)
    (cessioneImponibile : Bool) (impostaCessione : Euro) : Euro :=
  let p : Int := if cessioneImponibile then 100 else 0
  let r := (pct imposta p 100 - pct imposta percentualeOperata 100) * anniMancanti / max periodo 1
  if r > 0 then min r impostaCessione else r

/-- @fonte tu_iva 59 6
Goods acquired by merger, demerger, transfer or contribution of a business:
cc. 1–5 run from the date the transferor acquired them; transferors must give
the transferees the data. Returns the reference date. -/
def dataRiferimentoRettifica (dataAcquistoDante : Giorno) (_dataOperazioneStraordinaria : Giorno) : Giorno :=
  dataAcquistoDante

/-- @fonte tu_iva 59 7
Intangibles of art. 112 TUIR count as depreciable; buildings are always
depreciable with a ten-year period from purchase or completion (for building
land, from completion of the buildings); tax on units in unitary complexes is
apportioned by m², m³ or similar parameters. Returns the adjustment period in
years. -/
def periodoRettifica (fabbricatoOArea : Bool) : Nat := if fabbricatoOArea then 10 else 5

def impostaUnita (impostaComplessiva : Euro) (parametroUnita parametroTotale : Int) : Euro :=
  impostaComplessiva * parametroUnita / max parametroTotale 1

/-- @fonte tu_iva 59 8
Adjustments are made in the return for the year of the triggering events,
based on the mandatory accounts. -/
def annoRettifica (annoEvento : Nat) : Nat := annoEvento

/-! ## Art. 60 — Enti non commerciali -/

/-- @fonte tu_iva 60 1
Persons with a non-exclusive economic activity deduct input tax on mixed-use
goods only for the share of that activity, by objective criteria. -/
def detrazioneEnteMisto (imposta : Euro) (quotaAttivitaEconomicaPct : Int) : Euro :=
  pct imposta quotaAttivitaEconomicaPct 100

/-- @fonte tu_iva 60 2
Public and private entities and companies under c. 1 keep separate accounts for
a) activities as taxable persons, b) others, as a condition of deduction. -/
def detrazioneEnteAmmessa (contabilitaSeparata : Bool) : Bool := contabilitaSeparata

/-- Kinds of entity for art. 60 c. 3. -/
inductive EnteArt60
  /-- regions, provinces, municipalities and their consortia, universities,
  research bodies -/
  | territorialeUniversitaRicerca
  /-- public welfare, charity and social-security bodies, ACI and automobile
  clubs, chambers of commerce -/
  | assistenzaPrevidenzaACICamere
  /-- any other entity or company within c. 1 -/
  | altroSoggettoC1
  | estraneo
  deriving DecidableEq, Repr

/-- How the separate accounts of c. 2 are kept. -/
inductive ModoContabilitaSeparata
  /-- inside the mandatory public accounting, with its rules -/
  | nellaContabilitaPubblica
  /-- separate accounts under c. 2 -/
  | separataC2
  | nonRichiesta
  deriving DecidableEq, Repr

/-- @fonte tu_iva 60 3
Regions, provinces, municipalities and consortia, universities, research bodies
keep the c. 2 separate accounts «nell'ambito … della contabilità pubblica
obbligatoria»; c. 2 also applies to public welfare and social-security bodies,
ACI and automobile clubs, chambers of commerce. -/
def contabilitaSeparataInContabilitaPubblica : EnteArt60 → ModoContabilitaSeparata
  | .territorialeUniversitaRicerca => .nellaContabilitaPubblica
  | .assistenzaPrevidenzaACICamere | .altroSoggettoC1 => .separataC2
  | .estraneo => .nonRichiesta

/-! ## Art. 61 — Scissioni -/

/-- Effects of a demerger transferring businesses (art. 61 c. 1). -/
structure EffettiScissione where
  /-- a) IVA rights and obligations on the transferred businesses pass to the beneficiaries -/
  obblighiTrasferiti : Bool
  /-- b) newly formed beneficiaries with a changed object use a presumed pro rata -/
  percentualePresunta : Bool
  /-- c) adjustment runs from the demerged company's purchase date -/
  dataAcquistoScissa : Bool
  /-- d) the beneficiary may use the plafond after notice in the art. 68 c. 3 return -/
  plafondConComunicazione : Bool

/-- @fonte tu_iva 61 1
a) obligations and rights pass to the beneficiaries; b) new beneficiaries with
a changed object use a presumed percentage, adjusted in the annual return;
c) adjustment rules (the text says «di cui all'articolo 57», meaning art. 59)
continue from the demerged company's purchase dates; d) the beneficiary may buy
without tax (artt. 45 c. 1 d), c. 2, 44 c. 1 a)) after notice in the art. 68
c. 3 return. -/
def effettiScissione (trasferimentoAzienda nuovaConOggettoDiverso comunicazione : Bool) : EffettiScissione :=
  { obblighiTrasferiti := trasferimentoAzienda
    percentualePresunta := trasferimentoAzienda && nuovaConOggettoDiverso
    dataAcquistoScissa := trasferimentoAzienda
    plafondConComunicazione := trasferimentoAzienda && comunicazione }

/-! ## Art. 62 — Volume d'affari -/

/-- An operation for the volume d'affari. -/
structure OperazioneVA where
  /-- amount under artt. 27–29, after art. 92 variations -/
  importo : Euro
  /-- sale of depreciable assets (incl. B.I.3, B.I.4 intangibles) -/
  beneAmmortizzabile : Bool := false
  /-- internal transfer under art. 63 c. 5 -/
  passaggioInterno : Bool := false
  /-- recorded under art. 87 (retail), gross of tax -/
  corrispettivoLordo : Bool := false

/-- @fonte tu_iva 62 1
Volume d'affari: total supplies recorded (or to be recorded) in the calendar
year under artt. 86–87, with art. 92 variations, excluding depreciable-asset
sales and art. 63 c. 5 transfers. -/
def volumeAffariLordo (ops : List OperazioneVA) : Euro :=
  somma ((ops.filter fun o => !o.beneAmmortizzabile && !o.passaggioInterno).map (·.importo))

/-- @fonte tu_iva 62 2
Amounts per artt. 27–29 (also non-taxable or exempt); retail takings recorded
under art. 87 count net of the art. 109 c. 2 reduction (an input fraction). -/
def volumeAffari (ops : List OperazioneVA) (scorporoArt109 : Int × Int) : Euro :=
  somma ((ops.filter fun o => !o.beneAmmortizzabile && !o.passaggioInterno).map fun o =>
    if o.corrispettivoLordo then scorporo o.importo scorporoArt109 else o.importo)

/-! ## Art. 63 — Esercizio di più attività -/

/-- @fonte tu_iva 63 1
Several activities: tax applies jointly on the total volume, save cc. 2–5.
Returns the number of separate tax computations. -/
def numeroLiquidazioni (impresaEProfessione : Bool) (opzioniSeparate obbligoSeparato : Nat) : Nat :=
  1 + (if impresaEProfessione then 1 else 0) + opzioniSeparate + obbligoSeparato

/-- @fonte tu_iva 63 2
Business and profession together: tax applies separately to each, on its own
volume. -/
def separazioneImpresaProfessione (impresa professione : Bool) : Bool := impresa && professione

/-- @fonte tu_iva 63 3
Option for separate application for some activities, communicated in the
previous year's return or at start; deduction requires separate accounts and is
excluded for non-depreciable goods in mixed use. Lasts at least three years;
not revocable until the adjustment period ends if depreciable goods were bought
(«di cui all'articolo 57», meaning art. 59). Revocation in the annual return,
effective from the current year. Also for exempt residential vs other property
lettings/sales, and portfolio management vs art. 37 activities. -/
def revocaOpzioneSeparazioneAmmessa (annoOpzione annoRevoca : Nat) (fineRettifica : Option Nat) : Bool :=
  annoRevoca ≥ annoOpzione + 3 &&
    match fineRettifica with
    | some f => annoRevoca > f
    | none => true

def detrazioneAttivitaSeparata (contabilitaSeparata beneNonAmmortizzabilePromiscuo : Bool) : Bool :=
  contabilitaSeparata && !beneNonAmmortizzabilePromiscuo

/-- Activities always separate under art. 63 c. 4. -/
inductive AttivitaSeparataObbligatoria
  /-- retail trade of art. 87 c. 3, with ancillary and non-core activities -/
  | commercioMinuto
  /-- art. 133 agricultural scheme, «fermo restando il disposto del comma 2 dello
  stesso articolo» (the definition of agricultural producer):
  `produttoreAgricoloArt133c2` = the person qualifies under art. 133 c. 2 -/
  | agricoltura133 (produttoreAgricoloArt133c2 : Bool)
  /-- art. 139 c. 6 activities, only those for which the art. 56 deduction is
  applied on a flat-rate basis -/
  | forfettarie139c6 (detrazioneForfettaria : Bool)
  /-- art. 142 c. 5 activities -/
  | art142c5
  deriving DecidableEq, Repr

/-- @fonte tu_iva 63 4
Tax applies «in ogni caso separatamente» to retail (art. 87 c. 3), art. 133,
art. 139 c. 6 (flat deduction) and art. 142 c. 5 activities. -/
def separazioneObbligatoria : AttivitaSeparataObbligatoria → Bool
  | .agricoltura133 p => p
  | .forfettarie139c6 f => f
  | _ => true

/-- An internal transfer between separate activities. -/
inductive PassaggioInterno
  /-- services to an activity with reduced or flat deduction: a service at normal value -/
  | servizio (valoreNormale : Euro)
  /-- goods between separate activities: invoiced (artt. 72 ss.) at normal value -/
  | bene (valoreNormale : Euro)
  /-- goods to or from retail (art. 87 c. 3): no tax, recorded at purchase
  price by the next working day -/
  | beneCommercioMinuto (prezzoAcquisto : Euro)

/-- @fonte tu_iva 63 5
With separate activities, mixed-use inputs are deductible for the part of
each; transfers of services to reduced/flat-deduction activities are services
at normal value; goods transfers are invoiced at normal value (artt. 86, 88 in
the same month); to or from retail no tax but recording at purchase price by
the next non-holiday day. One annual return for all, and payments net. Returns
(taxable amount, tax due on transfer?). -/
def passaggioInterno (p : PassaggioInterno) : Euro × Bool :=
  match p with
  | .servizio v | .bene v => (v, true)
  | .beneCommercioMinuto c => (c, false)

end LeanLeggi.Codice.Iva
