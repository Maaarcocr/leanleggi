import LeanLeggi.Codice.ImposteRedditi.VocabolarioC
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 244–255

Substitute taxes on property gains and revalued land, flat taxes for new
residents and foreign pensioners, and the SIIQ regime (artt. 248–255).

Non-normative commi of this file:

@nonnormativo tu_imposte_redditi 247 9 only delegates the modalities of the regime to a provvedimento of the Agenzia
@nonnormativo tu_imposte_redditi 255 1 only delegates to a ministerial decree the implementing rules a)-l) of the SIIQ regime
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteC
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.VocC

/-! ## Art. 244 — Plusvalenze immobiliari, imposta sostitutiva -/
namespace A244

/-- @fonte tu_imposte_redditi 244 1
On sales of property bought or built «da non piu' di cinque anni», at the
seller's request to the notary, the gain bears a 26 % substitute tax instead of
the art. 76 c. 1 b) rules; the notary applies and pays it out of funds from the
seller and reports the data to the Agenzia. -/
def sostitutiva (anniDalPossesso : Nat) (richiestaAlNotaio : Bool) (plusvalenza : Euro) : Option Euro :=
  if anniDalPossesso ≤ 5 && richiestaAlNotaio then some (pct (max 0 plusvalenza) 26 100) else none

def versaIlNotaio (richiesta : Bool) : Option Applicante := if richiesta then some .intermediario else none

/-- @fonte tu_imposte_redditi 244 2
Those using c. 1 and art. 299 c. 10 TU adempimenti are excluded from the
checks of art. 1 c. 495 L. 266/2005 and from artt. 253 c. 3 and 299 c. 1 TU
adempimenti; if the agreed price is hidden, even partly, taxes are due «sull'
intero importo». Returns the price on which taxes are computed. -/
def baseConOccultamento (corrispettivoDichiarato corrispettivoPattuito : Euro) : Euro :=
  if corrispettivoDichiarato < corrispettivoPattuito then corrispettivoPattuito else corrispettivoDichiarato

def esclusoDaiControlli (avvalsoComma1EArt299c10 : Bool) : Bool := avvalsoComma1EArt299c10

/-- @fonte tu_imposte_redditi 244 3
Gains under art. 76 c. 1 c) may also bear the c. 1 substitute tax. -/
def ammessaPerArt76c (plusvalenzaArt76c : Bool) : Bool := plusvalenzaArt76c

/-- @fonte tu_imposte_redditi 244 4
Art. 76 c. 1 c) applies to sales «a decorrere dal 1° gennaio 2024» (dates
yyyymmdd). -/
def art76cApplicabile (dataCessione : Nat) : Bool := dataCessione ≥ 20240101

end A244

/-! ## Art. 245 — Rideterminazione del valore dei terreni -/
namespace A245

/-- @fonte tu_imposte_redditi 245 1
«Entro il 30 novembre di ciascun anno» taxpayers may opt, for building and
agricultural land held at 1 January, to use as cost the value at 1 January
set by a sworn appraisal of a registered engineer, architect, surveyor,
agronomist, agricultural or building expert. -/
def costoRiconosciuto (opzione : Bool) (costoStorico valorePerizia : Euro) : Euro :=
  if opzione then valorePerizia else costoStorico

/-- @fonte tu_imposte_redditi 245 2
The substitute tax «e' pari al 18 per cento del valore» appraised, paid by
30 November of the option year. -/
def imposta (valorePerizia : Euro) : Euro := pct valorePerizia 18 100

def termine : Nat × Nat := (11, 30)

/-- @fonte tu_imposte_redditi 245 3
Up to three equal annual instalments from 30 November; instalments after the
first bear «interessi nella misura del 3 per cento annuo». Returns the
amounts of the three instalments including interest (k-th instalment carries
k-1 years of interest). -/
def rate (imposta : Euro) : List Euro :=
  let r := imposta / 3
  [imposta - 2 * r, r + pct r 3 100, r + pct r 6 100]

theorem rate_terreni : rate 300 = [100, 103, 106] := by decide

/-- @fonte tu_imposte_redditi 245 4
The appraisal, with its author's data, the owner's tax code and the payment
receipts, is kept and shown on request; it must be drafted and sworn by the
30 November deadline (dates as (month, day) of the same year). -/
def periziaTempestiva (dataGiuramento : Nat × Nat) : Bool :=
  dataGiuramento.1 < 11 || (dataGiuramento.1 = 11 && dataGiuramento.2 ≤ 30)

/-- @fonte tu_imposte_redditi 245 5
The cost of the appraisal increases the land's purchase value to the extent
actually borne by the taxpayer. -/
def valoreConPerizia (valoreRideterminato costoPeriziaACarico : Euro) : Euro :=
  valoreRideterminato + costoPeriziaACarico

/-- @fonte tu_imposte_redditi 245 6
The revalued figure is the minimum normal value for income, registration,
mortgage and cadastral taxes. -/
def valoreMinimo (valoreDichiaratoAtto valoreRideterminato : Euro) : Euro :=
  max valoreDichiaratoAtto valoreRideterminato

end A245

/-! ## Art. 246 — Neo-residenti: imposta forfetaria sui redditi esteri -/
namespace A246

/-- @fonte tu_imposte_redditi 246 1
Individuals moving residence to Italy may opt to put foreign income (art. 185
c. 2 criteria) under the substitute tax, if not resident «per un tempo almeno
pari a nove periodi d'imposta nel corso dei dieci precedenti»; capital gains
on qualified holdings (art. 76 c. 1 d)) realised in the first five option
periods are excluded. -/
def requisito (periodiResidenteNegliUltimi10 : Nat) : Bool := periodiResidenteNegliUltimi10 ≤ 1

def redditoCoperto (anniDiOpzione : Nat) (plusvalenzaQualificata : Bool) : Bool :=
  !(plusvalenzaQualificata && anniDiOpzione ≤ 5)

/-- @fonte tu_imposte_redditi 246 2
Flat tax «nella misura di euro 300.000 per ciascun periodo d'imposta»,
whatever the income; 50,000 for each family member of c. 6; paid in one go by
the balance deadline; IRPEF rules for assessment etc.; not deductible from
any other tax or contribution. -/
def impostaAnnua (familiariEstesi : Nat) : Euro := 30000000 + 5000000 * familiariEstesi

theorem due_familiari : impostaAnnua 2 = 40000000 := by decide

/-- @fonte tu_imposte_redditi 246 3
The option requires a favourable ruling (art. 11 c. 1 f) L. 212/2000), is made
by the deadline of the return for the year of the move and takes effect from
that year; it states the last jurisdictions of residence, which the Agenzia
informs. -/
def opzioneValida (interpelloFavorevole entroTermineDichiarazione giurisdizioniIndicate : Bool) : Bool :=
  interpelloFavorevole && entroTermineDichiarazione && giurisdizioniIndicate

/-- @fonte tu_imposte_redditi 246 4
Revocable; ends anyway «decorsi quindici anni» from the first period; ends on
non-payment or partial payment; past effects stay; revocation or forfeiture
bar a new option. Returns whether the option covers period `anno`. -/
def efficace (primoAnno anno : Nat) (revocataOdecaduta : Bool) : Bool :=
  !revocataOdecaduta && anno ≥ primoAnno && anno < primoAnno + 15

def nuovaOpzioneAmmessa (giaRevocataODecaduta : Bool) : Bool := !giaRevocataODecaduta

/-- @fonte tu_imposte_redditi 246 5
They may exclude income of one or more States (on opting or later); only
then such income is taxed ordinarily with the foreign tax credit; the State
of production follows art. 25. -/
def regimeOrdinarioPerStato (statoEscluso : Bool) : Bool := statoEscluso

/-- @fonte tu_imposte_redditi 246 6
The option may be extended to family members of art. 433 c.c. meeting c. 1;
extension revocable per member; the main person's revocation or forfeiture
extends to them; a member's forfeiture for non-payment does not affect the
main person. Returns (main person still in, member still in). -/
def effettiDecadenza (decadutoPrincipale decadutoFamiliare : Bool) : Bool × Bool :=
  (!decadutoPrincipale, !decadutoPrincipale && !decadutoFamiliare)

/-- @fonte tu_imposte_redditi 246 7
Not cumulable with artt. 225 and 226 cc. 1-5. -/
def cumulabile (conArt225 conArt226 : Bool) : Bool := !(conArt225 || conArt226)

end A246

/-! ## Art. 247 — Pensionati esteri nel Mezzogiorno -/
namespace A247

/-- Facts for the 7 % option. -/
structure Pensionato where
  /-- holder of foreign pension income (art. 51 c. 2 a)) -/
  pensioneEstera : Bool
  /-- moves to a municipality of Sicilia, Calabria, Sardegna, Campania, Basilicata,
  Abruzzo, Molise, Puglia, or of the 2016 and 2009 earthquake lists -/
  comuneAmmesso : Bool
  popolazioneComune : Nat
  /-- c. 2: tax periods resident in Italy in the five before -/
  periodiResidenteUltimi5 : Nat
  /-- c. 2: comes from a country with an administrative-cooperation agreement -/
  paeseConAccordi : Bool

/-- @fonte tu_imposte_redditi 247 1
Foreign pensioners moving to listed municipalities «avente comunque una
popolazione non superiore a 30.000 abitanti» may put foreign income of any
category under a flat substitute tax «con aliquota del 7 per cento». -/
def comuneValido (p : Pensionato) : Bool := p.comuneAmmesso && p.popolazioneComune ≤ 30000

def imposta (redditiEsteri : Euro) : Euro := pct redditiEsteri 7 100

/-- @fonte tu_imposte_redditi 247 2
Only those not resident in the five periods before the option takes effect,
moving from countries with administrative-cooperation agreements. -/
def puoOptare (p : Pensionato) : Bool :=
  p.pensioneEstera && comuneValido p && p.periodiResidenteUltimi5 = 0 && p.paeseConAccordi

/-- @fonte tu_imposte_redditi 247 3
They state their last jurisdictions of residence; the Agenzia informs them. -/
def giurisdizioniIndicate (indicate : List String) : Bool := !indicate.isEmpty

/-- @fonte tu_imposte_redditi 247 4
«valida per i primi nove periodi d'imposta successivi a quello in cui
diviene efficace» (so the effective period plus nine). -/
def coperto (annoEfficacia anno : Nat) : Bool := anno ≥ annoEfficacia && anno ≤ annoEfficacia + 9

/-- @fonte tu_imposte_redditi 247 5
Exercised in the return for the year of the move, effective from that year. -/
def annoEfficacia (annoTrasferimento : Nat) : Nat := annoTrasferimento

/-- @fonte tu_imposte_redditi 247 6
Paid in one go by the balance deadline; income-tax rules apply; not
deductible from any other tax or contribution. -/
def termine : Termine := .saldoImposteRedditi

/-- @fonte tu_imposte_redditi 247 7
Revocable (past effects stay); no effect if requirements are found missing,
ends when they cease; ends on non-payment «salvo che il versamento … venga
effettuato entro la data di scadenza del pagamento del saldo relativo al
periodo d'imposta successivo», with penalties (art. 38 c. 1 TU sanzioni) and
interest; revocation or forfeiture bar a new option.
`ritardoInPeriodi` = how many balance deadlines late the payment was. -/
def decadePerVersamento (versato : Bool) (ritardoInPeriodi : Nat) : Bool :=
  !versato || ritardoInPeriodi > 1

def sanzioneDovuta (ritardoInPeriodi : Nat) : Bool := ritardoInPeriodi ≥ 1

/-- @fonte tu_imposte_redditi 247 8
They may exclude income of one or more States, which is then taxed ordinarily
with the foreign tax credit (State identified under art. 25). -/
def regimeOrdinarioPerStato (statoEscluso : Bool) : Bool := statoEscluso

end A247

/-! ## Artt. 248–255 — SIIQ -/
namespace SIIQ

/-- Ownership facts of art. 248 c. 1. -/
structure Assetto where
  spaResidente : Bool
  /-- shares traded on regulated markets of EU / white-listed EEA States -/
  quotata : Bool
  /-- largest holder's share of votes / of profit rights -/
  maxVoti : Frazione
  maxUtili : Frazione
  /-- share of the stock held by holders with ≤ 2 % votes and ≤ 2 % profits -/
  flottante : Frazione
  /-- capital already listed (25 % requirement waived) -/
  giaQuotata : Bool

/-- @fonte tu_imposte_redditi 248 1
From the period after the one in progress at 30 June 2007, listed resident
SpA mainly letting property, where no holder has «piu' del 60 per cento dei
diritti di voto … e piu' del 70 per cento dei diritti di partecipazione agli
utili» and at least 25 % is held by holders under 2 % (waived if already
listed), may opt for the regime; if 60 % is exceeded through extraordinary or
market operations the regime is suspended until restored. -/
def requisitiPartecipativi (a : Assetto) : Bool :=
  !(oltre a.maxVoti 60 100) && !(oltre a.maxUtili 70 100) &&
  (a.giaQuotata || almeno a.flottante 25 100)

def ammessa (a : Assetto) (prevalenzaLocazione : Bool) : Bool :=
  a.spaResidente && a.quotata && prevalenzaLocazione && requisitiPartecipativi a

def sospeso (superato60PerOperazioni : Bool) : Bool := superato60PerOperazioni

/-- @fonte tu_imposte_redditi 248 2
Ownership requirements are checked within the first option period (regime
from its start); if only the 25 % one is met, the 60 % may be met in the next
two years, the regime starting from the year it is; meanwhile IRES and IRAP
apply and the entry taxes are paid provisionally; if access fails, the taxes
are redetermined by the end of the fourth period after the option, and those
paid provisionally become a tax credit. Returns the first year of the regime. -/
def primoAnnoRegime (annoOpzione : Nat) (annoVerifica60 : Option Nat) (requisito25AlPrimo : Bool) : Option Nat :=
  match annoVerifica60 with
  | some a =>
      if a = annoOpzione then some a
      else if requisito25AlPrimo && a ≤ annoOpzione + 2 then some a else none
  | none => none

def termineRideterminazione (annoOpzione : Nat) : Nat := annoOpzione + 4

/-- Balance-sheet and income facts for the prevalence test (c. 3). -/
structure Prevalenza where
  /-- let property (owned or other real right), plus SIIQ/SIINQ holdings among
  financial fixed assets, holdings in c. 4 companies and art. 251 c. 4 funds -/
  attivoLocazione : Euro
  attivoTotale : Euro
  /-- rents, qualifying dividends and fund proceeds, and on sales only the gains -/
  ricaviLocazione : Euro
  componentiPositivi : Euro

/-- @fonte tu_imposte_redditi 248 3
Letting is prevalent if the let property is «almeno l'80 per cento
dell'attivo patrimoniale» and its revenues «almeno l'80 per cento dei
componenti positivi»; qualifying holdings count; on sales only gains count;
separate accounts are required. -/
def prevalente (p : Prevalenza) : Bool :=
  100 * p.attivoLocazione ≥ 80 * p.attivoTotale && 100 * p.ricaviLocazione ≥ 80 * p.componentiPositivi

/-- @fonte tu_imposte_redditi 248 4
Joint option for unlisted resident SpA, SApA, srl with capital not below
art. 2327 c.c., mainly letting, in which 1) a SIIQ/SIINQ holds more than 50 %
of votes and profits, or 2) SIIQs/SIINQs and real-estate AIFs (≥ 80 % in let
property) jointly hold 100 %, the SIIQs having at least 50 %; the subsidiary
must use IAS/IFRS. -/
def siinqAmmessa (capitaleSopraMinimo prevalenzaLocazione nonQuotataResidente : Bool)
    (quotaSIIQ quotaSIIQEFIA : Frazione) : Bool :=
  capitaleSopraMinimo && prevalenzaLocazione && nonQuotataResidente &&
  (oltre quotaSIIQ 50 100 || (almeno quotaSIIQEFIA 100 100 && almeno quotaSIIQ 50 100))

/-- @fonte tu_imposte_redditi 248 5
The regime also covers PEs, mainly letting, of companies resident in EU /
white-listed EEA States; their letting income bears a 20 % substitute tax
replacing income taxes and IRAP, paid by the balance deadline. -/
def impostaSO (residenteUESEELista prevalente : Bool) (redditoLocazioneSO : Euro) : Euro :=
  if residenteUESEELista && prevalente then pct redditoLocazioneSO 20 100 else 0

/-- @fonte tu_imposte_redditi 248 6
«Le SIIQ non costituiscono Organismi di investimento collettivo del
risparmio». -/
def eOICR : Bool := false

/-- @fonte tu_imposte_redditi 249 1
The option is made in the return filed in the period before the one it
applies to (for 2010, by 30 April 2010); it is irrevocable and the company
must call itself «Societa' di investimento immobiliare quotata» (SIIQ) in
its name and documents. -/
def primoPeriodo (annoDichiarazione : Nat) : Nat := annoDichiarazione + 1

def revocabile : Bool := false

/-- @fonte tu_imposte_redditi 250 1
Entry realises at normal value the let property held at the end of the last
ordinary year; net gains bear a substitute tax for IRES and IRAP «con
l'aliquota del 20 per cento». -/
def impostaIngresso (plusvalenze minusvalenze : Euro) : Euro :=
  pct (max 0 (plusvalenze - minusvalenze)) 20 100

/-- @fonte tu_imposte_redditi 250 2
Property held for sale may also be put under the substitute tax, art. 251 c. 1
still applying. -/
def includibiliImmobiliMerce (scelta : Bool) : Bool := scelta

/-- @fonte tu_imposte_redditi 250 3
Up to five equal annual instalments, the first by the IRES balance deadline
of the year before the SIIQ status; set-off allowed; instalments after the
first bear interest at the discount rate plus one point (rates in basis
points). Returns the interest on instalment k. -/
def interessiRata (k : Nat) (rata : Euro) (tassoScontoBp : Int) (anni : Nat) : Euro :=
  if k ≤ 1 then 0 else rata * (tassoScontoBp + 100) * anni / 10000

def numeroMassimoRate : Nat := 5

/-- @fonte tu_imposte_redditi 250 4
Instead, the net gains may be included in the business income of the year
before the regime, or in equal shares in that and the following years «ma non
oltre il quarto», as income from non-exempt activities. Returns the yearly
share for `n` (1-5) years. -/
def quotaAnnua (plusvalenzeNette : Euro) (anni : Nat) : Option Euro :=
  if anni ≥ 1 && anni ≤ 5 then some (plusvalenzeNette / anni) else none

/-- @fonte tu_imposte_redditi 251 1
The normal value becomes the tax value (and counts for the asset test) from
the fourth period after the one before entry; earlier sales tax ordinarily the
difference between normal value and the pre-entry tax cost net of
depreciation, and the substitute tax on them becomes a tax credit.
Returns (ordinary taxable difference, tax credit). -/
def alienazioneAnticipata (annoPrimaDellIngresso annoVendita : Nat) (valoreNormale costoAnte ammortamenti
    sostitutivaImputabile : Euro) : Euro × Euro :=
  if annoVendita < annoPrimaDellIngresso + 4 then
    (valoreNormale - (costoAnte - ammortamenti), sostitutivaImputabile)
  else (0, 0)

/-- @fonte tu_imposte_redditi 251 2
Each year at least 70 % of the net profit from letting and qualifying holdings
must be distributed; if available profit is lower, 70 % of that. -/
def distribuzioneMinima (utileLocazione utileDisponibile : Euro) : Euro :=
  pct (min utileLocazione utileDisponibile) 70 100

/-- @fonte tu_imposte_redditi 251 3
Net gains on let property and SIIQ/SIINQ/fund holdings in the exempt
management must be distributed «per il 50 per cento nei due esercizi
successivi a quello di realizzo». -/
def distribuzionePlusvalenze (plusvalenzeNette : Euro) : Euro := pct plusvalenzeNette 50 100

/-- @fonte tu_imposte_redditi 251 4
From the option, business income from letting (with qualifying dividends,
gains on let property and SIIQ/SIINQ holdings, and proceeds of Italian
real-estate funds investing ≥ 80 % in let property) «e' esente dall'imposta
sul reddito delle societa'» and IRAP (pro rata of production value); the
matching profit is taxed on the holders (art. 252); no art. 7 c. 2 DL
351/2001 withholding on such fund proceeds paid to SIIQs. -/
def imponibileIres (_redditoLocazioneEsente redditoAltreAttivita : Euro) : Euro := redditoAltreAttivita

def fondoQualificato (attivo inImmobiliLocati : Euro) : Bool := 100 * inImmobiliLocati ≥ 80 * attivo

/-- @fonte tu_imposte_redditi 251 5
Deferred components of earlier years go to letting income for the part
referable to it and to other activities for the rest (flat criteria may be
set by decree). -/
def ripartizioneQuote (quoteResidue : Euro) (quotaLocazione : Frazione) : Euro × Euro :=
  let l := quota quoteResidue quotaLocazione
  (l, quoteResidue - l)

/-- @fonte tu_imposte_redditi 251 6
Pre-regime losses may reduce the base of the entry substitute tax (art. 250)
and offset income of non-exempt activities, under the ordinary rules.
Returns (entry base after losses, residual losses). -/
def usoPerdite (baseIngresso perdite : Euro) : Euro × Euro :=
  let u := min perdite (max 0 baseIngresso)
  (baseIngresso - u, perdite - u)

/-- Kinds of recipient of SIIQ dividends (art. 252 c. 1). -/
inductive Percettore
  | altraSIIQ
  | imprenditoreConPartecipazioneInImpresa
  | societaArt82abOPersoneOSO
  | previdenzaComplementareOPEPPOOICROGestione
  | altro
  deriving DecidableEq

/-- How the withholding applies. -/
inductive Ritenuta | nessuna | acconto (aliquota : Int) | imposta (aliquota : Int)
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 252 1
Depositaries withhold «una ritenuta del 20 per cento» on letting profits paid
to anyone but other SIIQs, 15 % for the part from agreed-rent and social
housing leases; on account for businesses (a) entrepreneurs, b) partnerships,
art. 82 c. 1 a), b) entities, PEs), final in other cases; none for pension
funds, PEPP, Italian funds and managed portfolios; c. 4 subsidiaries withhold
only towards holders other than SIIQs; treaties apply to non-residents. -/
def ritenuta (p : Percettore) (quotaCanoneConcordato : Bool) : Ritenuta :=
  let al : Int := if quotaCanoneConcordato then 15 else 20
  match p with
  | .altraSIIQ => .nessuna
  | .previdenzaComplementareOPEPPOOICROGestione => .nessuna
  | .imprenditoreConPartecipazioneInImpresa => .acconto al
  | .societaArt82abOPersoneOSO => .acconto al
  | .altro => .imposta al

/-- @fonte tu_imposte_redditi 252 2
Art. 57 TU versamenti (except its c. 6) applies to the withholding as far as
compatible. -/
def rinvioArt57 (comma : Nat) : Bool := comma != 6

/-- @fonte tu_imposte_redditi 252 3
SIIQ holdings «non beneficiano comunque dei regimi di esenzione» of artt. 69
and 96. -/
def esenzioneArt69o96 : Bool := false

/-- @fonte tu_imposte_redditi 252 4
Profit reserves formed before the regime keep the ordinary rules, also for
withholding. -/
def regoleOrdinarie (riservaAnteRegime : Bool) : Bool := riservaAnteRegime

/-- @fonte tu_imposte_redditi 253 1
Failing one of the prevalence tests «per tre esercizi consecutivi» ends the
regime for good, with ordinary rules «gia' a partire dal secondo dei due
esercizi considerati» (sic). `esiti` lists the yearly test results; returns
the index of the year from which ordinary rules apply. -/
def cessazionePrevalenza : List Bool → Option Nat
  | l =>
    let rec go (i : Nat) : List Bool → Option Nat
      | a :: b :: c :: rest => if !a && !b && !c then some (i + 1) else go (i + 1) (b :: c :: rest)
      | _ => none
    go 0 l

theorem tre_mancati : cessazionePrevalenza [true, false, false, false] = some 2 := by decide

/-- @fonte tu_imposte_redditi 253 2
Failing the c. 2 distribution duty ends the regime for good «a decorrere
dallo stesso esercizio di formazione degli utili non distribuiti». -/
def cessazioneDistribuzione (annoUtili : Nat) (distribuito minimo : Euro) : Option Nat :=
  if distribuito < minimo then some annoUtili else none

/-- @fonte tu_imposte_redditi 254 1
Gains on contributing property to (or about-to-opt) SIIQs and c. 4
companies may bear, at the taxpayer's choice, a 20 % substitute tax instead
of ordinary rules, if the recipient keeps the property «per almeno tre
anni»; up to five instalments, the first by the balance deadline of the year
of contribution (art. 250 c. 3 otherwise). -/
def sostitutivaConferimento (scelta : Bool) (anniMantenimento : Nat) (plusvalenza : Euro) : Option Euro :=
  if scelta && anniMantenimento ≥ 3 then some (pct plusvalenza 20 100) else none

/-- @fonte tu_imposte_redditi 254 2
For VAT, contributions of several mainly-let buildings are operations of art.
5 c. 3 b) TU IVA (outside VAT); for registration, mortgage and cadastral
taxes they pay the fixed duty. -/
inductive TrattamentoIndiretto | fuoriCampoIVAImpostaFissa | riduzioneMeta | ordinario
  deriving DecidableEq, Repr

def trattamentoConferimento (pluralitaImmobiliPrevalentementeLocati : Bool) : TrattamentoIndiretto :=
  if pluralitaImmobiliPrevalentementeLocati then .fuoriCampoIVAImpostaFissa else .riduzioneMeta

/-- @fonte tu_imposte_redditi 254 3
Other sales and contributions to these companies get the halving of mortgage
and cadastral taxes of art. 180 c. 1 TU registro. -/
def ipoCatastaliRidotte (dovute : Euro) : Euro := dovute / 2

/-- @fonte tu_imposte_redditi 254 4
C. 1 also applies to contributions to real-estate funds (art. 37 TUF); cc. 1-2
to contributions to resident letting SpA listed and opting by the end of the
contributor's period. -/
def estensione (apportoFondo spaQuotataEOptanteEntroFinePeriodo : Bool) : Bool :=
  apportoFondo || spaQuotataEOptanteEntroFinePeriodo

/-- @fonte tu_imposte_redditi 254 5
A fund's exchange, on liquidation, of its units for SIIQ shares received for
contributed property «non costituisce realizzo» for the unit-holder, who
keeps the units' tax value; the SIIQ's book value of the contribution is the
tax value; no mandatory bid for the fund if shares are assigned «entro il
termine di 30 giorni dall'acquisto». -/
def valoreFiscaleAzioni (valoreFiscaleQuote : Euro) : Euro := valoreFiscaleQuote

def esenteOPA (giorniAssegnazione : Nat) : Bool := giorniAssegnazione ≤ 30

/-- @fonte tu_imposte_redditi 254 6
Fund contributions of several mainly-let buildings to SIIQs are outside VAT
(art. 5 c. 3 b) TU IVA) and pay fixed registration, mortgage and cadastral
duties; share sales in the c. 5 liquidation are not the fund's own business
for art. 57 c. 2 TU IVA. -/
def conferimentoFondo (pluralitaImmobiliPrevalentementeLocati : Bool) : TrattamentoIndiretto :=
  if pluralitaImmobiliPrevalentementeLocati then .fuoriCampoIVAImpostaFissa else .ordinario

/-- @fonte tu_imposte_redditi 254 7
Same treatment for in-kind assignments of several mainly-let buildings by
liquidating funds to SIIQs. -/
def assegnazioneFondo (pluralitaImmobiliPrevalentementeLocati : Bool) : TrattamentoIndiretto :=
  conferimentoFondo pluralitaImmobiliPrevalentementeLocati

end SIIQ

end LeanLeggi.Codice.ImposteRedditi.ParteC
