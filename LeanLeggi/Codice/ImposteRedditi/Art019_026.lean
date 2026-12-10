import LeanLeggi.Codice.ImposteRedditi.Art011_018
import LeanLeggi.Codice.ImposteRedditi.Art01_10
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 19–26
Tassazione separata; non residenti.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteA
set_option linter.constructorNameAsVariable false
open LeanLeggi.Codice

/-! ## Art. 19 — Tassazione separata -/

/-- The letters of art. 19 c. 1. -/
inductive Separato
  | a | b | c | d | e | f | g | h | i | l | m | n | o | p | q
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 19 1 a
TFR (art. 2120 c.c.) and equivalent indemnities measured on the length of
employment (incl. art. 52 c. 1 a), e), i) relationships, and art. 2122 c.c.),
other lump sums on termination (notice pay, capitalised pensions,
non-compete, sums from court orders or settlements «al netto delle spese
legali»). Returns the amount separately taxed. -/
def importoLetteraA (lordo speseLegali : Euro) (daProvvedimentoOTransazione : Bool) : Euro :=
  if daProvvedimentoOTransazione then max 0 (lordo - speseLegali) else lordo

/-- @fonte tu_imposte_redditi 19 1 b
Arrears of employment income for earlier years, due to laws, collective
agreements, judgments, administrative acts or other causes «non dipendenti
dalla volonta' delle parti» (art. 52 c. 1 and 51 c. 2 included). -/
def arretratoSeparato (riferibileAnniPrecedenti causaNonVolontaria : Bool) : Bool :=
  riferibileAnniPrecedenti && causaNonVolontaria

/-- @fonte tu_imposte_redditi 19 1 c
Termination indemnities of co.co.co. (art. 52 c. 1 d)) if the right results
from a deed of certain date before the relationship began; in any case sums
from court orders or settlements on termination, net of legal costs. -/
def indennitaCococoSeparata (attoDataCertaAnteriore daProvvedimentoOTransazione : Bool) : Bool :=
  attoDataCertaAnteriore || daProvvedimentoOTransazione

/-- @fonte tu_imposte_redditi 19 1 d
Unemployment indemnity of art. 2 c. 1 L. 92/2012 and wage integration of
art. 1-bis D.L. 357/1994 «corrisposti anticipatamente». -/
def indennitaAnticipataSeparata (corrispostaAnticipatamente : Bool) : Bool := corrispostaAnticipatamente

/-- @fonte tu_imposte_redditi 19 1 e
Agency termination indemnities of natural persons and partnerships. -/
def indennitaAgenziaSeparata (t : TipoSoggetto) : Bool :=
  t == .personaFisica || t == .societaSemplice || t == .snc || t == .sas

/-- @fonte tu_imposte_redditi 19 1 f
Indemnities on ceasing to be a notary. -/
def indennitaNotaioSeparata (cessazioneFunzioniNotarili : Bool) : Bool := cessazioneFunzioniNotarili

/-- @fonte tu_imposte_redditi 19 1 g
End-of-career indemnities of employed athletes (art. 26 c. 4 D.Lgs.
36/2021), if not already under a). -/
def indennitaSportiviSeparata (art26c4 giaLetteraA : Bool) : Bool := art26c4 && !giaLetteraA

/-- @fonte tu_imposte_redditi 19 1 h
Gains (goodwill included) on selling a business held more than 5 years, and
income from liquidating a business carried on more than 5 years. -/
def plusvalenzaAziendaSeparata (anniPossesso : Nat) : Bool := anniPossesso > 5

/-- @fonte tu_imposte_redditi 19 1 i
Gains of art. 76 c. 1 b) from selling building land. -/
def plusvalenzaTerrenoEdificabileSeparata (lettera76b edificabile : Bool) : Bool := lettera76b && edificabile

/-- @fonte tu_imposte_redditi 19 1 l
Consideration for selling the clientele or intangibles, if received (even
in instalments) in the same period. -/
def cessioneClientelaSeparata (stessoPeriodo : Bool) : Bool := stessoPeriodo

/-- @fonte tu_imposte_redditi 19 1 m
Indemnity for loss of goodwill to the tenant of non-residential urban
property, and pharmacy goodwill indemnities to the previous holder. -/
def indennitaAvviamentoSeparata (locazioneNonAbitativaCessata farmacia : Bool) : Bool :=
  locazioneNonAbitativaCessata || farmacia

/-- @fonte tu_imposte_redditi 19 1 n
Damages (also insurance) for the loss of income of several years. -/
def risarcimentoPluriennaleSeparato (anniRedditoPerso : Nat) : Bool := anniRedditoPerso > 1

/-- @fonte tu_imposte_redditi 19 1 o
Income in sums or goods given to partners of art. 5 companies on withdrawal,
exclusion, capital reduction, death, or imputed on liquidation, if more
than 5 years passed from incorporation to the event. -/
def redditoSocioSeparato (anniDallaCostituzione : Nat) : Bool := anniDallaCostituzione > 5

/-- @fonte tu_imposte_redditi 19 1 p
Income at maturity of contracts and securities of art. 46 c. 1 a), b), g),
h), not subject to final withholding or substitute tax, lasting more than 5
years. -/
def redditoTitoliSeparato (soggettoRitenutaOSostitutiva : Bool) (anniDurata : Nat) : Bool :=
  !soggettoRitenutaOSostitutiva && anniDurata > 5

/-- @fonte tu_imposte_redditi 19 1 q
Refunds of taxes or of charges deducted, or for which a detrazione was had,
in earlier periods, except the refunded medical expenses of art. 14 c. 1 d)
(«quinto e sesto periodo»: see report, the refund rules are its 12th and
13th periods). -/
def rimborsoSeparato (dedottoODetrattoPrima speseSanitarieArt14d : Bool) : Bool :=
  dedottoODetrattoPrima && !speseSanitarieArt14d

/-- @fonte tu_imposte_redditi 19 2
Letters h)–p) are not separately taxed for snc and sas; for natural persons
in business they are, only if requested in the return of the period of
attribution. -/
def separataPerImpresa (l : Separato) (t : TipoSoggetto) (inImpresa richiesta : Bool) : Bool :=
  if l ∈ [.h, .i, .l, .m, .n, .o, .p] then
    if t == .snc || t == .sas then false
    else if inImpresa then richiesta else true
  else true

/-- @fonte tu_imposte_redditi 19 3
For e)–g) and for h)–q) not earned in business, the taxpayer may opt out in
the return; for a)–d) the offices apply ordinary taxation in the year of
receipt if more favourable. Returns the tax applied. -/
def impostaScelta (l : Separato) (inImpresa opzioneOrdinaria : Bool) (impostaSeparata impostaOrdinaria : Euro) : Euro :=
  if l ∈ [.a, .b, .c, .d] then min impostaSeparata impostaOrdinaria
  else if l ∈ [.e, .f, .g] || (l ∈ [.h, .i, .l, .m, .n, .o, .p, .q] && !inImpresa) then
    (if opzioneOrdinaria then impostaOrdinaria else impostaSeparata)
  else impostaSeparata

/-- @fonte tu_imposte_redditi 19 4
The part of a) and c) termination indemnities (in cash and in kind) above
1,000,000 euro in total is not separately taxed under art. 21 and joins the
reddito complessivo. «Le disposizioni del presente comma si applicano in
ogni caso a tutti i compensi e indennita' a qualsiasi titolo erogati agli
amministratori delle societa' di capitali»: for directors the same 1,000,000
threshold is computed on all their compensation and indemnities (the rule
widens the scope, it does not remove the threshold). Only for rights
arisen from 1 Jan 2011. `importo` is the a)/c) indemnities, or for a
director all compensation and indemnities. Returns (separate, ordinary). -/
def ripartizioneMilione (importo : Euro) (letteraAoC amministratoreSocietaCapitali dirittoDal2011 : Bool) : Euro × Euro :=
  if !dirittoDal2011 || !(letteraAoC || amministratoreSocietaCapitali) then (importo, 0)
  else (min importo 100000000, max 0 (importo - 100000000))

/-! ## Art. 20 — Redditi di capitale di fonte estera -/

/-- @fonte tu_imposte_redditi 20 1
Foreign capital income which in Italy would bear final withholding or the
substitute tax of art. 63 c. 2 TU versamenti is subject to a substitute tax
at the same rate; the taxpayer may opt out and get the foreign tax credit,
except for the profit distributions of art. 55 c. 6 TU versamenti.
Returns the substitute tax, or `none` if ordinary taxation applies. -/
def sostitutivaEstera (reddito : Euro) (aliquotaRitenuta : Int) (opzioneOrdinaria utiliArt55c6 : Bool) : Option Euro :=
  if opzioneOrdinaria && !utiliArt55c6 then none else some (pct reddito aliquotaRitenuta 100)

/-- @fonte tu_imposte_redditi 20 2
Interest on bonds of art. 31 DPR 601/1973 (and equivalent) issued abroad
from 10 September 1992 is deemed paid by non-residents. -/
def corrispostoDaNonResidente (titoloArt31DPR601 emessoAllEstero : Bool) (dataEmissione : Nat) : Bool :=
  titoloArt31DPR601 && emessoAllEstero && dataEmissione ≥ 19920910

/-! ## Art. 21 — Indennità di fine rapporto -/

/-- @fonte tu_imposte_redditi 21 1
First period: TFR income = amount less revaluations already taxed by
substitute tax. -/
def redditoTFR (ammontare rivalutazioniTassate : Euro) : Euro := ammontare - rivalutazioniTassate

/-- @fonte tu_imposte_redditi 21 1
Second period: the rate is the average rate (art. 11 brackets of the year
the right accrued, `scaglioni`) on (amount + sums sent to pension funds −
taxed revaluations) / years of service × 12. `mesi` = years and fractions
in months. -/
def aliquotaTFR (scaglioni : Euro → Euro) (ammontare sommeFondi rivalutazioni : Euro) (mesi : Int) : Int :=
  if mesi ≤ 0 then 0 else
  let rif := (ammontare + sommeFondi - rivalutazioni) * 12 * 12 / mesi
  if rif ≤ 0 then 0 else rapporto4 (scaglioni rif) rif

def impostaTFR (reddito : Euro) (aliquota4 : Int) : Euro := applica4 reddito aliquota4

/-- @fonte tu_imposte_redditi 21 2
The average rate of the five years before uses only years with taxable
income; if none, the first-bracket rate of art. 11 (23%). Input: (tax, taxable
income) per year. Rate in 1/10,000. -/
def aliquotaMediaQuinquennio (anni : List (Euro × Euro)) : Int :=
  let utili := anni.filter (fun p => p.2 > 0)
  if utili.isEmpty then 2300
  else rapporto4 (somma (utili.map Prod.fst)) (somma (utili.map Prod.snd))

/-- @fonte tu_imposte_redditi 21 1
Third period: the offices re-assess the tax at the five-year average rate,
charging or refunding the difference (positive = to pay). -/
def riliquidazioneTFR (reddito impostaApplicata : Euro) (anni : List (Euro × Euro)) : Euro :=
  applica4 reddito (aliquotaMediaQuinquennio anni) - impostaApplicata

/-- @fonte tu_imposte_redditi 21 3
Fixed-term contracts lasting at most two years: the tax is reduced by 61.97
euro per year (monthly for shorter periods), proportionally for part time. -/
def riduzioneTempoDeterminato (imposta : Euro) (mesiDurata : Int) (oreRidotte : Option Quota) : Euro :=
  if mesiDurata > 24 then imposta else
  let rid := 6197 * mesiDurata / 12
  let rid' := match oreRidotte with | some q => applicaQuota rid q | none => rid
  max 0 (imposta - rid')

/-- @fonte tu_imposte_redditi 21 4
Other a) indemnities and sums: taxable on their total less compulsory
contributions, at the c. 1 rate; if paid definitively for a reason not
connected to the termination, on the net amount at a rate set with the c. 1
criteria. -/
def impostaAltreIndennita (ammontare contributi : Euro) (aliquota4 : Int) : Euro :=
  applica4 (ammontare - contributi) aliquota4

/-- @fonte tu_imposte_redditi 21 5
Equivalent indemnities: net amount (after deducting the share equal to the
employee/total contribution ratio, if employees contributed) less 309.87
euro per year of service (monthly for fractions; proportional for part
time; conventional seniority excluded). Rate: as in c. 1 on (net + pension
fund sums) / years × 12. -/
def nettoEquipollente (lordo : Euro) (aliquotaContributoLavoratore aliquotaContributoTotale : Int) : Euro :=
  if aliquotaContributoTotale = 0 then lordo
  else lordo - lordo * aliquotaContributoLavoratore / aliquotaContributoTotale

def imponibileEquipollente (netto : Euro) (mesiServizio : Int) (oreRidotte : Option Quota) : Euro :=
  let rid := 30987 * mesiServizio / 12
  let rid' := match oreRidotte with | some q => applicaQuota rid q | none => rid
  max 0 (netto - rid')

/-- @fonte tu_imposte_redditi 21 6
For work before L. 297/1982, the TFR exceeding one month of annual pay per
year of service is ignored in fixing the rate. -/
def tfrPerAliquota (tfr eccedenzaAnte1982 : Euro) : Euro := tfr - max 0 eccedenzaAnte1982

/-- @fonte tu_imposte_redditi 21 7
Advances and payments on account: the rate of cc. 1, 4, 5 on the accrued
amount plus all advances paid, net of taxed revaluations, subject to
adjustment; sums sent to pension funds are not advances. -/
def baseAliquotaAnticipazione (accantonato anticipazioni rivalutazioni : Euro) : Euro :=
  accantonato + anticipazioni - rivalutazioni

/-- @fonte tu_imposte_redditi 21 8
For TFR rights arising from 1 April 2008 the levy is reduced within a 180
million euro yearly budget, by criteria set by ministerial decree;
withholding before the decree is on account; c. 11 still applies.
@parziale the reduction criteria are in the decree: taken as input -/
def prelievoRidotto (imposta riduzioneDM : Euro) (dirittoDal1Aprile2008 : Bool) : Euro :=
  if dirittoDal1Aprile2008 then max 0 (imposta - riduzioneDM) else imposta

/-- @fonte tu_imposte_redditi 21 9
Under art. 2122 c.c. and art. 7 c. 3 the tax is owed by those entitled in
proportion to what each receives; in the second case the share of
succession tax proportional to the credit is deducted from the taxable
amount. -/
def quotaImpostaAvente (impostaTotale percepito totale : Euro) : Euro :=
  if totale = 0 then 0 else impostaTotale * percepito / totale

def imponibileErede (imponibile quotaSuccessione : Euro) : Euro := imponibile - quotaSuccessione

/-! @nonnormativo tu_imposte_redditi 21 10 ministerial decrees on exchange of information between payers -/

/-- @fonte tu_imposte_redditi 21 11
The brackets in force at 31 December 2006 apply if more favourable. The
2006 brackets are an input (`scaglioni2006`). -/
def impostaPiuFavorevole (reddito : Euro) (aliquotaAttuale aliquota2006 : Int) : Euro :=
  min (applica4 reddito aliquotaAttuale) (applica4 reddito aliquota2006)

/-- @fonte tu_imposte_redditi 21 12
Rate on end-of-service indemnities (c. 5) cut by a) 1.5 points after 12
months from termination, b) 3 after 24, c) 4.5 after 36, d) 6 after 48,
e) 7.5 after 60 or more; for terminations before 1 Jan 2019 counted from
that date. Points in 1/10,000. -/
def riduzionePunti (mesiDaCessione : Nat) : Int :=
  if mesiDaCessione ≥ 60 then 750 else if mesiDaCessione ≥ 48 then 600
  else if mesiDaCessione ≥ 36 then 450 else if mesiDaCessione ≥ 24 then 300
  else if mesiDaCessione ≥ 12 then 150 else 0

/-- @fonte tu_imposte_redditi 21 13
The c. 12 cut does not apply «sull'imponibile … di importo superiore a euro
50.000»: read as applying only to the first 50,000 euro. -/
def impostaFineServizio (imponibile : Euro) (aliquota4 : Int) (mesiDaCessione : Nat) : Euro :=
  let rid := riduzionePunti mesiDaCessione
  applica4 (min imponibile 5000000) (max 0 (aliquota4 - rid))
    + applica4 (max 0 (imponibile - 5000000)) aliquota4

/-! ## Art. 22 — Soci delle società personali -/

/-- @fonte tu_imposte_redditi 22 1
For art. 19 c. 1 o) income of partners or heirs, art. 49 c. 7 applies (the
part exceeding the price paid for the cancelled shares), whether or not
separately taxed. -/
def redditoPartecipazioneSocio (ricevuto costoQuote : Euro) : Euro := max 0 (ricevuto - costoQuote)

/-! ## Art. 23 — Altri redditi tassati separatamente -/

/-- @fonte tu_imposte_redditi 23 3
If one of the two years had no taxable income, the rate «corrispondente alla
meta' del reddito complessivo netto dell'altro anno»; if neither, 23%. -/
def aliquotaBiennio (anno1 anno2 : Euro) : Int :=
  if anno1 ≤ 0 && anno2 ≤ 0 then 2300
  else if anno1 ≤ 0 then aliquotaMedia4 (anno2 / 2)
  else if anno2 ≤ 0 then aliquotaMedia4 (anno1 / 2)
  else aliquotaMedia4 ((anno1 + anno2) / 2)

/-- @fonte tu_imposte_redditi 23 1
Rate «corrispondente alla meta' del reddito complessivo netto del
contribuente nel biennio anteriore» to the year the right arose (for b), d),
q) the year of receipt; for h) and liquidation under o) the year of sale or
start of liquidation); for q) refunds of detrazioni, at most 27%. -/
def impostaSeparata (ammontare : Euro) (anno1 anno2 : Euro) (rimborsoDetrazione : Bool) : Euro :=
  let a := aliquotaBiennio anno1 anno2
  applica4 ammontare (if rimborsoDetrazione then min a 2700 else a)

/-- @fonte tu_imposte_redditi 23 2
Art. 7 c. 3 (heirs and legatees): each pays on the amount received less the
share of succession tax, at the rate of half of his own reddito complessivo
netto in the two years before the succession opened. -/
def impostaErede (percepito quotaSuccessione anno1 anno2 : Euro) : Euro :=
  applica4 (percepito - quotaSuccessione) (aliquotaBiennio anno1 anno2)

/-- @fonte tu_imposte_redditi 23 4
For arrears (art. 19 c. 1 b)) the tax is reduced by the art. 12 and 13 c. 1
detrazioni not used in each year concerned; the recipient declares to the
payer those used. -/
def impostaArretrati (imposta : Euro) (detrazioniNonFruitePerAnno : List Euro) : Euro :=
  max 0 (imposta - somma detrazioniNonFruitePerAnno)

/-- @fonte tu_imposte_redditi 23 5
For art. 19 c. 1 c), e), f), g) the tax applies also to advances, subject to
adjustment. -/
def tassaAnticipazioni (l : Separato) : Bool := l ∈ [.c, .e, .f, .g]

/-! ## Art. 24 — Scomputo degli acconti -/

/-- @fonte tu_imposte_redditi 24 1
From the tax are deducted in order a) foreign tax credits (art. 185), b)
payments on account, c) withholdings on account. Returns the balance. -/
def saldoImposta (imposta creditiEsteri acconti ritenute : Euro) : Euro :=
  imposta - creditiEsteri - acconti - ritenute

/-- Year to which a withholding is credited (c. 1 second and third periods). -/
inductive MomentoRitenuta
  /-- in the following year, before the return -/
  | annoSuccessivoAnteDichiarazione
  /-- after the return -/
  | postDichiarazione
  | nelPeriodo

/-- @fonte tu_imposte_redditi 24 1
Withholdings made in the following year before the return may be credited
to the year of the income or to the year made; after the return, to the
year made. Returns the admissible years. Partnerships' withholdings pass to
partners in the art. 5 proportion (`applicaQuota`). -/
def anniScomputo (annoCompetenza annoOperata : Anno) : MomentoRitenuta → List Anno
  | .annoSuccessivoAnteDichiarazione => [annoCompetenza, annoOperata]
  | .postDichiarazione => [annoOperata]
  | .nelPeriodo => [annoCompetenza]

/-- @fonte tu_imposte_redditi 24 2
Excess of credits, payments and withholdings over the net tax: carried
forward or refunded at the taxpayer's choice; for separately taxed income
(artt. 21, 23) refunded. Returns (carried forward, refunded). -/
def eccedenzaVersamenti (crediti nettaImposta : Euro) (separata : Bool) (s : SceltaEccedenza) : Euro × Euro :=
  let e := max 0 (crediti - nettaImposta)
  if separata then (0, e) else match s with
    | .riporto => (e, 0)
    | .rimborso => (0, e)

/-! ## Art. 25 — Applicazione dell'imposta ai non residenti -/

/-- Kinds of income, for the territoriality rules of art. 25. -/
inductive RedditoNR
  | fondiario
  /-- capital income; `pagatoreItaliano` = paid by the State, a resident or
  an Italian permanent establishment; `depositiConti` = bank/postal deposits
  and accounts -/
  | capitale (pagatoreItaliano depositiConti : Bool)
  /-- employment (incl. art. 52 c. 1 a), b)) -/
  | lavoroDipendente (prestatoInItalia : Bool)
  | lavoroAutonomo (esercitatoInItalia : Bool)
  | impresa (stabileOrganizzazioneInItalia : Bool)
  /-- redditi diversi from activities or assets in Italy -/
  | diversi (attivitaOBeniInItalia : Bool)
  /-- gains on shares; `residente` = Italian-resident company -/
  | plusvalenzaPartecipazione (residente : Bool) (lettera : Lettera76)
      (negoziataMercatoRegolamentato : Bool)
  /-- gains of art. 76 c. 1 f) on listed securities/certificates or on
  foreign currency from deposits -/
  | plusvalenzaTitoliF (negoziatiOValuteDaDepositi : Bool)
  /-- art. 76 c. 1 g), h) income from contracts on regulated markets -/
  | redditoGH (mercatoRegolamentato : Bool)
  /-- art. 5, 124, 125 income imputed to non-resident partners -/
  | imputatoSocio
  deriving Repr

/-- @fonte tu_imposte_redditi 25 1
Income deemed produced in Italy, letters a)–g), with the exclusions of f)
1)–3) (non-qualified listed shareholdings; listed securities and foreign
currency from deposits; contracts on regulated markets). -/
def prodottoInItalia : RedditoNR → Bool
  | .fondiario => true
  | .capitale pag dep => pag && !dep
  | .lavoroDipendente p => p
  | .lavoroAutonomo e => e
  | .impresa so => so
  | .diversi x => x
  | .plusvalenzaPartecipazione res l neg => res && !(l = .e && neg)
  | .plusvalenzaTitoliF esclusa => !esclusa
  | .redditoGH mr => !mr
  | .imputatoSocio => true

/-- @fonte tu_imposte_redditi 25 2
Gains on shares of non-resident companies whose value, at any time in the
365 days before the sale, derives for more than half from real estate in
Italy are produced in Italy, unless the shares are listed. -/
def plusvalenzaImmobiliareItalia (quotaValoreImmobiliItaliaMax : Quota) (negoziata : Bool) : Bool :=
  !negoziata && 2 * quotaValoreImmobiliItaliaMax.1 > quotaValoreImmobiliItaliaMax.2

/-- Payments for art. 25 c. 3. -/
inductive CorrispostoDaItalia
  /-- a) pensions and art. 19 c. 1 a), c), e), f), g) indemnities -/
  | pensioniIndennita
  /-- b) art. 52 c. 1 c), d), g), l), m), n), o) income -/
  | assimilato (l : Lettera52)
  /-- c) royalties for intellectual works, patents, trademarks, know-how -/
  | royalties
  /-- d) fees of foreign firms for artistic or professional services in Italy -/
  | prestazioniArtisticheProfessionali (effettuateInItalia : Bool)

/-- @fonte tu_imposte_redditi 25 3
Whatever c. 1 c)–f) say, these are produced in Italy when paid by the
State, a resident or an Italian permanent establishment. -/
def prodottoInItaliaSePagatoreItaliano (pagatoreItaliano : Bool) : CorrispostoDaItalia → Bool
  | .pensioniIndennita | .royalties => pagatoreItaliano
  | .assimilato l => pagatoreItaliano && l ∈ [.c, .d, .g, .l, .m, .n, .o]
  | .prestazioniArtisticheProfessionali e => pagatoreItaliano && e

/-! ## Art. 26 — Imposta dovuta dai non residenti -/

/-- @fonte tu_imposte_redditi 26 1
Non-residents are taxed on the reddito complessivo and on separately taxed
income under the previous articles, save cc. 2 and 3: the reddito
complessivo is formed only by income produced in Italy (art. 3 c. 1, art.
25); charges then follow c. 2. Input: (amount, produced in Italy). -/
def complessivoNonResidente (redditi : List (Euro × Bool)) : Euro :=
  somma ((redditi.filter (·.2)).map (·.1))

/-- @fonte tu_imposte_redditi 26 2
Only the charges of art. 10 c. 1 a), m), n), o), p) are deductible. -/
def onereDeducibileNR (o : Onere) : Bool :=
  o ∈ [.a_oneriImmobili, .m_ong, .n_indennitaAvviamento, .o_istitutoClero, .p_confessioni]

/-- @fonte tu_imposte_redditi 26 3
Detrazioni allowed: art. 13, art. 14 c. 1 a), b), q), r), s), t), art. 17;
no family detrazioni. -/
inductive DetrazioneNR | art12 | art13 | art14 (l : Lettera14) | art15 | art16 | art17 | art18

def detrazioneAmmessaNR : DetrazioneNR → Bool
  | .art13 | .art17 => true
  | .art14 l => l ∈ [.a, .b, .q, .r, .s, .t]
  | _ => false

/-- @fonte tu_imposte_redditi 26 4
Residents of states with adequate exchange of information are taxed under
artt. 1–25 (as residents) if at least 75% of their total income is produced
in Italy and they enjoy no similar relief at home (implementing rules by
non-regulatory ministerial decree). -/
def nonResidenteSchumacker (scambioInformazioni : Bool) (redditoItalia redditoTotale : Euro)
    (agevolazioniAnalogheEstero : Bool) : Bool :=
  scambioInformazioni && 100 * redditoItalia ≥ 75 * redditoTotale && !agevolazioniAnalogheEstero

end LeanLeggi.Codice.ImposteRedditi.ParteA
