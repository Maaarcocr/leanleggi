import LeanLeggi.Codice.ImposteRedditi.VocabolarioC
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 256–268

GEIE, supplementary pension funds and PEPP, cooperative reserves, revaluation
of shares, mutual funds, refunds to members and members' loans.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteC
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.VocC

/-! ## Art. 256 — GEIE -/
namespace A256

/-- @fonte tu_imposte_redditi 256 1
«Il GEIE non e' soggetto all'imposta sul reddito delle persone fisiche e
all'imposta sul reddito delle societa'.» -/
def soggettoIrpefOIres : Bool := false

/-- @fonte tu_imposte_redditi 256 2
A resident GEIE, or a non-resident one with an Italian PE, files the return
for the IRPEF and IRES due by its members (TU adempimenti artt. 52-57, 61) and
keeps the books (artt. 19-29). -/
def obbligoDichiarazioneEScritture (residente conSOInItalia : Bool) : Bool := residente || conSOInItalia

/-- @fonte tu_imposte_redditi 256 3
The GEIE must also withhold (TU versamenti part I title II chapter II, as far
as compatible) and file the withholding agent's return (art. 4 DPR 322/1998). -/
def sostitutoImposta (obbligatoDichiarazione : Bool) : Bool := obbligatoDichiarazione

/-- @fonte tu_imposte_redditi 256 4
Income and losses are imputed to each member regardless of receipt, «nella
proporzione prevista nel rispettivo contratto di gruppo o, in mancanza, in
parti uguali»; amounts imputed to non-resident members count as produced in
Italy. -/
def quotaMembro (reddito : Euro) (membri : Nat) (quotaContratto : Option Frazione) : Euro :=
  match quotaContratto with
  | some q => quota reddito q
  | none => quota reddito (1, membri)

def prodottoInItalia (membroNonResidente : Bool) : Bool := membroNonResidente

theorem tre_membri : quotaMembro 900 3 none = 300 := by decide

/-- @fonte tu_imposte_redditi 256 5
Withholdings suffered by the GEIE are always on account and are credited
against each member's tax (in proportion to its share). -/
def ritenutaScomputabile (ritenute : Euro) (q : Frazione) : Euro := quota ritenute q

/-- @fonte tu_imposte_redditi 256 6
A resident's share of a non-resident GEIE's income or loss enters total
income; art. 185 (foreign tax credit) applies. -/
def concorre (quotaGEIEEstero : Euro) : Euro := quotaGEIEEstero

end A256

/-! ## Art. 257 — Fondi pensione -/
namespace A257

/-- @fonte tu_imposte_redditi 257 1
Pension funds bear a 20 % substitute tax on the net result accrued each
period. -/
def imposta (risultatoNetto : Euro) : Euro := pct (max 0 risultatoNetto) 20 100

/-- Data for the net result of a defined-contribution fund (c. 2). -/
structure Patrimonio where
  /-- at year end (or at closure), gross of the substitute tax -/
  fine : Euro
  /-- at year start (or at start-up) -/
  inizio : Euro
  /-- redemptions, benefits paid, transfers out -/
  erogazioni : Euro
  /-- contributions, transfers in -/
  contributi : Euro
  /-- income subject to withholding, exempt or not taxable -/
  redditiEsclusi : Euro

/-- @fonte tu_imposte_redditi 257 2
Result = end net assets (gross of the tax) + payments out − contributions and
transfers in − income already withheld or exempt − start net assets; negative
results carry forward without limit or may be used by other lines from the
same period; on wind-up with a negative result, transferees get a
certificate allowing them to use it and a credit equal to 11 % of it. -/
def risultato (p : Patrimonio) : Euro :=
  p.fine + p.erogazioni - p.contributi - p.redditiEsclusi - p.inizio

def imponibileConRiporto (risultatoPeriodo perditePregresse : Euro) : Euro × Euro :=
  let usate := min perditePregresse (max 0 risultatoPeriodo)
  (risultatoPeriodo - usate, perditePregresse - usate + max 0 (-risultatoPeriodo))

def creditoScioglimento (risultatoNegativo : Euro) : Euro := pct risultatoNegativo 11 100

/-- @fonte tu_imposte_redditi 257 3
Withholdings on capital income of c. 2 funds are final; withholdings of art.
48 c. 2 (bank interest), 48 c. 4, 58 and 59 cc. 1, 2, 8 TU versamenti are not
applied. -/
def ritenutaApplicata (articolo comma : Nat) : Bool :=
  !((articolo = 48 && (comma = 2 || comma = 4)) || articolo = 58 ||
    (articolo = 59 && (comma = 1 || comma = 2 || comma = 8)))

/-- @fonte tu_imposte_redditi 257 4
Capital income outside the result and not already withheld or taxed bears a
substitute tax at the rate of that withholding or substitute tax. -/
def impostaRedditiFuoriRisultato (reddito : Euro) (aliquotaRitenuta : Frazione) : Euro :=
  quota reddito aliquotaRitenuta

/-- @fonte tu_imposte_redditi 257 5
Defined-benefit funds, individual insurance plans (art. 13 c. 1 b) D.Lgs.
252/2005) and insured pre-existing funds: result = present value of the
annuity at year end (or at access), less contributions of the year, minus the
present value at year start; negatives carry forward in full. -/
def risultatoAssicurativo (valoreAttualeFine contributiAnno valoreAttualeInizio : Euro) : Euro :=
  valoreAttualeFine - contributiAnno - valoreAttualeInizio

/-- @fonte tu_imposte_redditi 257 6
Funds with assets directly in property at 28 April 1993 pay 0.50 % on the
property assets (annual average of TUF valuations), raised to 1.50 % for
properties let at free rents (L. 431/1998). Rates in hundredths of a
percent. -/
def impostaImmobili (patrimonioImmobiliMedio patrimonioCanoneLibero : Euro) : Euro :=
  pct (patrimonioImmobiliMedio - patrimonioCanoneLibero) 50 10000 + pct patrimonioCanoneLibero 150 10000

/-- @fonte tu_imposte_redditi 257 7
Pre-existing pay-as-you-go defined-benefit plans on individual accounts pay
20 % on the difference, at access to the benefit, between the annuity's
present value and contributions. -/
def impostaRipartizione (valoreAttualeRendita contributi : Euro) : Euro :=
  pct (max 0 (valoreAttualeRendita - contributi)) 20 100

/-- @fonte tu_imposte_redditi 257 8
The taxes of cc. 1, 4, 6, 7 are paid by the funds, sponsors of open funds,
insurers or the companies holding the fund «entro il 16 febbraio di ciascun
anno». (month, day) -/
def termine : Nat × Nat := (2, 16)

/-- Who files the return of c. 9. -/
inductive Dichiarante | fondo | societaOEnte | istitutoreFondoAperto | impresaAssicurazione
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 257 9
The return is filed by the fund with the ordinary income-tax return terms;
by the company or entity, with its own return, for funds within its assets;
by the sponsor for open funds and by the insurer for individual plans. -/
inductive TipoFondo | autonomo | interno | aperto | pipAssicurativo
def dichiarante : TipoFondo → Dichiarante
  | .autonomo => .fondo
  | .interno => .societaOEnte
  | .aperto => .istitutoreFondoAperto
  | .pipAssicurativo => .impresaAssicurazione

/-- @fonte tu_imposte_redditi 257 10
Income under art. 3 c. 2 a), b) DL 66/2014 (government bonds etc.) enters
the base in the ratio between its own rate and the c. 1 rate (e.g. 12.5/20). -/
def quotaImponibile (reddito : Euro) (aliquotaPropriaMillesimi : Int) : Euro :=
  reddito * aliquotaPropriaMillesimi / 200

theorem titoli_stato : quotaImponibile 1000 125 = 625 := by decide

end A257

/-! ## Art. 258 — Prestazioni -/
namespace A258

/-- The rate «15 per cento ridotta di una quota pari a 0,30 punti percentuali
per ogni anno eccedente il quindicesimo … con un limite massimo di riduzione
di 6 punti», in hundredths of a percent; pre-2007 years count up to fifteen. -/
def aliquota15 (anniPartecipazione : Nat) : Nat :=
  1500 - min 600 (30 * (anniPartecipazione - 15))

def anniComputabili (anniAnte2007 anniDal2007 : Nat) : Nat := min anniAnte2007 15 + anniDal2007

/-- @fonte tu_imposte_redditi 258 1
The taxable part of RITA (art. 11 c. 4 D.Lgs. 252/2005) bears a final
withholding at 15 % less 0.30 points per year beyond the fifteenth (max 6
points), pre-2007 years counting at most fifteen; the recipient may opt for
ordinary taxation in the return. -/
def ritenutaRITA (opzioneOrdinaria : Bool) (anniAnte2007 anniDal2007 : Nat) (imponibile : Euro) : Option Euro :=
  if opzioneOrdinaria then none
  else some (pct imponibile (aliquota15 (anniComputabili anniAnte2007 anniDal2007)) 10000)

theorem trentacinque_anni : aliquota15 35 = 900 := by decide
theorem venti_anni : aliquota15 20 = 1350 := by decide

/-- @fonte tu_imposte_redditi 258 2
RITA amounts are imputed first to amounts accrued to 31 Dec 2000, then to
2001-2006, then from 2007. Returns the split (≤2000, 2001-2006, ≥2007). -/
def imputazioneRITA (erogato m2000 m2006 : Euro) : Euro × Euro × Euro :=
  let a := min erogato m2000
  let b := min (erogato - a) m2006
  (a, b, erogato - a - b)

/-- @fonte tu_imposte_redditi 258 3
Cc. 1-2 and art. 11 cc. 4, 4-bis D.Lgs. 252/2005 also apply to public
employees in their funds. -/
def ambitoDipendentiPubblici (dipendentePubblicoInFondoDedicato : Bool) : Bool := dipendentePubblicoInFondoDedicato

/-- Form of the benefit. -/
inductive Forma | capitale | renditaVitalizia
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 258 4
Benefits are taxable net of income already taxed (and, for annuities, of
art. 46 c. 1 n) yields); final withholding at the 15 %-0.30 rate, applied by
the fund for lump sums and by the payer for annuities, the fund passing the
needed data. -/
def imponibile (f : Forma) (lordo giaTassato rendimentiArt46n : Euro) : Euro :=
  match f with
  | .capitale => lordo - giaTassato
  | .renditaVitalizia => lordo - giaTassato - rendimentiArt46n

def ritenuta (anni : Nat) (base : Euro) : Euro := pct base (aliquota15 anni) 10000

def applicante : Forma → Applicante
  | .capitale => .intermediario
  | .renditaVitalizia => .sostitutoImposta

/-- @fonte tu_imposte_redditi 258 5
Fixed-term annuities and drawdowns (art. 11 c. 3-bis) and those of c.
3-quinquies second period are taxed as lump sums under c. 4, including who
withholds. -/
def formaFiscale (renditaDurataDefinitaOPrelievi : Bool) (f : Forma) : Forma :=
  if renditaDurataDefinitaOPrelievi then .capitale else f

/-- @fonte tu_imposte_redditi 258 6
Fractioned benefits (art. 11 c. 3-bis) are taxable net of already-taxed
income at 20 % less 0.25 points per year beyond the fifteenth (max 5),
withheld by the fund. Hundredths of a percent. -/
def aliquota20 (anni : Nat) : Nat := 2000 - min 500 (25 * (anni - 15))

def ritenutaFrazionata (anni : Nat) (lordo giaTassato : Euro) : Euro :=
  pct (lordo - giaTassato) (aliquota20 anni) 10000

/-- Advances of c. 7. -/
inductive Anticipazione | a_speseSanitarie | b_primaCasa | c_ulterioriEsigenze
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 258 7
Advances: a) any time, up to 75 %, for serious medical needs, withholding at
the 15 %-0.30 rate; b) after eight years, up to 75 %, first home for self or
children or works on it, 23 %; c) after eight years, up to 30 %, other needs,
23 %; d) withheld by the paying fund. Returns (max share %, minimum years,
rate in hundredths of a percent). -/
def condizioni (anni : Nat) : Anticipazione → Nat × Nat × Nat
  | .a_speseSanitarie => (75, 0, aliquota15 anni)
  | .b_primaCasa => (75, 8, 2300)
  | .c_ulterioriEsigenze => (30, 8, 2300)

def ammessa (a : Anticipazione) (anniIscrizione : Nat) (posizione richiesta : Euro) : Bool :=
  let (pctMax, anniMin, _) := condizioni anniIscrizione a
  anniIscrizione ≥ anniMin && 100 * richiesta ≤ pctMax * posizione

/-- @fonte tu_imposte_redditi 258 8
Advances «non possono mai eccedere, complessivamente, il 75 per cento» of all
contributions (TFR included) plus realised gains; they may be reinstated with
contributions above 5,300 euro a year, earning a tax credit equal to the tax
paid on the advance, pro rata of the amount reinstated. -/
def entroLimiteComplessivo (anticipazioniTotali versamentiEPlusvalenze : Euro) : Bool :=
  100 * anticipazioniTotali ≤ 75 * versamentiEPlusvalenze

def creditoReintegro (contributiAnno impostaPagata anticipazione : Euro) : Euro :=
  let reintegrato := min (max 0 (contributiAnno - 530000)) anticipazione
  quota impostaPagata (reintegrato, anticipazione)

end A258

/-! ## Art. 259 — Riscatti e trasferimenti -/
namespace A259

/-- @fonte tu_imposte_redditi 259 1
Redemptions under art. 14 cc. 2, 3 D.Lgs. 252/2005 bear the 15 %-0.30 final
withholding on the art. 258 c. 4 base. -/
def ritenutaRiscattoAgevolato (anni : Nat) (base : Euro) : Euro := A258.ritenuta anni base

/-- @fonte tu_imposte_redditi 259 2
Redemptions for other causes of loss of requirements bear 23 % on the same
base. -/
def ritenutaRiscattoAltro (base : Euro) : Euro := pct base 23 100

/-- @fonte tu_imposte_redditi 259 3
Transfers of positions (art. 14 c. 6) to forms governed by D.Lgs. 252/2005,
and transfers of resources or reserves between pension forms, «sono esenti da
ogni onere fiscale». -/
def onereTrasferimento (versoFormaD252 : Bool) (imposteOrdinarie : Euro) : Euro :=
  if versoFormaD252 then 0 else imposteOrdinarie

/-- @fonte tu_imposte_redditi 259 4
From 1 Jan 2018 public employees (art. 1 c. 2 D.Lgs. 165/2001) follow D.Lgs.
252/2005 on deductions and benefit taxation; for those already enrolled at
that date, amounts accrued before keep the previous rules. -/
def regimeD252 (dipendentePubblico : Bool) (annoMaturazione : Nat) : Bool :=
  !dipendentePubblico || annoMaturazione ≥ 2018

end A259

/-! ## Art. 260 — PEPP: anticipazioni e riscatti -/
namespace A260

/-- @fonte tu_imposte_redditi 260 1
PEPP savers may take advances from the Italian sub-account: a) any time, up
to 75 %, medical needs, 15 %-0.30 per year beyond the fifteenth since
opening; b) after eight years, up to 75 %, first home, 23 %; c) after eight
years, up to 30 %, other needs, 23 %. -/
def condizioni (anniSottoconto : Nat) : A258.Anticipazione → Nat × Nat × Nat :=
  A258.condizioni anniSottoconto

/-- @fonte tu_imposte_redditi 260 2
Advances never exceed 75 % of contributions plus gains; reinstatement
contributions above 5,164.57 euro a year earn a credit for the tax paid,
pro rata. -/
def creditoReintegro (contributiAnno impostaPagata anticipazione : Euro) : Euro :=
  let reintegrato := min (max 0 (contributiAnno - 516457)) anticipazione
  quota impostaPagata (reintegrato, anticipazione)

/-- @fonte tu_imposte_redditi 260 3
The taxable part of the PEPP early annuity (art. 13 c. 4 D.Lgs. 114/2022)
bears the 15 %-0.30 withholding, unless the recipient opts for ordinary
taxation. -/
def ritenutaRenditaAnticipata (opzioneOrdinaria : Bool) (anni : Nat) (base : Euro) : Option Euro :=
  if opzioneOrdinaria then none else some (A258.ritenuta anni base)

/-- @fonte tu_imposte_redditi 260 4
Redemptions under art. 13 c. 7 a), b) and c. 8 D.Lgs. 114/2022 bear the
15 %-0.30 withholding. -/
def ritenutaRiscatto (anni : Nat) (base : Euro) : Euro := A258.ritenuta anni base

/-- @fonte tu_imposte_redditi 260 5
Art. 262 cc. 4-5 govern who applies these withholdings. -/
def chiApplica (inFormaDiRendita : Bool) : Applicante :=
  if inFormaDiRendita then .sostitutoImposta else .intermediario

end A260

/-! ## Art. 261 — PEPP: rendimenti -/
namespace A261

/-- @fonte tu_imposte_redditi 261 1
Italian PEPP sub-accounts bear the art. 257 c. 1 substitute tax on the net
result, applied by providers (art. 257 cc. 2-5 as compatible). -/
def imposta (risultato : Euro) : Euro := A257.imposta risultato

/-- @fonte tu_imposte_redditi 261 2
Paid by providers «entro il 16 febbraio di ciascun anno». -/
def termine : Nat × Nat := (2, 16)

/-- @fonte tu_imposte_redditi 261 3
Providers file the substitute-tax return with income-return terms. -/
def dichiarante : Applicante := .intermediario

/-- @fonte tu_imposte_redditi 261 4
Providers in free provision of services apply the tax directly or through a
fiscal representative (art. 33 TU versamenti), jointly liable, who files the
annual return. -/
inductive Modalita | diretta | rappresentanteFiscaleSolidale
def modalitaAmmesse : List Modalita := [.diretta, .rappresentanteFiscaleSolidale]

end A261

/-! ## Art. 262 — PEPP: prestazioni -/
namespace A262

/-- @fonte tu_imposte_redditi 262 1
PEPP benefits in lump sum or drawdown «fino a un massimo del 50 per cento del
montante finale», and annuities, bear the 15 %-0.30 withholding;
unreinstated advances are deducted from the amount payable as capital; same
regime for full capital if the annuity from 70 % of the pot is below half the
assegno sociale. -/
def capitaleAgevolato (montante anticipazioniNonReintegrate renditaDa70 assegnoSociale : Euro) : Euro :=
  if 2 * renditaDa70 < assegnoSociale then montante - anticipazioniNonReintegrate
  else max 0 (montante / 2 - anticipazioniNonReintegrate)

/-- @fonte tu_imposte_redditi 262 2
Lump sums and drawdowns above 50 % of the final pot bear 23 % «per il loro
intero ammontare». Returns the withholding on a capital payment. -/
def ritenutaCapitale (anni : Nat) (capitale montante : Euro) (eccezioneAssegnoSociale : Bool) (base : Euro) : Euro :=
  if 2 * capitale > montante && !eccezioneAssegnoSociale then pct base 23 100
  else A258.ritenuta anni base

/-- @fonte tu_imposte_redditi 262 3
Capital and drawdowns are taxable net of income already taxed; annuities
also net of art. 46 c. 1 n) yields, if determinable. -/
def imponibile (f : A258.Forma) (lordo giaTassato rendimenti : Euro) : Euro :=
  A258.imponibile f lordo giaTassato rendimenti

/-- @fonte tu_imposte_redditi 262 4
Withholdings are applied a) by the provider for capital and drawdowns;
b) by the payer for annuities. -/
def applicante : A258.Forma → Applicante
  | .capitale => .intermediario
  | .renditaVitalizia => .sostitutoImposta

/-- @fonte tu_imposte_redditi 262 5
The provider passes the data on already-taxed income to annuity payers; a
non-resident withholding agent without Italian PE withholds directly under
free provision of services or via a jointly liable fiscal representative. -/
def tramiteRappresentante (nonResidenteSenzaSO sceltaRappresentante : Bool) : Bool :=
  nonResidenteSenzaSO && sceltaRappresentante

end A262

/-! ## Art. 263 — Riserve indivisibili delle cooperative -/
namespace A263

/-- @fonte tu_imposte_redditi 263 1
Sums allocated to indivisible reserves of cooperatives and consortia «non
concorrono a formare il reddito imponibile», provided they can never be
distributed to members, during life or on dissolution (save artt. 266 c. 1,
267 c. 3, 271 cc. 1-2, 272 cc. 1-3, 274). -/
def esclusa (indistribuibileInVitaEAlloScioglimento : Bool) (accantonamento : Euro) : Euro :=
  if indistribuibileInVitaEAlloScioglimento then accantonamento else 0

/-- @fonte tu_imposte_redditi 263 2
Using the reserves to cover losses is allowed and keeps the benefits,
«sempre che non si dia luogo a distribuzione di utili ai soci cooperatori
fino a quando le riserve non siano state ricostituite». -/
def decadenza (riserveUsatePerPerdite distribuzioneUtiliPrimaDellaRicostituzione : Bool) : Bool :=
  riserveUsatePerPerdite && distribuzioneUtiliPrimaDellaRicostituzione

/-- @fonte tu_imposte_redditi 263 3
C. 1 does not apply to «la quota del 10 per cento degli utili netti annuali
destinati alla riserva minima obbligatoria»: 10 % of the profit allocated to
the compulsory minimum reserve (art. 2545-quater c.c.) stays taxable. The
argument is that allocation, not the whole net profit (with the legal 30 %
allocation this is 3 % of net profit). -/
def quotaRiservaMinimaTassata (destinatoRiservaMinima : Euro) : Euro :=
  pct (max 0 destinatoRiservaMinima) 10 100

theorem riserva_minima_30 : quotaRiservaMinimaTassata 300 = 30 := by decide

/-- @fonte tu_imposte_redditi 263 4
Income taxes on the adjustments of artt. 65 and 92 (other than those granted
by special cooperative laws) also stay out of income, only if this yields a
(higher) profit for indivisible reserves; from the period in progress at
31 Dec 1997. -/
def imposteEscluse (imposteSuVariazioni : Euro) (generaUtileARiserva : Bool) : Euro :=
  if generaUtileARiserva then imposteSuVariazioni else 0

end A263

/-! ## Art. 264 — Rivalutazione gratuita di quote e azioni -/
namespace A264

/-- @fonte tu_imposte_redditi 264 1
Cooperatives may allocate profits to a free capital increase, exceeding the
caps of art. 2525 c.c. «nei limiti delle variazioni dell'indice nazionale …
dei prezzi al consumo» for the year the profits were made. Returns the
maximum increase (ISTAT index variation in hundredths of a percent). -/
def aumentoMassimo (capitale : Euro) (variazioneISTAT : Int) : Euro := pct capitale variazioneISTAT 10000

/-- @fonte tu_imposte_redditi 264 2
The same applies to shares of financing members (soci sovventori). -/
def aumentoMassimoSovventori (capitaleSovventori : Euro) (variazioneISTAT : Int) : Euro :=
  aumentoMassimo capitaleSovventori variazioneISTAT

/-- @fonte tu_imposte_redditi 264 3
The profit share allocated to capital within c. 1 limits is not taxable; on
repayment of capital the members are taxed (art. 55 TU versamenti, artt. 70,
98) up to the amount allocated. -/
def tassatoAlRimborso (rimborso imputatoAdAumento : Euro) : Euro := min rimborso imputatoAdAumento

/-- @fonte tu_imposte_redditi 264 4
For consumer cooperatives the c. 3 exclusion applies within the de minimis
limits of reg. (UE) 2023/2831.
@parziale the de minimis ceiling is external, taken as input -/
def esclusioneConsumo (quotaUtili aiutiResidui : Euro) : Euro := min quotaUtili aiutiResidui

end A264

/-! ## Art. 265 — Fondi mutualistici -/
namespace A265

/-- @fonte tu_imposte_redditi 265 1
Payments by art. 82 c. 1 a) entities to the mutual funds of art. 11 L. 59/1992
are exempt and deductible «nel limite del 3 per cento» of the payer's base. -/
def deducibile (versamento baseImponibile : Euro) : Euro := min versamento (pct baseImponibile 3 100)

/-- @fonte tu_imposte_redditi 265 2
Cooperatives that do not comply with art. 11 L. 59/1992 «decadono dai
benefici fiscali e di altra natura». -/
def decadenza (ottemperaArt11 : Bool) : Bool := !ottemperaArt11

end A265

/-! ## Art. 266 — Ristorni ai soci -/
namespace A266

/-- @fonte tu_imposte_redditi 266 1
Cooperatives may deduct sums returned to members as a refund of part of the
price paid or a higher price for contributions (ristorni), which may also be
added to the members' shares. -/
def deducibile (ristorni : Euro) : Euro := ristorni

/-- @fonte tu_imposte_redditi 266 2
Ristorni (and L. 142/2001 art. 3 c. 2 b) sums) allocated to capital are not
income or IRAP base of members (from the period after 31 Dec 2001), but are
taxed under art. 264 c. 3 on repayment; for individual members (not
entrepreneurs of art. 74 c. 1 or qualified holders) the cooperative may,
by assembly resolution, apply a final 12.50 % withholding on allocation,
paid by the 16th of the month after the quarter of the resolution.
Rate in hundredths of a percent. -/
def ritenutaFacoltativa (deliberaAssemblea personaFisica imprenditoreOQualificato : Bool) (somme : Euro) : Option Euro :=
  if deliberaAssemblea && personaFisica && !imprenditoreOQualificato then some (pct somme 1250 10000) else none

/-- Payment deadline: month after the end of the quarter of the resolution. -/
def termineVersamento (meseDelibera : Nat) : Nat × Nat := (((meseDelibera + 2) / 3) * 3 + 1, 16)

theorem delibera_maggio : termineVersamento 5 = (7, 16) := by decide

end A266

/-! ## Art. 267 — Prestiti sociali -/
namespace A267

/-- Facts of a member loan (c. 3). Rates in hundredths of a percent. -/
structure Prestito where
  importo : Euro
  soloPerOggettoSociale : Bool
  /-- agricultural processing or production-and-labour cooperative -/
  coopAgricolaOProduzioneLavoro : Bool
  tasso : Int
  /-- maximum / minimum rate of postal savings bonds -/
  tassoMaxBFP : Int
  tassoMinBFP : Int

/-- @fonte tu_imposte_redditi 267 3 a
Loans only for the corporate purpose and, per member, not above 20,658.28
euro (41,316.55 for agricultural processing and production-and-labour
cooperatives). -/
def limiteImporto (p : Prestito) : Bool :=
  p.soloPerOggettoSociale && p.importo ≤ (if p.coopAgricolaOProduzioneLavoro then 4131655 else 2065828)

/-- @fonte tu_imposte_redditi 267 4
The maximum rate of c. 3 b) «e' aumentata di 2,5 punti». -/
def tassoMassimo (p : Prestito) : Int := p.tassoMaxBFP + 250

/-- @fonte tu_imposte_redditi 267 3 b
Interest not above the maximum postal-bond rate (as raised by c. 4). -/
def limiteTasso (p : Prestito) : Bool := p.tasso ≤ tassoMassimo p

def condizioni (p : Prestito) : Bool := limiteImporto p && limiteTasso p

/-- @fonte tu_imposte_redditi 267 1
Interest on sums paid in by individual members «alle condizioni previste dal
comma 3» is non-deductible for the part above the minimum postal-bond rate
«aumentata dello 0,90 per cento». Returns the deductible interest, or `none`
when the loan does not meet c. 3 and the rule does not apply. -/
def interessiDeducibili (p : Prestito) (interessi : Euro) : Option Euro :=
  if !condizioni p then none else
  if p.tasso = 0 then some 0 else
  some (min interessi (interessi * (p.tassoMinBFP + 90) / p.tasso))

theorem deducibili_esempio :
    interessiDeducibili ⟨1000000, true, false, 300, 400, 200⟩ 30000 = some 29000 := by decide

/-- @fonte tu_imposte_redditi 267 2
Interest paid by cooperatives that are not small or micro enterprises (rec.
2003/361/CE) to resident individual members on qualifying loans bears a final
withholding of 26 %. -/
def ritenuta (piccolaOMicro : Bool) (p : Prestito) (interessi : Euro) : Option Euro :=
  if !piccolaOMicro && condizioni p then some (pct interessi 26 100) else none

/-- @fonte tu_imposte_redditi 267 5
The c. 3 conditions also apply to farmers, family-business participants and
partners of partnerships whose partnership or family business is itself a
member of the same agricultural cooperative. -/
def estensione (imprenditoreAgricoloOFamiliareOSocio entitaSociaDellaCoop : Bool) : Bool :=
  imprenditoreAgricoloOFamiliareOSocio && entitaSociaDellaCoop

end A267

/-! ## Art. 268 — Ambito degli artt. 263 c. 3, 266 c. 2, 267 c. 2 -/
namespace A268

/-- @fonte tu_imposte_redditi 268 1
Artt. 263 c. 3, 266 c. 2, 267 c. 2 apply to cooperatives under L. 59/1992,
never to mutual-guarantee cooperatives of artt. 29-30 L. 317/1991 entered in
the art. 106 TUB list. -/
def applicabili (soggettaL59 confidiArt106 : Bool) : Bool := soggettaL59 && !confidiArt106

end A268

end LeanLeggi.Codice.ImposteRedditi.ParteC
