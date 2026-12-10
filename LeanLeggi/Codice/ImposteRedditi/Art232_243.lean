import LeanLeggi.Codice.ImposteRedditi.VocabolarioC
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 232–243 — Regime forfetario

Non-normative commi of this file:

@nonnormativo tu_imposte_redditi 242 1 repeal list («Restano abrogati» a)-c))
@nonnormativo tu_imposte_redditi 243 1 only allows ministerial decrees and provvedimenti of the Agenzia to implement the Capo
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteC
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.VocC

namespace Forfetario

/-- Facts of a sole trader or professional for the previous year. -/
structure AnnoPrecedente where
  /-- revenues or fees, annualised (ragguagliati ad anno), summed over all ATECO
  codes (art. 232 c. 2 b)), excluding extra amounts declared under art. 49 c. 13
  TU adempimenti (c. 2 a)) -/
  ricaviRagguagliati : Euro
  /-- spending on ancillary work, employees, collaborators (art. 52 c. 1 c), d)),
  profit shares to associates (art. 55 c. 2 b)) and art. 71 work -/
  speseLavoro : Euro
  /-- employment and assimilated income (artt. 51, 52) -/
  redditoLavoroDipendente : Euro
  rapportoLavoroCessato : Bool

/-! ## Art. 232 — Requisiti di accesso -/

/-- @fonte tu_imposte_redditi 232 1 a
Revenues or fees, annualised, «non superiori a euro 85.000». -/
def requisitoRicavi (a : AnnoPrecedente) : Bool := a.ricaviRagguagliati ≤ 8500000

/-- @fonte tu_imposte_redditi 232 1 b
Labour costs «complessivamente non superiore a euro 20.000 lordi». -/
def requisitoSpese (a : AnnoPrecedente) : Bool := a.speseLavoro ≤ 2000000

/-- @fonte tu_imposte_redditi 232 1
Individuals carrying on a business, art or profession apply the regime if
both requirements held in the previous year. -/
def requisiti (a : AnnoPrecedente) : Bool := requisitoRicavi a && requisitoSpese a

/-- @fonte tu_imposte_redditi 232 2
For the revenue test: a) extra amounts declared under art. 49 c. 13 TU
adempimenti do not count; b) revenues of different ATECO activities are
summed. -/
def ricaviPerVerifica (ricaviPerAteco : List Euro) (_componentiUlterioriArt49c13 : Euro) : Euro :=
  somma ricaviPerAteco

/-- @fonte tu_imposte_redditi 232 3
Those starting an activity may use the regime by stating in the start-of-
activity declaration (art. 68 TU IVA) that they presume the requirements
are met. -/
def accessoInizioAttivita (dichiaraPresunzioneRequisiti : Bool) : Bool := dichiaraPresunzioneRequisiti

/-! ## Art. 233 — Cause di esclusione -/

/-- Facts for the exclusions of art. 233 c. 1. -/
structure Esclusioni where
  /-- a) special VAT regimes or flat-rate income regimes -/
  regimeSpeciale : Bool := false
  /-- b) non-resident; and whether EU/EEA with exchange of information and ≥ 75 %
  of total income produced in Italy -/
  nonResidente : Bool := false
  ueSeeConScambio : Bool := false
  redditoItalia : Euro := 0
  redditoTotale : Euro := 0
  /-- c) mainly sells buildings, building land, or new means of transport -/
  cessioniImmobiliOMezziNuovi : Bool := false
  /-- d) partner of a partnership, association or family business, or controls an
  srl or associazione in partecipazione, with activities related to its own -/
  partecipazioneRiconducibile : Bool := false
  /-- e) works mainly for current or past (two previous periods) employers or
  related parties -/
  prevalenteVersoExDatori : Bool := false
  /-- e) new activity after compulsory traineeship -/
  dopoPraticaObbligatoria : Bool := false

/-- @fonte tu_imposte_redditi 233 1 a
Users of special VAT regimes or flat-rate income regimes are excluded. -/
def esclusoA (e : Esclusioni) : Bool := e.regimeSpeciale

/-- @fonte tu_imposte_redditi 233 1 b
Non-residents are excluded, except EU/EEA residents (with adequate exchange of
information) producing in Italy «almeno il 75 per cento del reddito
complessivamente prodotto»; for VAT, EU-established persons use the
franchise of TU IVA title XVII chapter II. -/
def esclusoB (e : Esclusioni) : Bool :=
  e.nonResidente && !(e.ueSeeConScambio && 100 * e.redditoItalia ≥ 75 * e.redditoTotale)

/-- @fonte tu_imposte_redditi 233 1 c
Those who exclusively or mainly sell buildings, building land or new means of
transport are excluded. -/
def esclusoC (e : Esclusioni) : Bool := e.cessioniImmobiliOMezziNuovi

/-- @fonte tu_imposte_redditi 233 1 d
Those who also hold interests in partnerships, associations or family
businesses, or control srl or associazioni in partecipazione carrying on
related activities, are excluded. -/
def esclusoD (e : Esclusioni) : Bool := e.partecipazioneRiconducibile

/-- @fonte tu_imposte_redditi 233 1 e
Those working mainly for current or recent employers (two previous periods)
or related parties are excluded, save new activities after compulsory
traineeship. `deroga` = the exceptions of cc. 2-4. -/
def esclusoE (e : Esclusioni) (deroga : Bool) : Bool :=
  e.prevalenteVersoExDatori && !e.dopoPraticaObbligatoria && !deroga

/-- @fonte tu_imposte_redditi 233 1 f
Those with employment and assimilated income «eccedenti l'importo di euro
30.000» in the previous year are excluded; the test is irrelevant if the
employment has ended. -/
def esclusoF (a : AnnoPrecedente) : Bool :=
  a.redditoLavoroDipendente > 3000000 && !a.rapportoLavoroCessato

/-- Facts for the derogations of cc. 2-4. -/
structure Deroga where
  iscrittoAlbo : Bool
  /-- employer has more than 250 employees at 1 January of the year of the contracts -/
  dipendentiDatoreAl1Gennaio : Nat
  /-- simultaneous part-time open-ended hire -/
  assunzioneContestualePartTime : Bool
  /-- part-time hours as % of full time -/
  orarioPct : Nat
  domicilioProfessionaleDistinto : Bool
  /-- c. 3: specific agreements under art. 8 DL 138/2011 -/
  inteseArt8 : Bool
  /-- c. 4: self-employment contract certified (art. 76 D.Lgs. 276/2003) -/
  contrattoCertificato : Bool
  /-- c. 4: no overlap of object, modalities, hours, days -/
  nessunaSovrapposizione : Bool

/-- Common conditions of c. 2 (also required by c. 3). -/
def condizioniComma2 (d : Deroga) : Bool :=
  d.dipendentiDatoreAl1Gennaio > 250 && d.assunzioneContestualePartTime &&
  d.orarioPct ≥ 40 && d.orarioPct ≤ 50 && d.domicilioProfessionaleDistinto

/-- @fonte tu_imposte_redditi 233 4
C. 2 applies «esclusivamente a condizione che» the self-employment contract is
certified and does not overlap the employment contract. -/
def condizioniComma4 (d : Deroga) : Bool := d.contrattoCertificato && d.nessunaSovrapposizione

/-- @fonte tu_imposte_redditi 233 2
Cause e) does not apply to professionals on a register working for an
employer with more than 250 employees at 1 January, with a simultaneous
open-ended part-time hire at 40-50 % of full time, and a distinct
professional domicile. -/
def derogaComma2 (d : Deroga) : Bool := d.iscrittoAlbo && condizioniComma2 d && condizioniComma4 d

/-- @fonte tu_imposte_redditi 233 3
Without a register, cause e) does not apply to the self-employed in the cases
of agreements under art. 8 DL 138/2011, «fatti salvi gli ulteriori requisiti
previsti dal comma 2». -/
def derogaComma3 (d : Deroga) : Bool := !d.iscrittoAlbo && d.inteseArt8 && condizioniComma2 d

def escluso (e : Esclusioni) (a : AnnoPrecedente) (d : Option Deroga) : Bool :=
  let der := match d with
    | some x => derogaComma2 x || derogaComma3 x
    | none => false
  esclusoA e || esclusoB e || esclusoC e || esclusoD e || esclusoE e der || esclusoF a

/-! ## Art. 234 — IVA -/

/-- @fonte tu_imposte_redditi 234 1 a
They «non esercitano la rivalsa dell'imposta» (art. 55 TU IVA) on domestic
supplies. -/
def rivalsaIVA (operazioneNazionale : Bool) : Bool := !operazioneNazionale

/-- @fonte tu_imposte_redditi 234 1 b
Intra-EU supplies of goods follow art. 39 c. 3 TU IVA. -/
def cessioniIntraUE : String := "TU IVA art. 39 c. 3"

/-- @fonte tu_imposte_redditi 234 1 c
Intra-EU acquisitions follow art. 8 c. 6 c) TU IVA. -/
def acquistiIntraUE : String := "TU IVA art. 8 c. 6 c)"

/-- @fonte tu_imposte_redditi 234 1 d
Services to and from non-residents follow artt. 17-23 TU IVA. -/
def serviziNonResidenti : String := "TU IVA artt. 17-23"

/-- @fonte tu_imposte_redditi 234 1 e
Imports and exports follow TU IVA, but they cannot buy VAT-free as habitual
exporters (art. 45 c. 1 d), c. 2), and have no right to deduct input VAT
(artt. 56-60). -/
def plafondEsportatore : Bool := false
def detrazioneIVA : Bool := false

/-- @fonte tu_imposte_redditi 234 1 f
VAT on reverse-charge purchases (art. 64 TU IVA), including intra-EU, is paid
«entro il 16 del secondo mese successivo a ciascuno dei trimestri solari».
Returns (month, day) of the deadline for quarter `q` (1-4); month 13/14 =
next year's January/February. -/
def termineReverseCharge (q : Nat) : Nat × Nat := (3 * q + 2, 16)

theorem quarto_trimestre : termineReverseCharge 4 = (14, 16) := by decide

/-- @fonte tu_imposte_redditi 234 2
Save c. 3, exempt from paying VAT and from all TU IVA obligations except
numbering and keeping purchase invoices and customs bills, certifying fees and
keeping documents; invoices may be simplified (art. 73 TU IVA) whatever the
amount; the exemption from certification under art. 2 DPR 696/1996 stays. -/
inductive ObbligoIVA | versamento | registrazione | dichiarazione | liquidazioni
  | numerazioneConservazioneFattureAcquisto | certificazioneCorrispettivi | conservazioneDocumenti
  deriving DecidableEq

def obbligoMantenuto : ObbligoIVA → Bool
  | .numerazioneConservazioneFattureAcquisto | .certificazioneCorrispettivi
  | .conservazioneDocumenti => true
  | _ => false

def fatturaSemplificataAmmessa (_importo : Euro) : Bool := true

/-- @fonte tu_imposte_redditi 234 3
For operations where they are the VAT debtor, they issue or integrate the
invoice with rate and tax and pay «entro il giorno 16 del mese successivo».
Returns (month offset, day). -/
def termineDebitore : Nat × Nat := (1, 16)

/-- @fonte tu_imposte_redditi 234 4
Moving from ordinary VAT to the regime requires the art. 59 TU IVA
adjustment of deduction in the last ordinary-year return; the reverse move
(also by option) requires it in the first ordinary-year return. -/
inductive Passaggio | ordinarioAForfetario | forfetarioAOrdinario
def annoRettifica : Passaggio → (ultimoOrdinario primoOrdinario : Nat) → Nat
  | .ordinarioAForfetario, u, _ => u
  | .forfetarioAOrdinario, _, p => p

/-- @fonte tu_imposte_redditi 234 5
The last VAT settlement includes the tax on operations not yet chargeable
(artt. 24 c. 5 and 132 TU IVA, cash accounting) and may deduct the tax on
unpaid purchases made under the art. 132 option. -/
def ultimaLiquidazione (debitoOrdinario impostaNonEsigibile detrazioneAcquistiNonPagati : Euro) : Euro :=
  debitoOrdinario + impostaNonEsigibile - detrazioneAcquistiNonPagati

/-- @fonte tu_imposte_redditi 234 6
The deductible surplus of the last ordinary year «puo' essere chiesta a
rimborso ovvero puo' essere utilizzata in compensazione» (art. 3 TU
versamenti): either use, at the taxpayer's choice. -/
inductive UsoEccedenza | rimborso | compensazione
  deriving DecidableEq, Repr

/-! ## Art. 235 — Reddito e imposta -/

/-- Facts for the income computation. -/
structure Calcolo where
  ricaviPercepiti : Euro
  /-- profitability coefficient of Allegato D for the ATECO code (ATECO 2007
  until the ATECO 2025 coefficients are approved, c. 6) -/
  coefficienteAllegatoD : Int
  /-- compulsory social contributions paid (own and of dependent family
  collaborators, or non-dependent ones when no recourse) -/
  contributiPrevidenziali : Euro
  /-- prior-year losses (c. 5), used under the ordinary rules -/
  perditePregresse : Euro := 0

/-- @fonte tu_imposte_redditi 235 1
Income = receipts × Allegato D coefficient; contributions are deducted
(excess deductible from total income under art. 10); a 15 % substitute tax
replaces IRPEF, surcharges and IRAP; for family businesses it is due by the
entrepreneur on income gross of the family shares; IRPEF payment rules.
Returns (income, excess contributions to art. 10). -/
def reddito (c : Calcolo) : Euro × Euro :=
  let lordo := pct c.ricaviPercepiti c.coefficienteAllegatoD 100
  let dedotti := min c.contributiPrevidenziali (max 0 lordo)
  (lordo - dedotti, c.contributiPrevidenziali - dedotti)

/-- @fonte tu_imposte_redditi 235 2
Start-ups: for the first period and the four following «l'aliquota … e'
stabilita nella misura del 5 per cento» if a) no business, art or profession
in the three previous years; b) not a mere continuation of a previous job
(traineeship excepted); c) if taking over another's activity, its prior-year
revenues were within the art. 232 c. 1 limit. -/
def aliquota (annoInizio anno : Nat) (nessunaAttivita3Anni nonProsecuzione ricaviCedenteEntroLimite : Bool) : Int :=
  if anno ≤ annoInizio + 4 && nessunaAttivita3Anni && nonProsecuzione && ricaviCedenteEntroLimite
  then 5 else 15

/-- @fonte tu_imposte_redditi 235 5
Losses of periods before the regime reduce the c. 1 income «secondo le regole
ordinarie» (the ordinary limit is a parameter). -/
def redditoNettoPerdite (redditoForfetario perdite : Euro) (limiteOrdinario : Euro → Euro) : Euro :=
  redditoForfetario - min perdite (max 0 (limiteOrdinario redditoForfetario))

def imposta (c : Calcolo) (al : Int) (limiteOrdinario : Euro → Euro) : Euro :=
  pct (redditoNettoPerdite (reddito c).1 c.perditePregresse limiteOrdinario) al 100

theorem esempio_forfetario :
    imposta ⟨5000000, 78, 500000, 0⟩ 15 id = 510000 := by decide

/-- @fonte tu_imposte_redditi 235 3
Deferred positive and negative components of years before the regime enter,
for the residual instalments, the income of the year before the regime
starts; same for IRAP. Returns the adjusted income of that last year. -/
def redditoUltimoAnnoOrdinario (reddito quoteResiduePositive quoteResidueNegative : Euro) : Euro :=
  reddito + quoteResiduePositive - quoteResidueNegative

/-- @fonte tu_imposte_redditi 235 4
Receipts under the regime «non sono assoggettati a ritenuta d'acconto»,
upon a declaration by the taxpayer that the income bears the substitute
tax. -/
def ritenutaAcconto (dichiarazioneRilasciata : Bool) (ritenutaOrdinaria : Euro) : Euro :=
  if dichiarazioneRilasciata then 0 else ritenutaOrdinaria

/-- @fonte tu_imposte_redditi 235 6
Until the ATECO 2025 coefficients are approved, the Allegato D coefficient
is chosen by the ATECO 2007 code. -/
inductive Classificazione | ateco2007 | ateco2025
  deriving DecidableEq
def classificazioneCoefficienti (nuoviCoefficientiApprovati : Bool) : Classificazione :=
  if nuoviCoefficientiApprovati then .ateco2025 else .ateco2007

/-! ## Art. 236 — Semplificazioni -/

/-- @fonte tu_imposte_redditi 236 1
Exempt from registration and bookkeeping (documents must be kept, art. 29
cc. 1-4 TU adempimenti); return per DPR 322/1998; they need not withhold
(TU versamenti part I title II chapter II) except artt. 33 and 34, but they
state in the return the payee's tax code and the amounts paid without
withholding. The text names «i contribuenti di cui all'articolo 276, comma 1»
(see the report). -/
def obbligoScritture : Bool := false

def deveOperareRitenuta (articoloTUVersamenti : Nat) : Bool :=
  articoloTUVersamenti == 33 || articoloTUVersamenti == 34

/-! ## Art. 237 — Opzione per il regime ordinario -/

/-- @fonte tu_imposte_redditi 237 1
They may opt for ordinary VAT and income taxes; the option, notified in the
first annual return after the choice, lasts «almeno un triennio» and then
renews yearly while the choice is applied. -/
def vincolatoAllOpzione (annoOpzione anno : Nat) : Bool := anno ≥ annoOpzione && anno < annoOpzione + 3

/-! ## Art. 238 — Cessazione -/

/-- @fonte tu_imposte_redditi 238 1
The regime ends from the year after the one in which a requirement of art.
232 c. 1 fails or an exclusion of art. 233 c. 1 arises; it ends «dall'anno
stesso» if receipts exceed 100,000 euro, with VAT due from the operation that
crosses the limit. Returns the first year outside the regime. -/
def primoAnnoFuori (anno : Nat) (requisitoMeno causaOstativa : Bool) (ricaviAnno : Euro) : Option Nat :=
  if ricaviAnno > 10000000 then some anno
  else if requisitoMeno || causaOstativa then some (anno + 1)
  else none

theorem oltre_centomila : primoAnnoFuori 2026 false false 10000001 = some 2026 := by decide

/-- @fonte tu_imposte_redditi 238 1
Third period: «In tale ultimo caso e' dovuta l'imposta sul valore aggiunto a
partire dalle operazioni effettuate che comportano il superamento del predetto
limite.» Given the year's operations in order, marks those that bear VAT: the
one whose amount takes the running total above 100,000 euro, and every later
one. (Added by scenario `PersoneForfetario`: only the first two periods were
encoded.) -/
def operazioniConIva (operazioni : List Euro) : List Bool :=
  go 0 operazioni
where
  go (cumulato : Euro) : List Euro → List Bool
    | [] => []
    | x :: xs => decide (cumulato + x > 10000000) :: go (cumulato + x) xs

theorem operazioniConIva_esempio : operazioniConIva [9900000, 100000, 100, 5000] = [false, false, true, true] := by
  decide

/-- @fonte tu_imposte_redditi 238 2
On moving from the regime to ordinary rules, revenues already taxed are
ignored later and those not yet taxed count when cashed; costs of the regime
years are irrelevant later; on later sale of assets bought before the regime,
the residual cost at the end of the year before the regime counts; for assets
bought during the regime, the purchase price. -/
def costoFiscaleBeneStrumentale (acquistatoPrimaDelRegime : Bool)
    (costoResiduoAnnoPrecedenteRegime prezzoAcquisto : Euro) : Euro :=
  if acquistatoPrimaDelRegime then costoResiduoAnnoPrecedenteRegime else prezzoAcquisto

def ricavoRilevanteDopo (giaTassatoNelForfetario : Bool) : Bool := !giaTassatoNelForfetario

def spesaForfetarioRilevanteDopo : Bool := false

/-! ## Art. 239 — Obblighi informativi -/

/-- @fonte tu_imposte_redditi 239 1
The return-form provvedimento sets specific information duties for the
regime, excluding data already in the Agenzia's databases or due to be
declared or communicated by the filing date. -/
def datoRichiedibile (giaNelleBancheDati daComunicareEntroDichiarazione : Bool) : Bool :=
  !giaNelleBancheDati && !daComunicareEntroDichiarazione

/-! ## Art. 240 — Coordinamento -/

/-- @fonte tu_imposte_redditi 240 1
Assessment, collection, penalties and litigation follow direct-tax, VAT and
IRAP rules; after a final assessment showing a failed requirement or an
exclusion, the regime ends «dall'anno successivo» (from tax period 2026). -/
def primoAnnoFuoriDaAccertamento (annoAccertamentoDefinitivo : Nat) : Nat := annoAccertamentoDefinitivo + 1

/-- @fonte tu_imposte_redditi 240 2
Income-based requirements for any benefit also count the forfetario income. -/
def redditoRilevante (altri forfetario : Euro) : Euro := altri + forfetario

/-! ## Art. 241 — Contributi previdenziali -/

/-- @fonte tu_imposte_redditi 241 1
Forfetario businesses may apply the reduced contribution regime. -/
def ammessiRegimeContributivo (forfetario impresa : Bool) : Bool := forfetario && impresa

/-- @fonte tu_imposte_redditi 241 2
The forfetario income is the base (art. 1 L. 233/1990); contributions are
«ridotta del 35 per cento»; credit per art. 2 c. 29 L. 335/1995. -/
def contributoRidotto (contributoOrdinario : Euro) : Euro :=
  contributoOrdinario - pct contributoOrdinario 35 100

/-- @fonte tu_imposte_redditi 241 3
With family helpers, the share of income for collaborators may be set «fino
a un massimo, complessivamente, del 49 per cento»; their base follows art.
3-bis DL 384/1992. -/
def quotaCollaboratoriAmmessa (q : Frazione) : Bool := !(oltre q 49 100)

/-- @fonte tu_imposte_redditi 241 4
Balance and advance contributions are paid by the income-tax deadlines. -/
def termine : Termine := .saldoImposteRedditi

/-- @fonte tu_imposte_redditi 241 5
For them and family helpers already INPS pensioners aged over 65, art. 59
c. 15 L. 449/1997 does not apply. -/
def art59c15Applicabile (pensionatoINPS : Bool) (eta : Nat) : Bool := !(pensionatoINPS && eta > 65)

/-- @fonte tu_imposte_redditi 241 6
Family helpers do not get the three-point reduction of art. 1 c. 2 L.
233/1990. -/
def riduzioneTrePuntiCollaboratori : Bool := false

/-- @fonte tu_imposte_redditi 241 7
The reduced regime ends the year after a requirement fails or an exclusion
arises; returning to the ordinary regime bars re-entry for ever; it cannot
start if requirements fail in the year of the request. -/
def accessoAmmesso (giaUscito requisitiNellAnnoRichiesta : Bool) : Bool :=
  !giaUscito && requisitiNellAnnoRichiesta

/-- First period of c. 7: the reduced regime ceases «a partire dall'anno
successivo» to the one in which a condition of art. 232 c. 1 fails or an
exclusion of art. 233 c. 1 arises; from then the ordinary contribution
regime applies. Returns the first year under the ordinary regime. -/
def primoAnnoOrdinarioContributivo (anno : Nat) (requisitoMeno causaOstativa : Bool) : Option Nat :=
  if requisitoMeno || causaOstativa then some (anno + 1) else none

/-- Combined test of c. 7 for a given year: never after an exit, and only if
the requirements hold in the year of the request. -/
def inRegimeAgevolato (giaUscito requisitiNellAnnoRichiesta causaOstativaAnnoPrecedente : Bool) : Bool :=
  accessoAmmesso giaUscito requisitiNellAnnoRichiesta && !causaOstativaAnnoPrecedente

/-- @fonte tu_imposte_redditi 241 8
New businesses apply by online declaration to INPS; existing ones «entro il
termine di decadenza del 28 febbraio di ciascun anno»; if late, access from
the next year by refiling on time. Returns the first year of the reduced
regime. Dates as (month, day). -/
def annoAccesso (anno : Nat) (nuovaAttivita : Bool) (dataPresentazione : Nat × Nat) : Nat :=
  if nuovaAttivita then anno
  else if dataPresentazione.1 < 2 || (dataPresentazione.1 = 2 && dataPresentazione.2 ≤ 28) then anno
  else anno + 1

/-- @fonte tu_imposte_redditi 241 9
The Agenzia and INPS set the data-transmission procedures and deadlines.
@parziale pure delegation of operational modalities -/
def entiCompetenti : List String := ["Agenzia delle entrate", "INPS"]

/-! ## Art. 242 — Regimi previgenti -/

/-- @fonte tu_imposte_redditi 242 2
Those in the «regime di vantaggio» (art. 27 cc. 1-2 DL 98/2011) in the period
in progress at 31 Dec 2014 may keep it to the end of the five-year period
«e comunque fino al compimento del trentacinquesimo anno di eta'». -/
def vantaggioContinua (annoInizio anno etaNellAnno : Nat) (nelRegimeAl2014 : Bool) : Bool :=
  nelRegimeAl2014 && (anno < annoInizio + 5 || etaNellAnno < 35)

/-- @fonte tu_imposte_redditi 242 3
Notwithstanding c. 1 b), c), the previous regimes (art. 27 cc. 1, 2, 7 DL
98/2011; L. 244/2007 cc. 96-115, 117) stay available to those who choose
them during 2015. -/
def sceltaAmmessa (annoScelta : Nat) (requisiti : Bool) : Bool := annoScelta = 2015 && requisiti

end Forfetario

end LeanLeggi.Codice.ImposteRedditi.ParteC
