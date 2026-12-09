import LeanLeggi.Codice.ImposteRedditi.VocabolarioC
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 216–231

Employment-income special regimes: TFR on outplacement, cross-border
workers, study grants, cooperatives, bonus surtax, impatriates, returning
researchers, tips, productivity bonuses, nurses' overtime, Monaco pensions,
teachers' private lessons.

Non-normative commi of this file:

@nonnormativo tu_imposte_redditi 226 8 only delegates the modalities of the option to a provvedimento of the Agenzia
@nonnormativo tu_imposte_redditi 231 3 only delegates option and payment modalities to a provvedimento of the Agenzia
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteC
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.VocC

/-! ## Art. 216 — TFR e assegno di ricollocazione -/
namespace A216

/-- @fonte tu_imposte_redditi 216 1
A worker who, while using the service of art. 24-bis c. 2 D.Lgs. 148/2015,
accepts a job with an employer whose ownership is not substantially the same
is exempt on the termination sums «entro il limite massimo di nove
mensilita' della retribuzione di riferimento» for TFR; further sums follow the
ordinary rules. Returns the taxable part. -/
def parteImponibile (inServizioRicollocazione assettiNonCoincidenti : Bool)
    (somme retribuzioneMensileTFR : Euro) : Euro :=
  if inServizioRicollocazione && assettiNonCoincidenti then
    max 0 (somme - 9 * retribuzioneMensileTFR)
  else somme

end A216

/-! ## Art. 217 — Franchigia frontalieri -/
namespace A217

/-- @fonte tu_imposte_redditi 217 1
From 1 January 2024, employment income earned abroad in a border zone or
neighbouring country, continuously and as the sole object of the
relationship, by residents «concorre a formare il reddito complessivo per
l'importo eccedente euro 10.000». -/
def redditoConcorrente (anno : Nat) (frontaliere : Bool) (reddito : Euro) : Euro :=
  if anno ≥ 2024 && frontaliere then max 0 (reddito - 1000000) else reddito

theorem franchigia : redditoConcorrente 2024 true 2500000 = 1500000 := by decide

end A217

/-- «A decorrere dal periodo d'imposta successivo a quello in corso alla data
del 17 luglio 2023» (artt. 218–220): for a calendar-year tax period, from 2024. -/
def dalPeriodoSuccessivo17Luglio2023 (periodo : Nat) : Bool := periodo ≥ 2024

/-! ## Art. 218 — Contributi per prepensionamento dei frontalieri -/
namespace A218

/-- @fonte tu_imposte_redditi 218 1
From the period after the one in progress at 17 July 2023, contractual early
retirement contributions paid by cross-border workers to the foreign
State's bodies «sono deducibili dal reddito complessivo nell'importo
risultante da idonea documentazione». -/
def deducibile (periodo : Nat) (frontaliere prepensionamentoDiCategoriaContrattuale
    aCaricoLavoratoreVersoEnteStatoLavoro : Bool) (documentato : Euro) : Euro :=
  if dalPeriodoSuccessivo17Luglio2023 periodo && frontaliere && prepensionamentoDiCategoriaContrattuale
     && aCaricoLavoratoreVersoEnteStatoLavoro then max 0 documentato else 0

theorem prima2024 : deducibile 2023 true true true 100 = 0 := by decide

end A218

/-! ## Art. 219 — Assegni familiari esteri dei frontalieri -/
namespace A219

/-- @fonte tu_imposte_redditi 219 1
From the same period, family allowances paid by the social-security bodies of
the State where the cross-border worker works are excluded from the IRPEF
base. -/
def escluso (periodo : Nat) (frontaliere assegnoSostegnoNucleoFamiliare
    erogatoDaEntePrevidenzaStatoLavoro : Bool) : Bool :=
  dalPeriodoSuccessivo17Luglio2023 periodo && frontaliere && assegnoSostegnoNucleoFamiliare &&
  erogatoDaEntePrevidenzaStatoLavoro

end A219

/-! ## Art. 220 — Frontalieri svizzeri che lavorano in Italia -/
namespace A220

/-- @fonte tu_imposte_redditi 220 1
For a cross-border worker resident in Switzerland (art. 2 b) of the 2020
Agreement, point 2 of the Protocol), net IRPEF and surcharges on Italian
employment income «sono ridotte del 20 per cento»; the reductions stated in
the CU by the withholding agent stand even if a return is filed. -/
def impostaRidotta (periodo : Nat) (frontaliereResidenteSvizzera lavoroDipendenteInItalia : Bool)
    (impostaNettaEAddizionali : Euro) : Euro :=
  if dalPeriodoSuccessivo17Luglio2023 periodo && frontaliereResidenteSvizzera && lavoroDipendenteInItalia
  then impostaNettaEAddizionali - pct impostaNettaEAddizionali 20 100
  else impostaNettaEAddizionali

/-- Second period of c. 1: the reduction stated in the CU by the withholding
agent «spetta comunque» in that amount even if the worker files a return. -/
def riduzioneSpettante (riduzioneInCU _riduzioneRicalcolataInDichiarazione : Euro) : Euro :=
  riduzioneInCU

end A220

/-! ## Art. 221 — Frontalieri «vecchi» verso la Svizzera -/
namespace A221

/-- Facts for the option of c. 1 / c. 5. -/
structure Frontaliere where
  /-- resident in a municipality of Allegato H -/
  comuneAllegatoH : Bool
  /-- resident in a municipality of the provinces of Brescia or Sondrio in Allegato I -/
  comuneAllegatoI : Bool
  /-- a) frontaliere under art. 2 of the 2020 Italy-Switzerland Agreement -/
  frontaliereAccordo : Bool
  /-- b) at 17 July 2023, or between 31 Dec 2018 and that date, worked in the
  given canton for a Swiss employer (or one with PE/fixed base there) -/
  lavoratoGrigioni : Bool
  lavoratoTicino : Bool
  lavoratoVallese : Bool
  /-- c) taxed in Switzerland under art. 3 of the Agreement -/
  tassatoArt3 : Bool

/-- @fonte tu_imposte_redditi 221 1
Employees resident in Allegato H municipalities may opt for a substitute tax
«pari al 25 per cento delle imposte applicate in Svizzera» if a), b)
(Grigioni, Ticino or Vallese) and c) hold. -/
def requisitiComma1 (f : Frontaliere) : Bool :=
  f.comuneAllegatoH && f.frontaliereAccordo &&
  (f.lavoratoGrigioni || f.lavoratoTicino || f.lavoratoVallese) && f.tassatoArt3

def impostaSostitutiva (imposteSvizzereInEuro : Euro) : Euro := pct imposteSvizzereInEuro 25 100

/-- @fonte tu_imposte_redditi 221 2
After the option, Swiss taxes on the income «non sono ammesse in
detrazione», notwithstanding art. 11 c. 5. -/
def creditoImposteEstere (opzione : Bool) (credito : Euro) : Euro := if opzione then 0 else credito

/-- @fonte tu_imposte_redditi 221 3
The option is made in the tax return; the tax is paid by the deadline for the
balance of income taxes. -/
def opzioneValida (esercitataInDichiarazione : Bool) : Bool := esercitataInDichiarazione

/-- @fonte tu_imposte_redditi 221 4
Swiss taxes are converted «sulla base del cambio medio annuale del periodo
d'imposta» (rate in euro cents per franc ×10,000); ordinary direct-tax rules
for assessment, collection, penalties, litigation. -/
def inEuro (imposteFranchi : Int) (cambioMedioAnnuo : Int) : Euro := imposteFranchi * cambioMedioAnnuo / 10000

/-- @fonte tu_imposte_redditi 221 5
The option is open also to residents of the Allegato I municipalities of the
provinces of Brescia and Sondrio meeting a) and c) who worked in the cantons
of Ticino and Vallese (not Grigioni). -/
def requisitiComma5 (f : Frontaliere) : Bool :=
  f.comuneAllegatoI && f.frontaliereAccordo && (f.lavoratoTicino || f.lavoratoVallese) && f.tassatoArt3

def puoOptare (f : Frontaliere) : Bool := requisitiComma1 f || requisitiComma5 f

/-- @fonte tu_imposte_redditi 221 6
Those who opt are subject «in ogni caso» to art. 1 cc. 237-239 L. 213/2023
(health-service contribution). -/
def contributoSSNDovuto (opzione : Bool) : Bool := opzione

/-- @fonte tu_imposte_redditi 221 7
Notwithstanding art. 10 c. 1 f), those who opt «detraggono dall'imposta
sostitutiva un importo pari al 20 per cento dei contributi» of L. 213/2023. -/
def sostitutivaNetta (sostitutiva contributiSSN : Euro) : Euro :=
  max 0 (sostitutiva - pct contributiSSN 20 100)

/-- @fonte tu_imposte_redditi 221 8
The article applies from tax period 2024. -/
def applicabile (periodo : Nat) : Bool := periodo ≥ 2024

end A221

/-! ## Art. 222 — Borse di studio -/
namespace A222

/-- Kinds of grants named in the article. -/
inductive Borsa
  /-- c. 1: L. 398/1989 grants; study allowances from State (D.Lgs. 68/2012),
  ordinary-statute regions, special regions and the autonomous provinces -/
  | l398OAssegnoStudio
  /-- c. 2: grants of the province of Bolzano for specialisation, PhD, post-doc,
  courses abroad -/
  | provinciaBolzano
  /-- c. 3: grants of art. 4 c. 5 L. 210/1998 -/
  | l210art4c5
  /-- c. 4: Socrates grants announced from 1 Jan 2000, plus university top-ups -/
  | socrates (importoAnnuoComplessivo : Euro)
  /-- c. 5: Erasmus+ mobility grants -/
  | erasmusPlus
  /-- c. 6: grants of L. 232/2016 cc. 273-289 -/
  | l232
  /-- c. 7: grants to ITS Academy students from 2025 -/
  | itsAcademy (anno : Nat)

/-- @fonte tu_imposte_redditi 222 1
«Sono esenti dall'imposta sul reddito delle persone fisiche le borse di
studio di cui alla legge 30 novembre 1989, n. 398 e gli assegni di studio»
paid by the State, the regions and the autonomous provinces. -/
def esenteComma1 : Borsa → Bool
  | .l398OAssegnoStudio => true
  | _ => false

/-- @fonte tu_imposte_redditi 222 2
Bolzano grants for specialisation, PhD, post-doc research and courses abroad
are IRPEF-exempt for the recipients. -/
def esenteComma2 : Borsa → Bool
  | .provinciaBolzano => true
  | _ => false

/-- @fonte tu_imposte_redditi 222 3
Grants of art. 4 c. 5 L. 210/1998 follow c. 1 (exempt) and art. 6 c. 7
L. 398/1989; the distribution criteria are set yearly by ministerial decree. -/
def esenteComma3 : Borsa → Bool
  | .l210art4c5 => true
  | _ => false

/-- @fonte tu_imposte_redditi 222 4
Socrates grants and university top-ups are exempt «a condizione che
l'importo complessivo annuo non sia superiore a euro 7.746,85». -/
def esenteComma4 : Borsa → Bool
  | .socrates x => x ≤ 774685
  | _ => false

/-- @fonte tu_imposte_redditi 222 5
For the whole Erasmus+ programme, mobility grants to university and AFAM
students get «le esenzioni previste all'articolo 215, comma 1». -/
def esenteComma5 : Borsa → Bool
  | .erasmusPlus => true
  | _ => false

/-- @fonte tu_imposte_redditi 222 6
Grants of L. 232/2016 cc. 273-289 follow c. 1. -/
def esenteComma6 : Borsa → Bool
  | .l232 => true
  | _ => false

/-- @fonte tu_imposte_redditi 222 7
«A decorrere dall'anno d'imposta 2025» grants paid by public bodies and ITS
Academy foundations to ITS students are exempt. -/
def esenteComma7 : Borsa → Bool
  | .itsAcademy a => a ≥ 2025
  | _ => false

def esente (b : Borsa) : Bool :=
  esenteComma1 b || esenteComma2 b || esenteComma3 b || esenteComma4 b ||
  esenteComma5 b || esenteComma6 b || esenteComma7 b

theorem socrates_limite : esente (.socrates 774686) = false := by decide

end A222

/-! ## Art. 223 — Lavoratori e cooperative -/
namespace A223

/-- @fonte tu_imposte_redditi 223 1
Lump-sum advance NASpI (art. 8 c. 1 D.Lgs. 22/2015) used to subscribe the
capital of a worker cooperative «si considera non imponibile»; a
provvedimento sets the procedure, including proof that the whole amount went
to the cooperative's capital. -/
def naspiImponibile (destinataInteramenteACapitaleCoopLavoro : Bool) (importo : Euro) : Euro :=
  if destinataInteramenteACapitaleCoopLavoro then 0 else importo

/-- @fonte tu_imposte_redditi 223 2
TFR amounts requested by workers and used to subscribe the capital of
workers' buy-out cooperatives (art. 23 c. 3-quater DL 83/2012) «non
concorrono alla formazione del reddito imponibile». -/
def tfrImponibile (destinatoACoopWorkersBuyout : Bool) (importo : Euro) : Euro :=
  if destinatoACoopWorkersBuyout then 0 else importo

end A223

/-! ## Art. 224 — Bonus e stock options nel settore finanziario -/
namespace A224

/-- Facts on variable pay. -/
structure Remunerazione where
  /-- dirigente or co.co.co. in the financial sector -/
  dirigenteOCollaboratoreFinanziario : Bool
  /-- paid by an art. 161 c. 1 a) or b) entity (c. 5) -/
  erogatoreArt161ab : Bool
  parteFissa : Euro
  variabile : Euro
  /-- c. 4: sum paid to unrelated Terzo settore entities for the whole period -/
  versatoTerzoSettore : Euro := 0

/-- @fonte tu_imposte_redditi 224 1
Bonus and stock options exceeding three times the fixed pay, paid to
financial-sector managers and collaborators, bear «una aliquota addizionale
del 10 per cento». -/
def soggetta (r : Remunerazione) : Bool :=
  r.dirigenteOCollaboratoreFinanziario && r.erogatoreArt161ab && r.variabile > 3 * r.parteFissa

/-- @fonte tu_imposte_redditi 224 3
The surtax applies «sull'ammontare che eccede l'importo corrispondente alla
parte fissa della retribuzione». -/
def addizionaleLorda (r : Remunerazione) : Euro :=
  if soggetta r then pct (r.variabile - r.parteFissa) 10 100 else 0

/-- @fonte tu_imposte_redditi 224 4
Cc. 1-3 do not apply if the payer gives «almeno il doppio dell'addizionale
dovuta» for the whole period to Terzo settore entities not in its control
chain. -/
def addizionale (r : Remunerazione) : Euro :=
  let a := addizionaleLorda r
  if r.versatoTerzoSettore ≥ 2 * a then 0 else a

/-- @fonte tu_imposte_redditi 224 2
The surtax is withheld by the withholding agent on payment; ordinary
income-tax rules for assessment, collection, penalties and litigation. -/
def trattenutaDalSostituto (r : Remunerazione) : Euro := addizionale r

/-- @fonte tu_imposte_redditi 224 5
Cc. 1-4 apply to the entities of art. 161 c. 1 a) and b) (financial
intermediaries and financial holding companies); see `erogatoreArt161ab`. -/
def ambitoSoggettivo (intermediarioFinanziario societaPartecipazioneFinanziaria : Bool) : Bool :=
  intermediarioFinanziario || societaPartecipazioneFinanziaria

theorem esempio_bonus :
    addizionale ⟨true, true, 10000000, 50000000, 0⟩ = 4000000 := by decide

end A224

/-! ## Art. 225 — Lavoratori impatriati -/
namespace A225

/-- Facts on an impatriate worker. -/
structure Impatriato where
  /-- a) undertakes to keep Italian tax residence for four years -/
  impegnoResidenza : Bool
  /-- b) tax periods spent non-resident before the move -/
  periodiNonResidente : Nat
  /-- b) works in Italy for the same employer (or its group, c. 2) as abroad -/
  stessoDatoreOGruppo : Bool
  /-- b) 2): was employed in Italy by that employer or group before going abroad -/
  giaImpiegatoInItaliaStessoGruppo : Bool
  /-- c) works in Italy for most of the period -/
  lavoroPrevalenteInItalia : Bool
  /-- d) highly qualified (D.Lgs. 108/2012, 206/2007) or AI researcher -/
  altaQualificazione : Bool
  /-- c. 4: moved with a minor child, or a child born/adopted during the regime,
  resident in Italy (c. 5) -/
  figlioMinoreResidente : Bool

/-- @fonte tu_imposte_redditi 225 1 b
Not resident in the three previous periods; six if for the same employer or
group, seven if previously employed in Italy by it. -/
def periodiMinimi (i : Impatriato) : Nat :=
  if !i.stessoDatoreOGruppo then 3
  else if i.giaImpiegatoInItaliaStessoGruppo then 7 else 6

/-- @fonte tu_imposte_redditi 225 1
Employment, assimilated and professional income produced in Italy by
workers moving their residence, «entro il limite annuo di euro 600.000»,
concorre «limitatamente al 50 per cento» if a)–d) hold. Returns the amount
that enters income (the excess over 600,000 enters in full). -/
def requisiti (i : Impatriato) : Bool :=
  i.impegnoResidenza && i.periodiNonResidente ≥ periodiMinimi i &&
  i.lavoroPrevalenteInItalia && i.altaQualificazione

/-- @fonte tu_imposte_redditi 225 4
The percentage «e' ridotta al 40 per cento» with a minor child moving in, or
a child born or adopted during the regime (then from that period for the
residual time). -/
def percentuale (i : Impatriato) : Int := if i.figlioMinoreResidente then 40 else 50

def redditoConcorrente (i : Impatriato) (reddito : Euro) : Euro :=
  if requisiti i then
    let agevolato := min reddito 60000000
    pct agevolato (percentuale i) 100 + (reddito - agevolato)
  else reddito

theorem esempio_impatriato :
    redditoConcorrente ⟨true, 3, false, false, true, true, false⟩ 10000000 = 5000000 := by decide

/-- @fonte tu_imposte_redditi 225 2
Same group: control under art. 2359 c. 1 n. 1 c.c., direct or indirect, or
common control by another person. -/
def stessoGruppo (controlloDirettoOIndiretto comuneControllo : Bool) : Bool :=
  controlloDirettoOIndiretto || comuneControllo

/-- @fonte tu_imposte_redditi 225 3
The regime applies in the period of the move and the four following; if
residence is not kept «per almeno quattro anni» the benefits are recovered
with interest. Returns (period in regime?, forfeiture?). -/
def periodoAgevolato (annoTrasferimento anno : Nat) : Bool :=
  anno ≥ annoTrasferimento && anno ≤ annoTrasferimento + 4

def decadenza (anniResidenzaMantenuta : Nat) : Bool := anniResidenzaMantenuta < 4

/-- @fonte tu_imposte_redditi 225 5
The 40 % applies only if the minor child (or adopted minor) is resident in
Italy during the regime. -/
def maggioreAgevolazione (figlioMinore residenteInItalia : Bool) : Bool := figlioMinore && residenteInItalia

/-- @fonte tu_imposte_redditi 225 6
For periods before the one in progress at 29 Dec 2023, Italian citizens count
as non-resident if enrolled in AIRE or resident elsewhere under a tax
treaty. -/
def nonResidentePregresso (iscrittoAIRE residenteAlteroStatoPerConvenzione : Bool) : Bool :=
  iscrittoAIRE || residenteAlteroStatoPerConvenzione

/-- @fonte tu_imposte_redditi 225 7
The regime applies within the de minimis regulations (UE) 2023/2831,
1408/2013, 717/2014.
@parziale the de minimis ceilings are external and taken as input -/
def entroDeMinimis (aiutiTriennio massimaleDeMinimis : Euro) : Bool := aiutiTriennio ≤ massimaleDeMinimis

/-- @fonte tu_imposte_redditi 225 8
Applies to those moving tax residence from tax period 2024, save c. 9 second
period and c. 10. -/
def applicabile (annoTrasferimento : Nat) : Bool := annoTrasferimento ≥ 2024

/-- @fonte tu_imposte_redditi 225 9
From 29 Dec 2023 art. 16 D.Lgs. 147/2015 and art. 5 cc. 2-bis–2-quater
DL 34/2019 stay repealed, but keep applying to those who moved their
registered residence by 31 Dec 2023 or, for sports work, signed the contract
by then. -/
def vecchioRegimeApplicabile (annoResidenzaAnagraficaOContrattoSportivo : Nat) : Bool :=
  annoResidenzaAnagraficaOContrattoSportivo ≤ 2023

/-- @fonte tu_imposte_redditi 225 10
For those moving their registered residence in 2024, three further periods
at 50 % if they became owners of a residential main home in Italy by
31 Dec 2023 «e, comunque, nei dodici mesi precedenti al trasferimento».
`mesiPrimaDelTrasferimento` = months between purchase and move. -/
def periodiUlteriori (annoTrasferimento : Nat) (acquistoEntro2023 : Bool) (mesiPrimaDelTrasferimento : Nat)
    (abitazionePrincipale : Bool) : Nat :=
  if annoTrasferimento = 2024 && acquistoEntro2023 && mesiPrimaDelTrasferimento ≤ 12 && abitazionePrincipale
  then 3 else 0

def percentualeUlteriori : Int := 50

end A225

/-! ## Art. 226 — Rientro di docenti e ricercatori -/
namespace A226

/-- @fonte tu_imposte_redditi 226 1
«e' escluso dalla formazione del reddito di lavoro dipendente o autonomo il
novanta per cento degli emolumenti» of graduate teachers and researchers, not
occasionally resident abroad, with at least two continuous years of
documented research or teaching abroad, who come to work in Italy and become
tax-resident. Returns the taxable 10 %. -/
def requisiti (titoloUniversitario residenteEsteroNonOccasionale : Bool) (anniRicercaEstero : Nat)
    (residenzaFiscaleItalia : Bool) : Bool :=
  titoloUniversitario && residenteEsteroNonOccasionale && anniRicercaEstero ≥ 2 && residenzaFiscaleItalia

def emolumentiImponibili (agevolato : Bool) (emolumenti : Euro) : Euro :=
  if agevolato then emolumenti - pct emolumenti 90 100 else emolumenti

/-- @fonte tu_imposte_redditi 226 2
The emoluments do not enter the IRAP net production value. -/
def rilevanteIRAP (agevolato : Bool) : Bool := !agevolato

/-- Facts for the duration (cc. 3–4). -/
structure Famiglia where
  /-- minor or dependent children, also in pre-adoptive foster care -/
  figli : Nat
  /-- became owner (directly or via spouse, partner, children) of a home in
  Italy after the move or in the twelve months before -/
  immobileResidenziale : Bool

/-- @fonte tu_imposte_redditi 226 3
From 1 Jan 2011, in the period the researcher becomes resident and «nei
cinque periodi d'imposta successivi», while residence lasts. -/
def periodiSuccessiviBase : Nat := 5

/-- @fonte tu_imposte_redditi 226 4
Seven following periods with one minor/dependent child or a residential
property; ten with at least two children; twelve with at least three. -/
def periodiSuccessivi (f : Famiglia) : Nat :=
  if f.figli ≥ 3 then 12
  else if f.figli ≥ 2 then 10
  else if f.figli ≥ 1 || f.immobileResidenziale then 7
  else periodiSuccessiviBase

def periodoAgevolato (f : Famiglia) (annoResidenza anno : Nat) (residenzaMantenuta : Bool) : Bool :=
  residenzaMantenuta && anno ≥ annoResidenza && anno ≤ annoResidenza + periodiSuccessivi f

theorem tre_figli : periodiSuccessivi ⟨3, false⟩ = 12 := by decide

/-- @fonte tu_imposte_redditi 226 5
Italian researchers not enrolled in AIRE, returned from the period after the
one in progress at 31 Dec 2019, qualify if resident elsewhere under a tax
treaty for the period of art. 16 c. 1 a) D.Lgs. 147/2015; for those returned
by 31 Dec 2019, the 2018 text applies to periods still open to assessment or
litigation; no refund of taxes paid spontaneously. -/
def accessoNonAIRE (residenzaEsteraPerConvenzione : Bool) : Bool := residenzaEsteraPerConvenzione

def rimborsoVersamentiSpontanei : Euro := 0

/-- @fonte tu_imposte_redditi 226 6
Cc. 3, 4, 5 apply to those moving residence from the period after the one in
progress at 1 May 2019. -/
def nuoveRegole (periodoTrasferimento : Nat) : Bool := periodoTrasferimento ≥ 2020

/-- Number of following periods actually granted: cc. 3–4 rules for moves
under c. 6, otherwise the five periods of the original regime. -/
def periodiSuccessiviPerTrasferimento (f : Famiglia) (periodoTrasferimento : Nat) : Nat :=
  if nuoveRegole periodoTrasferimento then periodiSuccessivi f else periodiSuccessiviBase

/-- Grounds for the c. 7 option. -/
inductive OpzioneC7 | a_figlioOImmobile | b_treFigliEImmobile
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 226 7
AIRE-enrolled or EU-citizen researchers already moved before 2020 and in the
regime at 31 Dec 2019 may opt for c. 4 by paying a) 10 % of the previous
period's facilitated income (one minor child or a home, bought also within
18 months of the option), b) 5 % (at least three minor children and a home).
Without the home within 18 months, the extra benefit is returned without
penalties. -/
def versamentoOpzione (o : OpzioneC7) (redditiAgevolatiAnnoPrecedente : Euro) : Euro :=
  match o with
  | .a_figlioOImmobile => pct redditiAgevolatiAnnoPrecedente 10 100
  | .b_treFigliEImmobile => pct redditiAgevolatiAnnoPrecedente 5 100

def restituzioneBeneficio (immobileRichiesto : Bool) (mesiDallOpzioneAllAcquisto : Option Nat) : Bool :=
  immobileRichiesto && match mesiDallOpzioneAllAcquisto with
    | some m => m > 18
    | none => true

/-- @fonte tu_imposte_redditi 226 9
Cc. 1-5 and art. 16 D.Lgs. 147/2015 apply within the de minimis regulations.
@parziale the de minimis ceilings are external and taken as input -/
def entroDeMinimis (aiutiTriennio massimaleDeMinimis : Euro) : Bool := aiutiTriennio ≤ massimaleDeMinimis

end A226

/-! ## Art. 227 — Mance -/
namespace A227

/-- @fonte tu_imposte_redditi 227 1
In hotels and food-and-drink businesses, tips handed to workers are
employment income and, «salva espressa rinuncia scritta», bear a substitute
tax «con l'aliquota del 5 per cento, entro il limite del 30 per cento del
reddito percepito nell'anno»; they are excluded from contributions and TFR.
Returns (tips in the substitute regime, substitute tax). -/
def sostitutiva (rinunciaScritta : Bool) (mance redditoAnnoPrestazioni : Euro) : Euro × Euro :=
  if rinunciaScritta then (0, 0) else
  let base := min mance (pct redditoAnnoPrestazioni 30 100)
  (base, pct base 5 100)

def imponibileContributivo (_mance : Euro) : Euro := 0

/-- @fonte tu_imposte_redditi 227 2
Income-based requirements for benefits also count the tips taxed under c. 1. -/
def redditoRilevante (altri manceSostitutiva : Euro) : Euro := altri + manceSostitutiva

/-- @fonte tu_imposte_redditi 227 3
«L'imposta sostitutiva … e' applicata dal sostituto d'imposta.» -/
def applicante : Applicante := .sostitutoImposta

/-- @fonte tu_imposte_redditi 227 4
Ordinary direct-tax rules for assessment, collection, penalties, litigation,
as far as compatible. -/
def disciplina : Disciplina := .imposteDirette

/-- @fonte tu_imposte_redditi 227 5
Only private sector, and for employment income «non superiore a euro
75.000». -/
def ambito (settorePrivato : Bool) (redditoLavoroDipendente : Euro) : Bool :=
  settorePrivato && redditoLavoroDipendente ≤ 7500000

end A227

/-! ## Art. 228 — Premi di produttivita' -/
namespace A228

/-- @fonte tu_imposte_redditi 228 1
«Salva espressa rinuncia scritta», productivity bonuses (measured under the
c. 8 decree) and profit-sharing bear a 10 % substitute tax up to 3,000 euro
gross; c. 10 sets 1 % up to 5,000 for 2026 and 2027.
Returns (amount in the regime, tax). -/
def limiteERate (anno : Nat) : Euro × Int :=
  if anno = 2026 || anno = 2027 then (500000, 1) else (300000, 10)

def sostitutiva (anno : Nat) (rinunciaScritta : Bool) (premio : Euro) : Euro × Euro :=
  if rinunciaScritta then (0, 0) else
  let (lim, al) := limiteERate anno
  let base := min premio lim
  (base, pct base al 100)

/-- @fonte tu_imposte_redditi 228 10
For bonuses paid in 2026 and 2027 the limit is 5,000 euro and the rate 1 %. -/
theorem premio2026 : sostitutiva 2026 false 600000 = (500000, 5000) := by decide

/-- @fonte tu_imposte_redditi 228 2
Compulsory maternity leave «e' computato» in determining productivity bonuses. -/
def periodoComputato (giorniLavorati giorniMaternitaObbligatoria : Nat) : Nat :=
  giorniLavorati + giorniMaternitaObbligatoria

/-- What the worker takes instead of the cash bonus (cc. 3–4). -/
inductive Sostituzione
  /-- welfare benefits under art. 53 c. 4 last period (and «comma 2») -/
  | welfare
  /-- benefits of art. 53 c. 6: taxed under their own rules -/
  | art53c6
  /-- c. 4 a): pension fund or PEPP contributions -/
  | previdenzaComplementare
  /-- c. 4 b): health-fund contributions -/
  | assistenzaSanitaria
  /-- c. 4 c): employee shares of art. 53 c. 2 l) -/
  | azioni
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 228 3
Benefits of c. 2 [sic] and art. 53 c. 4 last period taken instead of the
bonus are not employment income nor subject to the substitute tax; those of
art. 53 c. 6 are taxed under their rules and not subject to it.
Returns (enters employment income?, subject to substitute tax?). -/
def trattamento : Sostituzione → Bool × Bool
  | .art53c6 => (true, false)
  | _ => (false, false)

/-- @fonte tu_imposte_redditi 228 4 a
Pension-fund and PEPP contributions in place of the bonus are not income
even beyond the limits of art. 8 cc. 4, 6 D.Lgs. 252/2005, and are excluded
from the taxable part of the pension (art. 258 c. 4). -/
def previdenzaEsclusaDalleprestazioni (s : Sostituzione) : Bool := s == .previdenzaComplementare

/-- @fonte tu_imposte_redditi 228 4 b
Health-fund contributions of art. 53 c. 2 a) in place of the bonus are not
income even beyond the art. 53 limits. -/
def sanitariaOltreLimiti (s : Sostituzione) : Bool := s == .assistenzaSanitaria

/-- @fonte tu_imposte_redditi 228 4 c
Shares of art. 53 c. 2 l) in place of the bonus are not income even beyond
its limit and conditions; for art. 77 c. 7 their cost is their value when
received. -/
def costoAzioni (valoreAzioniRicevute : Euro) : Euro := valoreAzioniRicevute

/-- @fonte tu_imposte_redditi 228 5
Ordinary direct-tax rules for assessment, collection, penalties, litigation. -/
def disciplina : Disciplina := .imposteDirette

/-- @fonte tu_imposte_redditi 228 6
Private sector only, and employment income in the previous year «non
superiore … a euro 80.000»; if the withholding agent differs from the one
issuing last year's CU, the worker certifies that income in writing. -/
def ambito (settorePrivato : Bool) (redditoAnnoPrecedente : Euro) (stessoSostituto attestazione : Bool) : Bool :=
  settorePrivato && redditoAnnoPrecedente ≤ 8000000 && (stessoSostituto || attestazione)

/-- @fonte tu_imposte_redditi 228 7
The sums must be paid under company or territorial agreements of art. 51
D.Lgs. 81/2015 for any of cc. 1–9 to apply. -/
def contrattoQualificato (aziendaleOTerritorialeArt51 : Bool) : Bool := aziendaleOTerritorialeArt51

/-- Whether a payment enters the regime of cc. 1–9: productivity bonus
measurable under the c. 8 decree or profit-sharing (c. 1), paid under a
qualifying agreement (c. 7), private sector and income cap (c. 6). -/
def regimeApplicabile (premioMisurabileODM partecipazioneUtili aziendaleOTerritorialeArt51
    settorePrivato : Bool) (redditoAnnoPrecedente : Euro) (stessoSostituto attestazione : Bool) : Bool :=
  (premioMisurabileODM || partecipazioneUtili) && contrattoQualificato aziendaleOTerritorialeArt51 &&
  ambito settorePrivato redditoAnnoPrecedente stessoSostituto attestazione

/-- @fonte tu_imposte_redditi 228 8
A decree of the Labour and Economy Ministers sets the measurement criteria,
the implementing rules and the monitoring of the agreements.
@parziale pure delegation; the criteria are an input (`criteriDM` in c. 1) -/
def criteriDecreto (incrementoMisurabileSecondoDM : Bool) : Bool := incrementoMisurabileSecondoDM

/-- @fonte tu_imposte_redditi 228 9
With joint worker involvement, the employer's IVS contribution rate «e'
ridotta di venti punti percentuali» on up to 800 euro of the bonus, with no
worker contribution on it and a matching reduction of the pension rate.
Returns (employer rate on the quota, worker rate on the quota) given the
ordinary rates in percentage points. -/
def quotaAgevolata (coinvolgimentoParitetico : Bool) (premio : Euro) : Euro :=
  if coinvolgimentoParitetico then min premio 80000 else 0

def aliquoteSullaQuota (aliquotaDatore _aliquotaLavoratore : Int) : Int × Int :=
  (max 0 (aliquotaDatore - 20), 0)

end A228

/-! ## Art. 229 — Straordinari del personale sanitario -/
namespace A229

/-- @fonte tu_imposte_redditi 229 1
Overtime under art. 47 CCNL sanità 2019-2021 paid to nurses employed by
SSN bodies bears a 5 % substitute tax, applied by the withholding agent to
sums paid from 2025 (save art. 53 c. 1 second period). -/
def sostitutiva (infermiereSSN : Bool) (anno : Nat) (straordinario : Euro) : Euro :=
  if infermiereSSN && anno ≥ 2025 then pct straordinario 5 100 else 0

/-- @fonte tu_imposte_redditi 229 2
The 5 % also applies to overtime of nurses employed by accredited private
health and social-care facilities, RSAs and residential structures. -/
def ambitoPrivato (infermiereStrutturaPrivataAccreditata : Bool) : Bool := infermiereStrutturaPrivataAccreditata

/-- @fonte tu_imposte_redditi 229 3
C. 2 is applied by the withholding agent to sums paid from 2026. -/
def sostitutivaPrivati (infermiereStrutturaPrivataAccreditata : Bool) (anno : Nat) (straordinario : Euro) : Euro :=
  if infermiereStrutturaPrivataAccreditata && anno ≥ 2026 then pct straordinario 5 100 else 0

end A229

/-! ## Art. 230 — Pensioni monegasche -/
namespace A230

/-- @fonte tu_imposte_redditi 230 1
From 1 Jan 2023, pension and early-retirement benefits from Monaco's
schemes, accrued also on contributions taxed at source there, received by
Italian residents without an Italian intermediary, bear a substitute tax
«con l'aliquota del 5 per cento». -/
def sostitutiva (anno : Nat) (residente senzaIntermediarioItaliano : Bool) (somme : Euro) : Option Euro :=
  if anno ≥ 2023 && residente && senzaIntermediarioItaliano then some (pct somme 5 100) else none

end A230

/-! ## Art. 231 — Lezioni private dei docenti -/
namespace A231

/-- @fonte tu_imposte_redditi 231 1
From 1 Jan 2019, fees for private lessons by tenured school teachers bear a
15 % substitute tax, unless the teacher opts for ordinary IRPEF. -/
def sostitutiva (anno : Nat) (docenteTitolare opzioneOrdinaria : Bool) (compensi : Euro) : Option Euro :=
  if anno ≥ 2019 && docenteTitolare && !opzioneOrdinaria then some (pct compensi 15 100) else none

/-- @fonte tu_imposte_redditi 231 2
Paid by the IRPEF deadline; income-tax rules for liquidation, assessment,
collection, refunds, penalties, interest and litigation. -/
def termine : Termine := .comeIRPEF
def disciplina : Disciplina := .imposteSuiRedditi

end A231

end LeanLeggi.Codice.ImposteRedditi.ParteC
