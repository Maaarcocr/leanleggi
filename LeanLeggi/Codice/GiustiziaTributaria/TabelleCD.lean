import LeanLeggi.Codice.GiustiziaTributaria.Art024_044
/-!
# TU giustizia tributaria (D.Lgs. 175/2024), tabelle C e D

* Tabella C (art. 17 cc. 5 e 6 lett. c), ex tabella F D.Lgs. 545/1992) —
  «Punteggio dei servizi prestati nelle corti di giustizia tributaria … per
  anno o frazione di anno superiore a sei mesi».
* Tabella D (art. 20 c. 2, ex tabella F-bis) — «Importi degli stipendi
  rivalutati con decorrenza 1° gennaio 2024».

Scores are kept in thousandths of a point (0,50 = 500), so that the
coefficient 1,25 of the last note stays exact.

Wired to: art. 17 c. 6 lett. c) (`sceltaIncarico`, see
`sceltaIncaricoTabellaC`), art. 20 c. 2 (`stipendio`, see
`stipendioTabellaD`), art. 34 c. 1-bis (`trattamentoCPGT`, see
`trattamentoCPGTTabellaD`).
-/
namespace LeanLeggi.Codice.GiustiziaTributaria.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.GiustiziaTributaria

/-! ## Tabella C — punteggi -/

/-- The four groups of bodies of tabella C, in the order of the table. -/
inductive OrganoTabellaC
  /-- «Commissione tributaria di I grado» -/
  | commissioneIGrado
  /-- «Commissione tributaria di II grado» -/
  | commissioneIIGrado
  /-- «Commissione tributaria provinciale e di I grado di Trento e di Bolzano
  (dopo il 1° aprile 1996) /Corte di giustizia tributaria di primo grado» -/
  | provincialePrimoGrado
  /-- «Commissione tributaria regionale e di II grado di Trento e Bolzano (dopo
  il 1° aprile 1996), nonche' commissione tributaria centrale /Corte di
  giustizia tributaria di secondo grado» -/
  | regionaleSecondoGrado
  deriving DecidableEq, Repr

/-- The four functions scored by tabella C. -/
inductive FunzioneTabellaC
  | giudice | vicePresidenteSezione | presidenteSezione
  /-- «Presidente di commissione» (/«corte» for the last two groups) -/
  | presidente
  deriving DecidableEq, Repr

/-- Tabella C: points per year of service, in thousandths.
@fonte tu_giustizia_trib tab.C 1.giudice
@fonte tu_giustizia_trib tab.C 1.vicepresidente_sezione
@fonte tu_giustizia_trib tab.C 1.presidente_sezione
@fonte tu_giustizia_trib tab.C 1.presidente
@fonte tu_giustizia_trib tab.C 2.giudice
@fonte tu_giustizia_trib tab.C 2.vicepresidente_sezione
@fonte tu_giustizia_trib tab.C 2.presidente_sezione
@fonte tu_giustizia_trib tab.C 2.presidente
@fonte tu_giustizia_trib tab.C 3.giudice
@fonte tu_giustizia_trib tab.C 3.vicepresidente_sezione
@fonte tu_giustizia_trib tab.C 3.presidente_sezione
@fonte tu_giustizia_trib tab.C 3.presidente
@fonte tu_giustizia_trib tab.C 4.giudice
@fonte tu_giustizia_trib tab.C 4.vicepresidente_sezione
@fonte tu_giustizia_trib tab.C 4.presidente_sezione
@fonte tu_giustizia_trib tab.C 4.presidente
«Commissione tributaria di I grado: Giudice 0,50; Vice presidente di sezione
1; Presidente di sezione 1,50; Presidente di commissione 2» … «Corte di
giustizia tributaria di secondo grado: Giudice 2; Vice presidente di sezione
2,50; Presidente di sezione 3; Presidente di commissione/corte 4». -/
def punteggioAnnuo : OrganoTabellaC → FunzioneTabellaC → Nat
  | .commissioneIGrado, .giudice => 500
  | .commissioneIGrado, .vicePresidenteSezione => 1000
  | .commissioneIGrado, .presidenteSezione => 1500
  | .commissioneIGrado, .presidente => 2000
  | .commissioneIIGrado, .giudice => 1000
  | .commissioneIIGrado, .vicePresidenteSezione => 1500
  | .commissioneIIGrado, .presidenteSezione => 2000
  | .commissioneIIGrado, .presidente => 2500
  | .provincialePrimoGrado, .giudice => 1500
  | .provincialePrimoGrado, .vicePresidenteSezione => 2000
  | .provincialePrimoGrado, .presidenteSezione => 2500
  | .provincialePrimoGrado, .presidente => 3500
  | .regionaleSecondoGrado, .giudice => 2000
  | .regionaleSecondoGrado, .vicePresidenteSezione => 2500
  | .regionaleSecondoGrado, .presidenteSezione => 3000
  | .regionaleSecondoGrado, .presidente => 4000

/-- A period of service in one function: whole years, then the remaining
months and days. -/
structure PeriodoServizio where
  anni : Nat
  mesi : Nat := 0
  giorni : Nat := 0
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib tab.C periodo
Scores are «per anno o frazione di anno superiore a sei mesi»: whole years
count, and a remaining fraction counts as one more year only when it exceeds
six months. -/
def anniComputabili (p : PeriodoServizio) : Nat :=
  p.anni + (if p.mesi > 6 || (p.mesi == 6 && p.giorni > 0) then 1 else 0)

/-- A service scored by tabella C. -/
structure ServizioTabellaC where
  organo : OrganoTabellaC
  funzione : FunzioneTabellaC
  periodo : PeriodoServizio
  /-- the service is as member of the Consiglio di presidenza -/
  consiglioPresidenza : Bool := false
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib tab.C nota.consiglio_presidenza
«E' equiparata, al servizio di presidente di corte di giustizia tributaria di
secondo grado o di presidente di commissione tributaria regionale …,
l'attivita' prestata dai giudici tributari quali componenti del Consiglio di
presidenza della giustizia tributaria.» The note speaks of «giudici
tributari»: for a magistrato tributario the activity is scored as entered. -/
def servizioEquiparato (s : ServizioTabellaC) (giudiceTributario : Bool) : ServizioTabellaC :=
  if s.consiglioPresidenza && giudiceTributario then
    { s with organo := .regionaleSecondoGrado, funzione := .presidente }
  else s

/-- Points of one service, before the coefficient. -/
def punteggioServizio (s : ServizioTabellaC) : Nat :=
  punteggioAnnuo s.organo s.funzione * anniComputabili s.periodo

/-- @fonte tu_giustizia_trib tab.C nota.coefficiente
«Per i magistrati tributari facenti parte della giurisdizione tributaria di
cui all'articolo 2, i punteggi di cui alla presente tabella sono
moltiplicati per il coefficiente 1.25.» (Thousandths: × 5/4, exact since
every entry is a multiple of 500.) -/
def coefficienteMagistrato (magistratoTributario : Bool) (p : Nat) : Nat :=
  if magistratoTributario then p * 5 / 4 else p

/-- @fonte tu_giustizia_trib 17 5
Total tabella C score of a member, in thousandths: the sum over his
services, with the CPGT equivalence for giudici tributari and the 1,25
coefficient for magistrati tributari. -/
def punteggioTabellaC (c : Componente) (servizi : List ServizioTabellaC) : Nat :=
  let giudice := c == .giudiceTributario
  coefficienteMagistrato (c == .magistratoTributario)
    ((servizi.map (fun s => punteggioServizio (servizioEquiparato s giudice))).foldl (· + ·) 0)

/-- @fonte tu_giustizia_trib 17 6 c
Art. 17 c. 6 c) with tabella C supplied: the candidates' scores are computed
from their services, then the existing choice rule (`sceltaIncarico`: best
score, ties to the elder, demerit excluded) applies. -/
def sceltaIncaricoTabellaC
    (cs : List (String × Componente × List ServizioTabellaC × Giorno × Bool)) : Option String :=
  sceltaIncarico (cs.map fun (nome, comp, servizi, nascita, demerito) =>
    { nome, punteggioTabellaC := punteggioTabellaC comp servizi, nascita, demerito })

/-- Seven years as giudice of a first-degree court: 7 × 1,50 = 10,5 points. -/
theorem giudice_primo_7_anni :
    punteggioTabellaC .giudiceTributario
      [{ organo := .provincialePrimoGrado, funzione := .giudice, periodo := ⟨7, 0, 0⟩ }] = 10500 := by decide

/-- Six months and one day count as a year; exactly six months do not. -/
theorem frazione_sei_mesi :
    anniComputabili ⟨2, 6, 1⟩ = 3 ∧ anniComputabili ⟨2, 6, 0⟩ = 2 := by decide

/-- A magistrato tributario: 4 years as giudice of a second-degree court,
4 × 2 × 1,25 = 10 points. -/
theorem magistrato_coefficiente :
    punteggioTabellaC .magistratoTributario
      [{ organo := .regionaleSecondoGrado, funzione := .giudice, periodo := ⟨4, 0, 0⟩ }] = 10000 := by decide

/-- Two years in the Consiglio di presidenza score as president of a
second-degree court (2 × 4). -/
theorem cpgt_equiparato :
    punteggioTabellaC .giudiceTributario
      [{ organo := .provincialePrimoGrado, funzione := .giudice, periodo := ⟨2, 0, 0⟩,
         consiglioPresidenza := true }] = 8000 := by decide

theorem scelta_tabellaC :
    sceltaIncaricoTabellaC
      [("A", .giudiceTributario, [{ organo := .provincialePrimoGrado, funzione := .giudice, periodo := ⟨5, 0, 0⟩ }], 100, false),
       ("B", .giudiceTributario, [{ organo := .regionaleSecondoGrado, funzione := .giudice, periodo := ⟨4, 0, 0⟩ }], 200, false)]
      = some "B" := by decide

/-! ## Tabella D — stipendi -/

/-- The five steps of tabella D, «Magistratura tributaria - Qualifica». -/
inductive QualificaTabellaD
  | fino4Anni | dopo4Anni | dopo13Anni | dopo20Anni | dopo28Anni
  deriving DecidableEq, Repr

/-- Step reached after `anni` whole years from appointment: «fino al quarto
anno dalla nomina» up to four completed years, then «dopo quattro / tredici
/ venti / ventotto anni dalla nomina». -/
def qualificaTabellaD (anni : Nat) : QualificaTabellaD :=
  if anni ≥ 28 then .dopo28Anni
  else if anni ≥ 20 then .dopo20Anni
  else if anni ≥ 13 then .dopo13Anni
  else if anni ≥ 4 then .dopo4Anni
  else .fino4Anni

/-- Tabella D: «Stipendio annuo lordo», from 1 January 2024.
@fonte tu_giustizia_trib tab.D 28anni
@fonte tu_giustizia_trib tab.D 20anni
@fonte tu_giustizia_trib tab.D 13anni
@fonte tu_giustizia_trib tab.D 4anni
@fonte tu_giustizia_trib tab.D fino4anni
«Magistrato tributario dopo ventotto anni dalla nomina 86.863,42; … dopo
venti anni … 74.113,33; … dopo tredici anni … 66.020,70; … dopo quattro anni
… 57.928,07; … fino al quarto anno dalla nomina 41.739,33». -/
def stipendioQualifica : QualificaTabellaD → Euro
  | .dopo28Anni => 8686342
  | .dopo20Anni => 7411333
  | .dopo13Anni => 6602070
  | .dopo4Anni => 5792807
  | .fino4Anni => 4173933

/-- Tabella D as a function of the years since appointment. -/
def stipendioTabellaD (anni : Nat) : Euro := stipendioQualifica (qualificaTabellaD anni)

/-- @fonte tu_giustizia_trib 20 2
Art. 20 c. 2 with tabella D supplied: salary by seniority, plus the
indennità integrativa speciale. -/
def stipendioArt20 (anniServizio : Nat) (indennitaIntegrativa : Euro) : Euro :=
  stipendio stipendioTabellaD anniServizio indennitaIntegrativa

/-- @fonte tu_giustizia_trib 34 1-bis
Art. 34 c. 1-bis with tabella D supplied: members elected by Parliament get
«lo stipendio del magistrato tributario dopo ventotto anni dalla nomina,
individuato nella tabella D», +50 % for the president. -/
def trattamentoCPGTTabellaD : MembroCPGT → Euro := trattamentoCPGT (stipendioQualifica .dopo28Anni)

theorem stipendio_10_anni : stipendioArt20 10 0 = 5792807 := by decide
theorem stipendio_primo_anno : stipendioTabellaD 0 = 4173933 := by decide
theorem stipendio_30_anni : stipendioTabellaD 30 = 8686342 := by decide
/-- The president of the CPGT elected by Parliament: 86.863,42 × 1,5 = 130.295,13. -/
theorem cpgt_presidente : trattamentoCPGTTabellaD (.elettoDalParlamento true) = 13029513 := by decide

/-- Tabella D increases with seniority. -/
theorem tabellaD_crescente :
    stipendioQualifica .fino4Anni < stipendioQualifica .dopo4Anni ∧
    stipendioQualifica .dopo4Anni < stipendioQualifica .dopo13Anni ∧
    stipendioQualifica .dopo13Anni < stipendioQualifica .dopo20Anni ∧
    stipendioQualifica .dopo20Anni < stipendioQualifica .dopo28Anni := by decide

end LeanLeggi.Codice.GiustiziaTributaria.Allegati
