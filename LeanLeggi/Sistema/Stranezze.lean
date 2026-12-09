import LeanLeggi.Sistema.Irpef
/-!
# Weird conditions: rules that cover nobody, everybody, or the wrong people

Each section quotes the provision (Normattiva, vigenza 9 December 2026).
-/
namespace LeanLeggi.Stranezze
open LeanLeggi.Irpef
set_option linter.unusedSimpArgs false

/-! ## 1. A town of exactly 15,000 inhabitants has no cap

L. 83/2023 (frontier workers, Italy–Switzerland tax agreement), art. 10 c. 5,
as amended by L. 207/2024 art. 1 c. 101: the ratio of frontier workers to
population used to share out the funds «non puo' eccedere la quota del 4 per
cento per i comuni con popolazione superiore a 15.000 abitanti e del 3 per
cento per i comuni con popolazione inferiore a 15.000 abitanti». -/

/-- The cap in percent, or `none` when the text sets none. -/
def tettoFrontalieri (popolazione : Nat) : Option Nat :=
  if popolazione > 15000 then some 4
  else if popolazione < 15000 then some 3
  else none

theorem tetto_buco : tettoFrontalieri 15000 = none := by decide
theorem tetto_solo_buco (p : Nat) : tettoFrontalieri p = none ↔ p = 15000 := by
  unfold tettoFrontalieri; split <;> (try split) <;> simp <;> omega

/-! ## 2. A provision that can never change the result

TU imposte sui redditi art. 11 c. 2 (TUIR art. 11 c. 2): «Se alla formazione
del reddito complessivo concorrono soltanto redditi di pensione non superiori
a euro 7.500, goduti per l'intero anno, redditi di terreni per un importo non
superiore a euro 185,92 e il reddito dell'unita' immobiliare adibita ad
abitazione principale …, l'imposta non e' dovuta.»

Since the pension detrazione was raised to 1,955 euro (art. 13 c. 3), every
such taxpayer already owes nothing: the income covered is at most 7,685.92
euro, inside the 8,500-euro no-tax area. (The main home is excluded from the
income used for the detrazione by art. 13 c. 9, and land income gets no
detrazione of its own but is under the 8,500 total.) -/

theorem art11c2_superfluo (r : Int) (h0 : 0 ≤ r) (h : r ≤ 750000 + 18592) :
    lordaX100 r ≤ detrPens r * 100 := by
  unfold lordaX100 detrPens; simp (disch := omega) only [if_pos]; omega

/-! ## 3. The "incapienza" test no longer tests incapienza

D.L. 3/2020 art. 1 c. 1 grants the 1,200-euro trattamento integrativo when
«l'imposta lorda … sia di importo superiore a quello della detrazione
spettante ai sensi dell'articolo 13, comma 1 …, ((diminuita dell'importo di
75 euro …))». The test was meant to exclude workers who owe no tax: in 2022
the detrazione was 1,880 euro and the test started exactly where tax became
positive (8,173.91 euro). L. 207/2024 raised the detrazione to 1,955 and
subtracted 75 in the test, so the test still starts at 8,173.92 while tax now
starts at 8,500. In between, workers who owe no IRPEF at all receive it. -/

theorem incapienti_con_ti (r : Int) (h1 : 817391 < r) (h2 : r ≤ 850000) :
    nettaDip r = 0 ∧ trattIntegrativo r = 120000 := by
  have l : lordaX100 r = r * 23 := by unfold lordaX100; rw [if_pos (by omega)]
  have d : detrDip r = 195500 := by unfold detrDip; rw [if_pos (by omega)]
  have m : maggDip r = 0 := by unfold maggDip; rw [if_neg (by omega)]
  have u : ulteriore r = 0 := by unfold ulteriore; rw [if_neg (by omega), if_neg (by omega)]
  unfold nettaDip netta trattIntegrativo lorda
  rw [l, d, m, u, if_pos (by omega), if_pos (by omega)]
  omega

/-! ## 4. Special rules that contradict the formula they qualify

TU art. 12 c. 5: «Se i rapporti di cui al comma 1, lettera a), numeri 1) e 3),
sono uguali a zero, la detrazione non compete.» The ratio of number 1) is
income / 15,000, which is zero only at zero income, where the formula
gives the full 800 euro: the special rule contradicts the formula, but only
where there is no tax to reduce. The companion rule «Se il rapporto di cui
al comma 1, lettera a), numero 1), e' uguale a uno, la detrazione compete
nella misura di euro 690» only repeats what the formula already gives. -/

/-- Spouse detrazione by the formula of art. 12 c. 1 a), without c. 5. -/
def coniugeFormula (r : Int) : Int :=
  if r ≤ 1500000 then 80000 - 11000 * rapp4 r 1500000 / 10000
  else if r ≤ 4000000 then 69000
  else if r ≤ 8000000 then 69000 * rapp4 (8000000 - r) 4000000 / 10000
  else 0

theorem c5_contraddice_formula : coniugeFormula 0 = 80000 := by decide
theorem c5_ripete_formula : coniugeFormula 1500000 = 69000 := by decide
theorem c5_irrilevante : lorda 0 = 0 := by decide

/-! ## 5. The spouse bonus is a tent

TU art. 12 c. 1 b) adds to the spouse detrazione 10, 20, 30, 20, 10 euro on
the bands 29,000–29,200, –34,700, –35,000, –35,100, –35,200. Up and then down:
three more one-cent cliffs of 10 euro each. At 35,000 the bonus falls by 10
on the same cent where the employee bonus of art. 13 c. 2 (65 euro) ends, so
a single-earner couple loses 75 euro there. -/

def bonusConiuge (r : Int) : Int :=
  if 2900000 < r ∧ r ≤ 2920000 then 1000
  else if 2920000 < r ∧ r ≤ 3470000 then 2000
  else if 3470000 < r ∧ r ≤ 3500000 then 3000
  else if 3500000 < r ∧ r ≤ 3510000 then 2000
  else if 3510000 < r ∧ r ≤ 3520000 then 1000
  else 0

/-- Disposable income of an employee with a dependent spouse. -/
def dispDipConiuge (r : Int) : Int :=
  r - netta (lorda r) (detrDip r + maggDip r + ulteriore r + coniugeFormula r + bonusConiuge r)
    + trattIntegrativo r + sommaEsente r

theorem coppia_cliff_35000 : dispDipConiuge 3500000 - dispDipConiuge 3500001 = 7500 := by decide
theorem coppia_cliff_35100 : dispDipConiuge 3510000 - dispDipConiuge 3510001 = 1000 := by decide
theorem coppia_cliff_35200 : dispDipConiuge 3520000 - dispDipConiuge 3520001 = 1000 := by decide

end LeanLeggi.Stranezze
