import LeanLeggi.Sistema.Irpef
/-!
# Theorems about IRPEF as a function of income

All statements are about the model in `Irpef.lean` (whole-year taxpayer,
single, one kind of income, amounts in cents, 2027 rules).
-/
namespace LeanLeggi.Irpef
set_option linter.unusedSimpArgs false

/-! ## 1. The rate schedule alone is monotone and continuous -/

/-- Art. 11 alone: earning more never lowers the gross tax. -/
theorem lorda_monotona (a b : Int) (h0 : 0 ≤ a) (h : a ≤ b) : lordaX100 a ≤ lordaX100 b := by
  unfold lordaX100; split <;> split <;> (try split) <;> (try split) <;> omega

/-! ## 2. No-tax area: where the detrazione absorbs the whole gross tax -/

/-- Employees pay no IRPEF exactly up to 8,500 euro. -/
theorem no_tax_area_dip (r : Int) (h0 : 0 ≤ r) :
    lordaX100 r ≤ (detrDip r + maggDip r + ulteriore r) * 100 ↔ r ≤ 850000 := by
  unfold lordaX100 detrDip maggDip ulteriore rapp4; repeat' split
  all_goals omega

/-- Pensioners: the same 8,500 euro. -/
theorem no_tax_area_pens (r : Int) (h0 : 0 ≤ r) :
    lordaX100 r ≤ (detrPens r + maggPens r) * 100 ↔ r ≤ 850000 := by
  unfold lordaX100 detrPens maggPens rapp4; repeat' split
  all_goals omega

/-- Self-employed and other incomes: only 5,500 euro. -/
theorem no_tax_area_aut (r : Int) (h0 : 0 ≤ r) :
    lordaX100 r ≤ (detrAut r + maggAut r) * 100 ↔ r ≤ 550000 := by
  unfold lordaX100 detrAut maggAut rapp4; repeat' split
  all_goals omega

/-! ## 3. Continuity of the detrazioni

The pension and self-employment detrazioni are continuous where their
formulas change. The employee detrazione is not: at 15,000 euro it jumps
from 1,955 to 3,100 euro. The jump is meant to offset the loss of the
trattamento integrativo (1,200 euro) above 15,000, but the two amounts no
longer match since the 2024 increase from 1,880 to 1,955. -/

theorem pens_continua_8500 : detrPens 850000 - detrPens 850001 ≤ 13 := by decide
theorem aut_continua_5500 : detrAut 550000 - detrAut 550001 ≤ 8 := by decide
theorem dip_salta_15000 : detrDip 1500001 - detrDip 1500000 = 114488 := by decide

/-! ## 4. The trattamento integrativo is out of reach above 15,000 euro

Above 15,000 euro, D.L. 3/2020 art. 1 c. 1 grants it only if the detrazioni
exceed the gross tax. For a worker with no family dependants and no
mortgage or renovation credits that is impossible: -/

theorem ti_irraggiungibile (r : Int) (h1 : 1500000 < r) (h2 : r ≤ 2800000) :
    detrDip r < lorda r := by
  unfold detrDip lorda lordaX100 rapp4
  simp (disch := omega) only [if_pos, if_neg]; omega

theorem ti_zero_sopra_15000 (r : Int) (h1 : 1500000 < r) (h2 : r ≤ 2800000) :
    trattIntegrativo r = 0 := by
  have := ti_irraggiungibile r h1 h2
  unfold trattIntegrativo; simp (disch := omega) only [if_pos, if_neg]
  split <;> omega

/-- …while below 8,173.92 euro it is lost for the opposite reason (the gross
tax is too small). One cent more of income at that point brings 1,200 euro. -/
theorem ti_scatto_8174 : dispDip 817392 - dispDip 817391 = 120001 := by decide

/-! ## 5. Cliffs: one cent more of income, less money in hand -/

theorem cliff_dip_8500 : dispDip 850000 - dispDip 850001 = 15299 := by decide
theorem cliff_dip_15000 : dispDip 1500000 - dispDip 1500001 = 13011 := by decide
theorem cliff_dip_35000 : dispDip 3500000 - dispDip 3500001 = 6500 := by decide
theorem cliff_pens_29000 : dispPens 2900000 - dispPens 2900001 = 4999 := by decide
theorem cliff_aut_17000 : dispAut 1700000 - dispAut 1700001 = 4999 := by decide

set_option maxHeartbeats 0 in
/-- These are the only cliffs above 1 euro for employees, at any income. -/
theorem cliff_dip_soli (r : Int) (h0 : 0 ≤ r) (h : dispDip (r+1) + 100 < dispDip r) :
    r = 850000 ∨ r = 1500000 ∨ r = 3500000 := by
  have cases : r < 817391 ∨ r = 817391 ∨ (817391 < r ∧ r < 850000) ∨ r = 850000 ∨ (850000 < r ∧ r < 1500000) ∨ r = 1500000 ∨
    (1500000 < r ∧ r < 2000000) ∨ r = 2000000 ∨ (2000000 < r ∧ r < 2500000) ∨ r = 2500000 ∨
    (2500000 < r ∧ r < 2800000) ∨ r = 2800000 ∨ (2800000 < r ∧ r < 3200000) ∨ r = 3200000 ∨
    (3200000 < r ∧ r < 3500000) ∨ r = 3500000 ∨ (3500000 < r ∧ r < 4000000) ∨ r = 4000000 ∨
    (4000000 < r ∧ r < 5000000) ∨ r = 5000000 ∨ 5000000 < r := by omega
  unfold dispDip nettaDip netta trattIntegrativo sommaEsente lorda lordaX100 detrDip maggDip ulteriore rapp4 at h
  rcases cases with c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c|c <;>
  first
  | (subst c; revert h; decide)
  | (simp (disch := omega) only [if_pos, if_neg] at h; omega)

set_option maxHeartbeats 0 in
/-- Pensioners: the only cliff above 1 euro is at 29,000. -/
theorem cliff_pens_solo (r : Int) (h0 : 0 ≤ r) (h : dispPens (r+1) + 100 < dispPens r) :
    r = 2900000 := by
  unfold dispPens nettaPens netta lorda lordaX100 detrPens maggPens rapp4 at h
  repeat' split at h
  all_goals omega

set_option maxHeartbeats 0 in
/-- Self-employed: the only cliff above 1 euro is at 17,000. -/
theorem cliff_aut_solo (r : Int) (h0 : 0 ≤ r) (h : dispAut (r+1) + 100 < dispAut r) :
    r = 1700000 := by
  unfold dispAut nettaAut netta lorda lordaX100 detrAut maggAut rapp4 at h
  repeat' split at h
  all_goals omega

/-! ## 6. How far each cliff reaches

An employee earning anything between 8,500.01 and 8,685.89 euro ends up
with less than one earning exactly 8,500. For the other two cliffs the
theorems cover 150 and 100 euro; an exhaustive scan of every cent
(`scripts/scan_irpef.py`) gives the full widths, 179.01 and 142.03 euro. -/

theorem zona_dominata_8500 (r : Int) (h1 : 850000 < r) (h2 : r < 868590) :
    dispDip r < dispDip 850000 := by
  have e : dispDip 850000 = 1030350 := by decide
  rw [e]; unfold dispDip nettaDip netta trattIntegrativo sommaEsente lorda lordaX100 detrDip maggDip ulteriore rapp4
  simp (disch := omega) only [if_pos, if_neg]; omega

theorem zona_dominata_15000 (r : Int) (h1 : 1500000 < r) (h2 : r < 1515000) :
    dispDip r < dispDip 1500000 := by
  have e : dispDip 1500000 = 1550000 := by decide
  rw [e]; unfold dispDip nettaDip netta trattIntegrativo sommaEsente lorda lordaX100 detrDip maggDip ulteriore rapp4
  simp (disch := omega) only [if_pos, if_neg]; omega

theorem zona_dominata_35000 (r : Int) (h1 : 3500000 < r) (h2 : r < 3510000) :
    dispDip r < dispDip 3500000 := by
  have e : dispDip 3500000 = 2824223 := by decide
  rw [e]; unfold dispDip nettaDip netta trattIntegrativo sommaEsente lorda lordaX100 detrDip maggDip ulteriore rapp4
  simp (disch := omega) only [if_pos, if_neg]; omega

/-! ## 7. Micro-cliffs from the four-decimal rule

TU art. 13 c. 8 truncates the ratios to four decimals, so between 15,000
and 28,000 euro the employee detrazione falls in steps of 0.119 euro every
1.30 euro of income. At each step one more cent of income costs about 12
cents of disposable income. -/

theorem micro_cliff : dispDip 1500131 + 12 = dispDip 1500130 := by decide

/-! ## 8. The marginal rate is not progressive

Between 32,000 and 40,000 euro an employee loses the ulteriore detrazione
(1,000 euro over 8,000) and part of the art. 13 detrazione on top of the 33%
rate: 4,399.48 euro of tax on 8,000 euro of extra income, about 55%. Above
50,000 euro the same 8,000 euro cost 43%. -/

theorem marginale_32_40 : nettaDip 4000000 - nettaDip 3200000 = 439948 := by decide
theorem marginale_52_60 : nettaDip 6000000 - nettaDip 5200000 = 344000 := by decide
theorem medio_supera_alto :
    nettaDip 4000000 - nettaDip 3200000 > nettaDip 6000000 - nettaDip 5200000 := by decide

/-! ## 9. Same income, different tax -/

/-- At 20,000 euro: employee 1,957.80, pensioner 3,385.20, self-employed
3,828.05 (before the employee's tax-free sum of 960 euro). -/
theorem orizzontale_20000 :
    nettaDip 2000000 = 195780 ∧ nettaPens 2000000 = 338520 ∧ nettaAut 2000000 = 382805 := by decide

end LeanLeggi.Irpef
