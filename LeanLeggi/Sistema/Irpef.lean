/-!
# IRPEF as a function of income (rules applicable from 1 January 2027)

Amounts are in euro cents (`Int`). The taxpayer is a resident, works or
draws a pension for the whole year, has only that one kind of income, no
dependants and no other deductions or tax credits.

Sources (Normattiva, vigenza 9 December 2026):
* D.Lgs. 117/2026 (TU imposte sui redditi), art. 11, comma 1 (rates) and
  art. 13, commi 1-5, 7, 8, 10 (detrazioni);
* D.L. 3/2020, art. 1, comma 1 (trattamento integrativo);
* L. 207/2024, art. 1, comma 4 (somma esente for employees up to 20,000 euro).

The TU restates TUIR artt. 11 and 13 and L. 207/2024 art. 1 c. 6 with the same
figures. Ratios are truncated to four decimals as TU art. 13 c. 8 requires.
-/
namespace LeanLeggi.Irpef

/-- Gross tax ×100 (hundredths of a cent), exact. TU art. 11 c. 1:
23% up to 28,000; 33% up to 50,000; 43% above. -/
def lordaX100 (r : Int) : Int :=
  if r ≤ 2800000 then r * 23
  else if r ≤ 5000000 then 2800000 * 23 + (r - 2800000) * 33
  else 2800000 * 23 + 2200000 * 33 + (r - 5000000) * 43

/-- Gross tax in cents (truncated). -/
def lorda (r : Int) : Int := lordaX100 r / 100

/-- A ratio truncated to its first four decimals, as an integer ×10,000
(TU art. 13 c. 8). -/
def rapp4 (n d : Int) : Int := n * 10000 / d

/-- TU art. 13 c. 1: employees. -/
def detrDip (r : Int) : Int :=
  if r ≤ 1500000 then 195500
  else if r ≤ 2800000 then 191000 + 119000 * rapp4 (2800000 - r) 1300000 / 10000
  else if r ≤ 5000000 then 191000 * rapp4 (5000000 - r) 2200000 / 10000
  else 0

/-- TU art. 13 c. 2: +65 euro between 25,000 and 35,000. -/
def maggDip (r : Int) : Int := if 2500000 < r ∧ r ≤ 3500000 then 6500 else 0

/-- TU art. 13 c. 10 (from L. 207/2024 art. 1 c. 6): ulteriore detrazione. -/
def ulteriore (r : Int) : Int :=
  if 2000000 < r ∧ r ≤ 3200000 then 100000
  else if 3200000 < r ∧ r ≤ 4000000 then 100000 * (4000000 - r) / 800000
  else 0

/-- TU art. 13 c. 3: pensions. -/
def detrPens (r : Int) : Int :=
  if r ≤ 850000 then 195500
  else if r ≤ 2800000 then 70000 + 125500 * rapp4 (2800000 - r) 1950000 / 10000
  else if r ≤ 5000000 then 70000 * rapp4 (5000000 - r) 2200000 / 10000
  else 0

/-- TU art. 13 c. 4: +50 euro between 25,000 and 29,000. -/
def maggPens (r : Int) : Int := if 2500000 < r ∧ r ≤ 2900000 then 5000 else 0

/-- TU art. 13 c. 5: self-employed and other incomes. -/
def detrAut (r : Int) : Int :=
  if r ≤ 550000 then 126500
  else if r ≤ 2800000 then 50000 + 76500 * rapp4 (2800000 - r) 2250000 / 10000
  else if r ≤ 5000000 then 50000 * rapp4 (5000000 - r) 2200000 / 10000
  else 0

/-- TU art. 13 c. 7: +50 euro between 11,000 and 17,000. -/
def maggAut (r : Int) : Int := if 1100000 < r ∧ r ≤ 1700000 then 5000 else 0

/-- Net tax: detrazioni count only up to the gross tax (TU art. 11 c. 4). -/
def netta (lordo detr : Int) : Int := max 0 (lordo - detr)

def nettaDip (r : Int) : Int := netta (lorda r) (detrDip r + maggDip r + ulteriore r)
def nettaPens (r : Int) : Int := netta (lorda r) (detrPens r + maggPens r)
def nettaAut (r : Int) : Int := netta (lorda r) (detrAut r + maggAut r)

/-- D.L. 3/2020 art. 1 c. 1 (trattamento integrativo), for a taxpayer whose
only detrazione is art. 13 c. 1. First condition: gross tax above the
detrazione less 75 euro. Up to 15,000: 1,200 euro. From 15,000 to 28,000:
the excess of the detrazioni over the gross tax, at most 1,200 euro. -/
def trattIntegrativo (r : Int) : Int :=
  if lordaX100 r > (detrDip r - 7500) * 100 then
    if r ≤ 1500000 then 120000
    else if r ≤ 2800000 then min 120000 (max 0 (detrDip r - lorda r))
    else 0
  else 0

/-- L. 207/2024 art. 1 c. 4: tax-free sum for employees with income up to
20,000 euro: 7.1%, 5.3% or 4.8% of employment income. -/
def sommaEsente (r : Int) : Int :=
  if r ≤ 850000 then r * 71 / 1000
  else if r ≤ 1500000 then r * 53 / 1000
  else if r ≤ 2000000 then r * 48 / 1000
  else 0

/-- Disposable income of an employee: income, less net tax, plus the two
cash benefits. -/
def dispDip (r : Int) : Int := r - nettaDip r + trattIntegrativo r + sommaEsente r
def dispPens (r : Int) : Int := r - nettaPens r
def dispAut (r : Int) : Int := r - nettaAut r

end LeanLeggi.Irpef
