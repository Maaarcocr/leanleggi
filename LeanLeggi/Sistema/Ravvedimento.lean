/-!
# Late payment with ravvedimento: the sanction grows with the delay

D.Lgs. 173/2024 (TU sanzioni), applicable from 1 January 2027:
* art. 38 c. 1: late payment is sanctioned at 25% of the unpaid tax; halved
  (12.5%) for delays up to 90 days; for delays up to 15 days, "un quindicesimo
  per ciascun giorno di ritardo" of the halved sanction;
* art. 14 c. 1: if the taxpayer pays spontaneously, the sanction is cut to
  a) 1/10 if paid within 30 days, b) 1/9 within 90 days, c) 1/8 within the
  deadline of the tax return for the year, d) 1/7 after that.

`sanzione d s` is the sanction for a delay of `d` days, as a percentage of
the unpaid tax multiplied by 75,600 (= 30 × 2,520) so that every fraction is
exact. `s` is the number of days between the missed payment and the tax-return
deadline (for a balance due in June, about 500).
-/
namespace LeanLeggi.Ravvedimento

/-- Art. 38 c. 1, in percent ×30. -/
def base (d : Int) : Int :=
  if d ≤ 15 then 25 * d        -- 12.5% × d/15
  else if d ≤ 90 then 375      -- 12.5%
  else 750                     -- 25%

/-- Art. 14 c. 1 a)–d): the reduction, as a multiple of 1/2,520. -/
def riduzione (d s : Int) : Int :=
  if d ≤ 30 then 252           -- 1/10
  else if d ≤ 90 then 280      -- 1/9
  else if d ≤ s then 315       -- 1/8
  else 360                     -- 1/7

def sanzione (d s : Int) : Int := base d * riduzione d s

/-- Paying later never costs less: the schedule has no inversion. -/
theorem sanzione_mono (d s : Int) (h1 : 1 ≤ d) (hs : 90 < s) :
    sanzione d s ≤ sanzione (d + 1) s := by
  unfold sanzione base riduzione
  repeat' split
  all_goals omega

/-- One day late, with ravvedimento: 0.0833% of the tax (1/15 × 12.5% × 1/10). -/
theorem un_giorno : sanzione 1 500 * 1200 = 75600 * 100 := by decide

/-- The biggest jump: paying on day 91 instead of day 90 more than doubles the
sanction (from 1.39% to 3.125%), because two thresholds of different articles
(art. 38's 90-day halving and art. 14's 90-day window) coincide. -/
theorem salto_91 : sanzione 91 500 > 2 * sanzione 90 500 := by decide

end LeanLeggi.Ravvedimento
