# Teoremi sul sistema: IRPEF and late-payment sanctions as functions

[FINDINGS.md](FINDINGS.md) checks the *text* (references, numbering). This file checks what the rules *compute*. The rules applicable from **1 January 2027** are formalized as functions of income in Lean, and properties of those functions are proved for every income, not tested on examples.

- Model: [`LeanLeggi/Sistema/Irpef.lean`](LeanLeggi/Sistema/Irpef.lean), theorems: [`IrpefTeoremi.lean`](LeanLeggi/Sistema/IrpefTeoremi.lean)
- Model and theorems: [`LeanLeggi/Sistema/Ravvedimento.lean`](LeanLeggi/Sistema/Ravvedimento.lean)
- Exhaustive cross-check of every cent from 0 to 100,000 euro: `scripts/scan_irpef.py`

## The model

A resident taxpayer who works (or draws a pension, or is self-employed) for the whole year, with only that one kind of income, no dependants and no other deductions or credits. Amounts are in cents.

| Rule | Source (Normattiva, vigenza 9.12.2026) |
|---|---|
| Rates 23% / 33% / 43% (28,000 and 50,000 thresholds) | D.Lgs. 117/2026 (TU imposte sui redditi) art. 11 c. 1 |
| Detrazioni: employees (1,955 → 3,100 → 1,910 → 0), pensioners, self-employed; +65 / +50 / +50 bonuses | TU art. 13 cc. 1–5, 7 |
| Ratios truncated to four decimals | TU art. 13 c. 8 |
| Ulteriore detrazione 1,000 euro (20,000–32,000, phased out by 40,000) | TU art. 13 c. 10 (from L. 207/2024 art. 1 c. 6) |
| Trattamento integrativo 1,200 euro | D.L. 3/2020 art. 1 c. 1 (not moved into the TU) |
| Tax-free sum 7.1% / 5.3% / 4.8% of employment income, up to 20,000 | L. 207/2024 art. 1 c. 4 (not moved into the TU) |
| Late payment 25%, halved within 90 days, 1/15 per day within 15 days | D.Lgs. 173/2024 (TU sanzioni) art. 38 c. 1 |
| Ravvedimento 1/10, 1/9, 1/8, 1/7 | TU sanzioni art. 14 c. 1 a)–d) |

"Disposable income" below is income − net IRPEF + trattamento integrativo + tax-free sum (regional and municipal surcharges and social contributions excluded).

## Results

### 1. Cliffs: earning one cent more leaves you with less

| Who | Income | Loss for +0.01 euro | Income range that ends up worse off | Cause | Lean |
|---|---|---|---|---|---|
| Employee | 8,500 | **152.99 euro** | 8,500.01 – 8,685.89 | tax-free sum drops from 7.1% to 5.3% of *all* income | `cliff_dip_8500`, `zona_dominata_8500` |
| Employee | 15,000 | **130.11 euro** | 15,000.01 – 15,179.01 | detrazione +1,144.88, trattamento integrativo −1,200, tax-free sum −75 | `cliff_dip_15000`, `zona_dominata_15000` |
| Employee | 35,000 | **65 euro** | 35,000.01 – 35,142.03 | the 65-euro bonus of art. 13 c. 2 stops | `cliff_dip_35000`, `zona_dominata_35000` |
| Pensioner | 29,000 | 50 euro | 29,000.01 – 29,078.38 | 50-euro bonus of art. 13 c. 4 | `cliff_pens_29000` |
| Self-employed | 17,000 | 50 euro | 17,000.01 – 17,067.91 | 50-euro bonus of art. 13 c. 7 | `cliff_aut_17000` |

**These are the only ones.** `cliff_dip_soli`, `cliff_pens_solo` and `cliff_aut_solo` prove that, for every income, a drop of more than 1 euro for one extra cent happens only at those points.

The 8,500 cliff comes from L. 207/2024 art. 1 c. 4, which applies a single percentage to the whole income:

> "…e' riconosciuta una somma, che non concorre alla formazione del reddito, determinata applicando al reddito di lavoro dipendente del contribuente la percentuale corrispondente di seguito indicata: a) 7,1 per cento, se il reddito di lavoro dipendente non e' superiore a 8.500 euro; b) 5,3 per cento, se il reddito di lavoro dipendente e' superiore a 8.500 euro ma non a 15.000 euro; c) 4,8 per cento, se il reddito di lavoro dipendente e' superiore a 15.000 euro."

A marginal version (7.1% on the first 8,500, 5.3% on the next part) would have no cliff.

### 2. Why 15,000 is a cliff: two rules that no longer match

At 15,000 the employee detrazione jumps from 1,955 to 3,100 euro (`dip_salta_15000`), while the pension and self-employment detrazioni are continuous at their thresholds (`pens_continua_8500`, `aut_continua_5500`). The jump was designed to offset the trattamento integrativo, which stops at 15,000. In 2022 the two matched (1,880 + 1,200 = 3,080 against 3,100, a 20-euro gain). The first amount was then raised to 1,955 (made permanent by L. 207/2024 art. 1 c. 2 b): «le parole: «1.880 euro» sono sostituite dalle seguenti: «1.955 euro»»). The same law adjusted the trattamento integrativo's eligibility test so that it still starts at the same income (c. 3 inserts «diminuita dell'importo di 75 euro», and 1,955 − 75 = 1,880), but left its 1,200-euro amount and the 3,100-euro level above 15,000 unchanged. The 20-euro gain became a 55-euro loss. The tax-free sum's drop from 5.3% to 4.8% at the same threshold adds another 75 euro, for 130.11 in all.

Above 15,000 the trattamento integrativo is still possible in law, but only if the detrazioni exceed the gross tax (D.L. 3/2020 art. 1 c. 1, second period: «a condizione che la somma delle detrazioni … sia di ammontare superiore all'imposta lorda»). `ti_irraggiungibile` proves that for a worker with no dependants and no mortgage or renovation credits this condition can never hold anywhere between 15,000 and 28,000.

Below 8,173.92 euro the trattamento integrativo is lost for the opposite reason: the gross tax must exceed the detrazione less 75 euro. At that point one more cent of income brings in 1,200 euro (`ti_scatto_8174`).

### 3. No-tax areas

Employees and pensioners pay no IRPEF exactly up to 8,500 euro; the self-employed only up to 5,500 (`no_tax_area_dip`, `no_tax_area_pens`, `no_tax_area_aut`, proved for every income).

### 4. Marginal rates are not progressive

Between 32,000 and 40,000 euro an employee pays 4,399.48 euro on 8,000 euro of extra income, about **55%**, because the ulteriore detrazione (1,000 euro) and part of the art. 13 detrazione are withdrawn on top of the 33% rate. The same 8,000 euro above 50,000 cost 3,440 (43%, the top rate). `medio_supera_alto` proves that the middle slice is taxed more heavily. Only the rate schedule itself is monotone and progressive (`lorda_monotona`).

### 5. Micro-cliffs from the four-decimal rule

TU art. 13 c. 8: «Se il risultato dei rapporti indicati nei commi 1, 3 e 5 e' maggiore di zero, lo stesso si assume nelle prime quattro cifre decimali». Truncating the ratio makes each detrazione a staircase: between 15,000 and 28,000 the employee detrazione falls by 0.119 euro every 1.30 euro of income. At each step one more cent costs 12 cents (`micro_cliff`). The scan counts about 51,600 such points for employees and 20,000 each for pensioners and the self-employed, all under 0.13 euro. Small, but it means disposable income is not monotone in those ranges. Note also that c. 8 does not cover the ratio of the new c. 10 (40,000 − income) / 8,000, so that one is exact.

### 6. Same income, different tax

At 20,000 euro an employee pays 1,957.80, a pensioner 3,385.20 and a self-employed person 3,828.05 (`orizzontale_20000`), and the employee also gets the 960-euro tax-free sum.

### 7. Ravvedimento: no inversion

`sanzione_mono` proves that, for every delay and every tax-return deadline, paying one day later never costs less: the per-day reduction of art. 38 and the four ravvedimento windows of art. 14 fit together. The largest step is from day 90 to day 91, where the sanction more than doubles, from 1.39% to 3.125% of the tax (`salto_91`), because art. 38's 90-day halving and art. 14's 90-day window end on the same day.

## What this does not cover

- Regional and municipal surcharges, social contributions, the assegno unico and other benefits, which create further cliffs.
- Mixed incomes, part-year work (the detrazioni are pro-rated) and family detrazioni (art. 12).
- Rounding to the cent: the model truncates where the law is silent. This changes amounts by at most a cent and does not affect any cliff.
