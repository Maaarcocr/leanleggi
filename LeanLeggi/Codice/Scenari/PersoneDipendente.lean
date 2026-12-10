import LeanLeggi.Codice.ImposteRedditi.CollegamentiA
import LeanLeggi.Codice.Collegamenti.VersamentiRedditi
/-!
# Scenario: employee, 32,000 euro gross, dependent spouse, two adult children, mortgage

## Facts (tax year 2027, whole year worked, 12 monthly pay periods)

* Gross pay 32,000.00 euro. Compulsory employee social contributions 9.19 %
  = 2,940.80 euro (the rate comes from social-security law, so it is an
  input).
* Spouse not separated, no income: fiscally dependent.
* Two children aged 23 and 25, no income, both dependent; the spouse is
  dependent on the taxpayer.
* Main home bought with a mortgage; 3,000.00 euro of interest paid in the
  year; loan and purchase on the same day, home lived in from day 30.
* No other income; the main home's income is nil (art. 10 c. 5 deduction
  equals it) and is ignored.

## Hand computation (euro cents in the theorems)

1. **Income.** TU redditi art. 53 c. 2 a): «non concorrono a formare il
   reddito: a) i contributi previdenziali e assistenziali versati … in
   ottemperanza a disposizioni di legge». Reddito di lavoro dipendente =
   32,000.00 − 2,940.80 = **29,059.20**. Reddito complessivo (art. 8 c. 1)
   = 29,059.20.
2. **Gross tax.** Art. 11 c. 1: 23 % up to 28,000 = 6,440.00; 33 % on
   1,059.20 = 349.536, truncated = 349.53. **Imposta lorda 6,789.53**.
3. **Spouse.** Art. 12 c. 1 a) 2): «euro 690, se il reddito complessivo e'
   superiore a euro 15.000 ma non a euro 40.000»; b) 1): «euro 10, se il
   reddito complessivo e' superiore a euro 29.000 ma non a euro 29.200».
   **700.00**.
4. **Children.** Art. 12 c. 1 c): «euro 950 per ciascun figlio … di eta' pari
   o superiore a 21 anni ma inferiore a 30 anni»; with two children «l'importo
   di euro 95.000 e' aumentato … di euro 15.000»: ratio (110,000 −
   29,059.20)/110,000 = 0.735825…, four decimals (c. 5) 0.7358; 950 × 0.7358
   = 699.01 per child, **1,398.02**. «In caso di coniuge fiscalmente a carico
   dell'altro, la detrazione compete a quest'ultimo per l'intero importo».
   Art. 12 total **2,098.02**.
5. **Work credit.** Art. 13 c. 1 c): «euro 1.910 … la detrazione spetta per
   la parte corrispondente al rapporto tra l'importo di euro 50.000,
   diminuito del reddito complessivo, e l'importo di euro 22.000»: 20,940.80 /
   22,000 = 0.951854…, four decimals (c. 8) 0.9518; 1,910 × 0.9518 =
   1,817.938 → **1,817.93**. C. 2: «aumentata di … euro 65, se il reddito
   complessivo e' superiore a euro 25.000 ma non a euro 35.000» → **65.00**.
   C. 10 a): «euro 1.000, se … superiore a euro 20.000 ma non a euro 32.000»
   → **1,000.00**. Art. 13 total **2,882.93**.
6. **Mortgage.** Art. 14 c. 1 b): interest «per un importo non superiore a
   euro 4.000»: 3,000 × 19 % = **570.00**.
7. **Net tax.** Art. 11 c. 4: 6,789.53 − (2,098.02 + 2,882.93 + 570.00) =
   **1,238.58**.
8. **Trattamento integrativo** (D.L. 3/2020 art. 1, outside the testi unici,
   not encoded in `Codice`): income above 28,000 euro, not due.
9. **Monthly withholding.** TU versamenti art. 33 c. 3 a): rates «ragguagliando
   al periodo di paga i corrispondenti scaglioni annui di reddito ed
   effettuando le detrazioni previste negli articoli 12 e 13, commi 1, 2, 3,
   4, 5, 6, 7, 8 e 9 … rapportate al periodo stesso»; art. 12 credits because
   the employee made the declaration. Monthly pay 2,421.60. Gross:
   6,789.53 / 12 = 565.79. Credits: (2,098.02 + 1,817.93 + 65.00) / 12 =
   3,980.95 / 12 = 331.74. **Withholding 234.05 a month**, **2,808.60 a
   year**. The c. 10 credit (1,000) and the mortgage are not applied.
10. **Year-end adjustment.** Art. 33 c. 4: tax «tenendo conto delle detrazioni
    … a norma degli articoli 12 e 13, commi 1, … 9 … e … dell'articolo 14 …
    per oneri a fronte dei quali il datore di lavoro ha effettuato
    trattenute». Mortgage interest is paid directly, so not counted.
    6,789.53 − 2,098.02 − 1,882.93 = 2,808.58; withheld 2,808.60:
    **refund 0.02** (withheld at adjustment: 0).
11. **Return and balance.** Net tax 1,238.58 against 2,808.58 withheld:
    **credit 1,570.00** (= 1,000 of art. 13 c. 10 + 570 of art. 14).
12. **Acconto** for 2028. TU versamenti art. 72 c. 1: «100 per cento
    dell'imposta relativa al periodo precedente … al netto delle detrazioni e
    dei crediti d'imposta e delle ritenute d'acconto»: negative, so **0**.

## Result against the model

Before the fixes of this scenario the model gave a monthly withholding of
239.47 euro instead of 234.05: `VersamentiRedditi.ritenutaPeriodoPagaC`
dropped the art. 13 c. 2 increase (65 euro) that art. 33 c. 3 a) lists. Fixed
there (`detrazioneLavoroRitenuta`). Everything else agreed with the hand
computation. The 1,000 euro of art. 13 c. 10 that the employer cannot apply
is proved as an anomaly in `PersoneAnomalie`.
-/
namespace LeanLeggi.Codice.Scenari
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.ParteA
open LeanLeggi.Codice.ImposteRedditi.Collegamenti (FattiIrpef impostaLordaC detrazioniArt12 detrazioniArt13
  detrazioniArt14 impostaNettaC)
open LeanLeggi.Codice.Collegamenti.VersamentiRedditi (ritenutaPeriodoPagaC detrazioniFamiliariC
  detrazioneLavoroRitenuta conguaglioFineAnnoC accontoStoricoC impostaNettaPerAcconto)

namespace Dipendente

/-- Compulsory employee contributions, 9.19 % of 32,000 euro (input). -/
def contributi : Euro := 294080

/-- Step 1: art. 53 c. 2 a) excludes the contributions. -/
def reddito : Euro := 3200000 - importoEscluso true (.a_contributi contributi 0 0)

theorem dipendente_reddito : reddito = 2905920 := by decide

/-- The mortgage of art. 14 c. 1 b). -/
def mutuo : MutuoAbitazione :=
  { interessi := 300000, mutuanteResidenteUEoSO := true, garantitoIpoteca := true,
    dataMutuo := 0, dataAcquisto := 0, rinegoziazione := false, dataAdibita := some 30,
    locata := false, sfrattoEntroTreMesi := false, dataRilascio := none,
    ristrutturazione := false, dimoraVariataNonPerLavoro := false, ante1993 := false,
    ante1993PerAbitazione := false, quotaConiuge := none, coniugeACarico := false }

/-- The facts record of the wired IRPEF chain. -/
def fatti : FattiIrpef :=
  { redditiPerCategoria := [reddito]
    coniugeACarico := true
    figliACarico := 2
    regimeGenitori := .coniugeACarico true
    detrazione13 := some .lavoro
    oneri14 := [(.b, onereB mutuo)] }

theorem dipendente_lorda : impostaLordaC fatti = 678953 := by decide

theorem dipendente_coniuge :
    detrazioneConiuge reddito = 69000 ∧ maggiorazioneConiuge reddito = 1000 := by decide

theorem dipendente_figli : detrazioneFigli reddito 2 = 139802 := by decide

theorem dipendente_art12 : detrazioniArt12 fatti = 209802 := by decide

theorem dipendente_art13 :
    detrazioneLavoro reddito 365 365 false = 181793 ∧ maggiorazioneLavoro reddito = 6500 ∧
    ulterioreDetrazioneLavoro reddito 365 365 = 100000 ∧ detrazioniArt13 fatti = 288293 := by decide

theorem dipendente_mutuo : onereB mutuo = 300000 ∧ detrazioniArt14 fatti = 57000 := by decide

/-- Step 7: imposta netta 1,238.58 euro. -/
theorem dipendente_netta : impostaNettaC fatti = 123858 := by decide

/-! ### Withholding (TU versamenti art. 33) -/

def pagaMensile : Euro := reddito / 12

/-- Family credits declared to the employer, from art. 12 on the annualised pay. -/
def detrFamiliari : Euro := detrazioniFamiliariC (pagaMensile * 12) true 2 (1, 1)

theorem dipendente_paga : pagaMensile = 242160 ∧ detrFamiliari = 209802 := by decide

/-- Step 9: 234.05 euro a month (before the fix: 239.47). -/
theorem dipendente_ritenuta_mensile :
    detrazioneLavoroRitenuta (pagaMensile * 12) 365 365 false = 188293 ∧
    ritenutaPeriodoPagaC pagaMensile 12 365 365 false detrFamiliari true = 23405 := by decide

def ritenuteAnno : Euro := 12 * ritenutaPeriodoPagaC pagaMensile 12 365 365 false detrFamiliari true

theorem dipendente_ritenute_anno : ritenuteAnno = 280860 := by decide

/-- Step 10: the year-end adjustment with the credits of art. 12 and art. 13
cc. 1–9 (no art. 14: the interest was not withheld by the employer): 0.02
euro refunded, nothing more withheld. -/
theorem dipendente_conguaglio :
    conguaglioFineAnnoC reddito [detrazioniArt12 fatti, detrazioneArt13 .lavoro reddito 365 365 false]
      ritenuteAnno 1000000 [] = (-2, 0, 0) := by decide

/-- Withholdings after the adjustment. -/
def ritenuteDefinitive : Euro := ritenuteAnno - 2

/-- Step 11: the return gives a credit of 1,570.00 euro. -/
theorem dipendente_saldo : impostaNettaC fatti - ritenuteDefinitive = -157000 := by decide

/-- The return as art. 72 reads it. -/
def dichiarazione : LeanLeggi.Codice.Collegamenti.VersamentiRedditi.FattiIrpef :=
  { complessivo := reddito
    detrazioni := [detrazioniArt12 fatti, detrazioniArt13 fatti, detrazioniArt14 fatti]
    ritenute := ritenuteDefinitive }

/-- The same net tax and balance through the art. 72 chain of
`VersamentiRedditi`. -/
theorem dipendente_netta_art72 : impostaNettaPerAcconto dichiarazione = -157000 := by decide

/-- Step 12: no acconto for the next year (TU versamenti art. 72 c. 1). -/
theorem dipendente_acconto : accontoStoricoC (some dichiarazione) dichiarazione = 0 := by decide

end Dipendente
end LeanLeggi.Codice.Scenari
