import LeanLeggi.Codice.ImposteRedditi.CollegamentiC
import LeanLeggi.Codice.Collegamenti.VersamentiRedditi
import LeanLeggi.Codice.Registro.Allegato1
/-!
# Scenario: pensioner with 18,000 euro and a second home let at 800 euro a month

## Facts (tax year 2027)

* Pension 18,000.00 euro for the whole year, paid in 12 monthly instalments of
  1,500.00 (the pension payer is the withholding agent).
* A second dwelling (category A/2, ordinary municipality, not high-tension),
  cadastral rent 700.00 euro, let for the whole year on a free-market
  residential lease at 9,600.00 euro a year.
* No dependants, no deductible charges.

Two alternatives: ordinary taxation of the rent, or the cedolare secca.

## Hand computation

1. **Income from the building.** TU redditi art. 39 c. 6: cadastral rents
   «sono rivalutate del 5 per cento»: 735.00. Art. 39 c. 5: «Qualora il
   canone … ridotto forfetariamente del 5 per cento, sia superiore al reddito
   medio ordinario …, il reddito e' determinato in misura pari a quella del
   canone … al netto di tale riduzione»: 9,600 − 480 = **9,120.00** > 735.

### A. Ordinary taxation

2. Reddito complessivo 18,000 + 9,120 = **27,120.00**. Art. 11 c. 1: 23 % =
   **6,237.60**.
3. Art. 13 c. 3 b): «euro 700, aumentata del prodotto fra euro 1.255 e
   l'importo corrispondente al rapporto fra euro 28.000, diminuito del reddito
   complessivo, ed euro 19.500»: 880/19,500 = 0.04512…, four decimals (c. 8)
   0.0451; 1,255 × 0.0451 = 56.6005 → 56.60; 756.60. C. 4: «aumentata di …
   euro 50, se il reddito complessivo e' superiore a euro 25.000 ma non a euro
   29.000»: **806.60**.
4. Net tax 6,237.60 − 806.60 = **5,431.00**.
5. Registration tax on the lease, TU registro allegato 1 parte I art. 5 c. 1
   c): «in ogni altro caso 2 per cento» of the yearly rent: **192.00**
   (above the 67-euro floor of nota II; art. 45 c. 1 rounding to the euro).

### B. Cedolare secca

6. TU redditi art. 203 c. 2: «sostitutiva dell'imposta sul reddito delle
   persone fisiche e delle relative addizionali, nonche' delle imposte di
   registro e di bollo sul contratto di locazione … Sul canone di locazione
   annuo stabilito dalle parti la cedolare secca si applica in ragione di
   un'aliquota del 21 per cento»: 21 % × 9,600 = **2,016.00**; no registro.
7. Reddito complessivo 18,000; lorda **4,140.00**.
8. Art. 206 c. 1: «per … la determinazione di deduzioni, detrazioni … si
   tiene comunque conto anche del reddito assoggettato alla cedolare secca»:
   the art. 13 credit is computed on 27,120, so it is again **806.60**, not
   the 1,343.56 due on the pension alone.
9. Net IRPEF 4,140 − 806.60 = **3,333.40**. Total B: 3,333.40 + 2,016.00 =
   **5,349.40**, against 5,431.00 + 192.00 = **5,623.00** for A (regional and
   municipal surcharges, which only A bears, are outside the testi unici).

### Withholding and balance (both alternatives)

10. TU versamenti art. 33 c. 3 a) with the art. 13 c. 3 credit on the
    annualised pension (the payer does not know of the rent): gross 4,140/12
    = 345.00, credit 1,343.56/12 = 111.96, **233.04 a month**, 2,796.48 a
    year. Year-end adjustment (art. 33 c. 4): 4,140 − 1,343.56 = 2,796.44,
    **refund 0.04**.
11. Balance in the return: A **2,634.56** (5,431.00 − 2,796.44); B **536.96**
    IRPEF plus **2,016.00** cedolare.
12. Acconti for 2028: IRPEF, TU versamenti art. 72 c. 1, 100 % of the net tax
    less withholdings: A 2,634.56, B 536.96. Cedolare, TU redditi art. 203
    c. 4, «nella misura del … 100 per cento» from 2021: **2,016.00**.

## Result against the model

Before the fix of this scenario, the wired chain computed B's credit on the
pension alone: art. 13 credit 1,343.56 and net IRPEF 2,796.44 instead of
3,333.40, because `FattiIrpef.redditoDetrazioni` ignored art. 206 c. 1 (and
the same rule for the regime forfetario, art. 240 c. 2). Fixed by the
`redditoCedolare`/`redditoForfetario` fields. The pension withholding needed
a wired variant (`VersamentiRedditi.ritenutaPensioneC`): the existing one
applied the employee credit of art. 13 c. 1 to everyone.
-/
namespace LeanLeggi.Codice.Scenari
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.ParteA
open LeanLeggi.Codice.ImposteRedditi.Collegamenti (FattiIrpef impostaLordaC detrazioniArt13 impostaNettaC cedolareC)
open LeanLeggi.Codice.Collegamenti.VersamentiRedditi (ritenutaPensioneC conguaglioFineAnnoC accontoStoricoC)

namespace Pensionato

def canone : Euro := 960000
def rendita : Euro := 70000

/-- Step 1. -/
def fabbricato : Euro := redditoLocato canone (renditaRivalutata rendita) .ordinaria

theorem pensionato_fabbricato : renditaRivalutata rendita = 73500 ∧ fabbricato = 912000 := by decide

/-- A: ordinary taxation. -/
def ordinaria : FattiIrpef := { redditiPerCategoria := [1800000, fabbricato], detrazione13 := some .pensione }

/-- B: cedolare secca; the rent leaves the reddito complessivo but counts for
the credits (art. 206 c. 1). -/
def cedolare : FattiIrpef :=
  { redditiPerCategoria := [1800000], detrazione13 := some .pensione, redditoCedolare := fabbricato }

theorem pensionato_A_lorda : impostaLordaC ordinaria = 623760 := by decide
theorem pensionato_A_detrazione :
    detrazionePensione 2712000 365 365 = 75660 ∧ maggiorazionePensione 2712000 = 5000 ∧
    detrazioniArt13 ordinaria = 80660 := by decide
theorem pensionato_A_netta : impostaNettaC ordinaria = 543100 := by decide

/-- Step 5: registro on the lease, 2 % (allegato 1 parte I art. 5 c. 1 c)),
rounded to the euro (art. 45 c. 1). -/
theorem pensionato_A_registro :
    (Registro.Allegati.impostaTariffa (.I_5_1 .altro) canone).map Registro.arrotondaEuro = some 19200 := by decide

theorem pensionato_B_cedolare : cedolareC canone false false none false false = 201600 := by decide
theorem pensionato_B_lorda : impostaLordaC cedolare = 414000 := by decide
/-- Step 8: the credit is computed on 27,120 (failed before the art. 206 fix:
134,356 cents). -/
theorem pensionato_B_detrazione : detrazioniArt13 cedolare = 80660 := by decide
theorem pensionato_B_netta : impostaNettaC cedolare = 333340 := by decide

/-- Step 9: B costs 273.60 euro less than A. -/
theorem pensionato_confronto :
    (impostaNettaC ordinaria + 19200) - (impostaNettaC cedolare + cedolareC canone false false none false false)
      = 27360 := by decide

/-! ### Withholding, adjustment, balance, acconti -/

theorem pensionato_ritenuta : ritenutaPensioneC 150000 12 365 365 0 false = 23304 := by decide

def ritenuteAnno : Euro := 12 * ritenutaPensioneC 150000 12 365 365 0 false

theorem pensionato_conguaglio :
    conguaglioFineAnnoC 1800000 [detrazionePensione 1800000 365 365 + maggiorazionePensione 1800000]
      ritenuteAnno 150000 [] = (-4, 0, 0) := by decide

def ritenute : Euro := ritenuteAnno - 4

theorem pensionato_saldi :
    impostaNettaC ordinaria - ritenute = 263456 ∧ impostaNettaC cedolare - ritenute = 53696 := by decide

theorem pensionato_acconti :
    accontoStoricoC (some { complessivo := 2712000, detrazioni := [detrazioniArt13 ordinaria], ritenute })
        { complessivo := 0 } = 263456 ∧
    accontoStoricoC (some { complessivo := 1800000, detrazioni := [detrazioniArt13 cedolare], ritenute })
        { complessivo := 0 } = 53696 ∧
    ImposteRedditi.ParteC.A203.accontoDovuto 2028 (cedolareC canone false false none false false) = 201600 := by decide

end Pensionato
end LeanLeggi.Codice.Scenari
