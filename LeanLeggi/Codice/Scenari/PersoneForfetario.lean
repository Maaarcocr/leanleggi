import LeanLeggi.Codice.ImposteRedditi.CollegamentiC
import LeanLeggi.Codice.ImposteRedditi.AllegatoD
import LeanLeggi.Codice.Collegamenti.Iva
import LeanLeggi.Codice.Collegamenti.VersamentiRedditi
/-!
# Scenario: professional under the regime forfetario, 60,000 / 85,001 / 100,001 euro

## Facts

* A lawyer (ATECO 2007 69.10.00), in business since 2015, natural person
  resident in Italy, no employees, no employment income, no exclusion of
  TU redditi art. 233 c. 1. In 2026 fees received were below 85,000 euro, so
  in 2027 the regime applies (art. 232 c. 1).
* 2027: social contributions paid 10,000.00 euro (an input: the rate comes
  from social-security law). No losses carried forward. Actual expenses (for
  the ordinary computation only) 3,000.00 euro.
* Three variants of fees received in 2027: 60,000.00; 85,001.00; 100,001.00
  (the last one reached with eleven invoices of 9,000.00 and a twelfth of
  1,001.00).

## Hand computation

### A. 60,000 euro

1. **Coefficient.** TU redditi allegato D: «Attivita' professionali,
   scientifiche, tecniche, sanitarie, di istruzione, servizi finanziari ed
   assicurativi» (ATECO 64–66, 69–75, 85, 86–88): **78 %**.
2. **Income.** Art. 235 c. 1: income determined «applicando all'ammontare
   dei ricavi o dei compensi percepiti il coefficiente di redditivita'»;
   «i contributi previdenziali versati … si deducono dal reddito
   determinato»: 60,000 × 78 % = 46,800; − 10,000 = **36,800.00**.
3. **Tax.** «un'imposta sostitutiva … nella misura del 15 per cento» (not a
   start-up of c. 2, begun in 2015): **5,520.00**.
4. **Acconto 2028.** Art. 235 c. 1: «si applicano le disposizioni in materia
   di versamento dell'imposta sul reddito delle persone fisiche»; TU
   versamenti art. 72 c. 1: «100 per cento dell'imposta relativa al periodo
   precedente»: **5,520.00** (the split 40/60 is in D.P.R. 435/2001 and L.
   97/1977, outside the testi unici; art. 72 c. 4's 50/50 split is for ISA
   subjects, and forfetari are not).
5. **IVA.** TU IVA art. 157: they apply the regime of capo XXI; TU redditi
   art. 234 c. 2: «sono esonerati dal versamento dell'imposta». In 2028 still
   in the regime (60,000 ≤ 85,000).

### B. 85,001 euro

6. 2027 is still forfetario: 85,001 × 78 % = 66,300.78; − 10,000 =
   56,300.78; × 15 % = 8,445.117 → **8,445.11**.
7. Art. 238 c. 1: «cessa di avere applicazione a partire dall'anno
   successivo a quello in cui viene meno taluna delle condizioni di cui
   all'articolo 232, comma 1» (ricavi «non superiori a euro 85.000»):
   **ordinary regime from 2028**, for income taxes and (TU IVA art. 157)
   for VAT.

### C. 100,001 euro

8. Art. 238 c. 1: «cessa di avere applicazione dall'anno stesso in cui i
   ricavi o i compensi percepiti sono superiori a euro 100.000»: **ordinary
   regime already for 2027**.
9. **VAT.** «e' dovuta l'imposta sul valore aggiunto a partire dalle
   operazioni effettuate che comportano il superamento del predetto limite»:
   the running total is 99,000 after eleven invoices, 100,001 after the
   twelfth, so only the twelfth bears VAT; TU IVA art. 34 c. 1, 22 %: 1,001 ×
   22 % = **220.22**.
10. **IRPEF for the whole of 2027.** Art. 56 c. 1: income from the profession
    = fees − expenses = 100,001 − 3,000 = 97,001. Art. 10 c. 1: contributions
    deductible, 10,000. Art. 11 c. 1 on 87,001: 6,440 + 7,260 + 43 % ×
    37,001 = 15,910.43; **29,610.43**. Art. 13 c. 5 c): above 50,000 no
    credit. Net IRPEF **29,610.43** (surcharges excluded).
11. **The cliff.** With 100,000.00 of fees the tax would be 15 % × (78,000 −
    10,000) = **10,200.00**. One more euro of fees costs **19,410.43** euro of
    tax plus 220.22 of VAT. Proved in `PersoneAnomalie`.

## Result against the model

The income and tax of A and B agreed at once. Two links were missing:
* art. 238 c. 1 third period (VAT from the crossing operation) was not
  encoded at all: added `Forfetario.operazioniConIva` and the wired
  `Collegamenti.Iva.ivaSuperamentoForfetarioC`;
* `Forfetario.primoAnnoFuori` took the art. 232/233 tests as booleans:
  added `primoAnnoFuoriC`, which computes them.
-/
namespace LeanLeggi.Codice.Scenari
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.ParteA
open LeanLeggi.Codice.ImposteRedditi.Collegamenti (FattiIrpef impostaLordaC detrazioniArt13 impostaNettaC
  impostaForfetariaC primoAnnoFuoriC)

namespace Forfetario
abbrev Calcolo := ImposteRedditi.ParteC.Forfetario.Calcolo
abbrev AnnoPrecedente := ImposteRedditi.ParteC.Forfetario.AnnoPrecedente

/-- ATECO 2007 69.10 (legal activities). -/
def avvocato : ImposteRedditi.Allegati.Ateco2007 := ⟨69, 1, 0⟩

/-- Step 1. -/
theorem forfetario_coefficiente : ImposteRedditi.Allegati.coefficienteAllegatoD avvocato = some 78 := by decide

def coefficiente : Int := (ImposteRedditi.Allegati.coefficienteAllegatoD avvocato).getD 0

def calcolo (compensi : Euro) : Calcolo := ⟨compensi, coefficiente, 1000000, 0⟩

/-- The tax for 2027 under the wired chain (rate of art. 235 c. 2, losses of
c. 5): begun in 2015, so 15 %. -/
def imposta (compensi : Euro) : Euro := impostaForfetariaC (calcolo compensi) 2015 2027 true true true false

/-- Steps 2–3. -/
theorem forfetario_A :
    (ImposteRedditi.ParteC.Forfetario.reddito (calcolo 6000000)).1 = 3680000 ∧ imposta 6000000 = 552000 := by decide

/-- Step 4: acconto for 2028, 100 % (TU versamenti art. 72 c. 1). -/
theorem forfetario_acconto : Versamenti.accontoStorico (some (imposta 6000000)) 0 = 552000 := by decide

/-- The year's facts for the art. 232 tests. -/
def anno (compensi : Euro) : AnnoPrecedente := ⟨compensi, 0, 0, false⟩

/-- Step 5: 60,000 keeps both the income regime and the VAT regime for 2028. -/
theorem forfetario_A_resta :
    primoAnnoFuoriC 2027 (anno 6000000) {} none 6000000 = none ∧
    Collegamenti.Iva.regimeFranchigiaNazionaleC true (anno 6000000) {} none = true := by decide

/-- Step 6. -/
theorem forfetario_B : imposta 8500100 = 844511 := by decide

/-- Step 7: out from 2028, for VAT too. -/
theorem forfetario_B_esce :
    primoAnnoFuoriC 2027 (anno 8500100) {} none 8500100 = some 2028 ∧
    Collegamenti.Iva.regimeFranchigiaNazionaleC true (anno 8500100) {} none = false := by decide

/-- Step 8: out in 2027 itself. -/
theorem forfetario_C_esce : primoAnnoFuoriC 2027 (anno 10000100) {} none 10000100 = some 2027 := by decide

/-- The invoices of variant C. -/
def fatture : List Euro := List.replicate 11 900000 ++ [100100]

/-- Step 9: only the twelfth invoice bears VAT, 220.22 euro. -/
theorem forfetario_C_iva :
    ImposteRedditi.VocC.somma fatture = 10000100 ∧
    ImposteRedditi.ParteC.Forfetario.operazioniConIva fatture = List.replicate 11 false ++ [true] ∧
    Collegamenti.Iva.ivaSuperamentoForfetarioC fatture = 22022 := by decide

/-- Step 10: ordinary IRPEF on the whole year. -/
def ordinario : FattiIrpef :=
  { redditiPerCategoria := [redditoProfessionale 10000100 300000]
    oneri := [{ tipo := .f_contributiPrevidenziali, importo := 1000000 }]
    detrazione13 := some .altri }

theorem forfetario_C_irpef :
    impostaLordaC ordinario = 2961043 ∧ detrazioniArt13 ordinario = 0 ∧ impostaNettaC ordinario = 2961043 := by
  decide

/-- Step 11: at 100,000 euro the substitute tax is 10,200. -/
theorem forfetario_100000 : imposta 10000000 = 1020000 := by decide

end Forfetario
end LeanLeggi.Codice.Scenari
