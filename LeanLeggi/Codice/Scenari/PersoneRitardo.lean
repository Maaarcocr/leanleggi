import LeanLeggi.Codice.Sanzioni.CollegamentiA
import LeanLeggi.Codice.Collegamenti.AdempimentiSanzioni
/-!
# Scenario: an IRPEF balance of 10,000 euro paid late

## Facts

* The 2026 return shows an IRPEF balance of 10,000.00 euro, due on 30 June
  2027 (day 0). The taxpayer pays it 10, 60 or 200 days late, on his own
  initiative, before any notice; or does not pay and receives the
  communication of the automated liquidation (TU adempimenti art. 243 c. 4),
  prepared in July 2028, and pays within sixty days.
* The legal interest rate (fixed yearly by decree under art. 1284 c.c.) is an
  input: 1.6 % a year.
* The 2027 return (the year of the violation) is due on 31 October 2028
  (day 489), after all three payments.

## Hand computation

1. **Sanction for late payment.** TU sanzioni art. 38 c. 1: «sanzione
   amministrativa pari al 25 per cento di ogni importo non versato … Per i
   versamenti effettuati con un ritardo non superiore a novanta giorni, la
   sanzione … e' ridotta alla meta'. Salva l'applicazione dell'articolo 14,
   per i versamenti effettuati con un ritardo non superiore a quindici giorni,
   la sanzione … e' ulteriormente ridotta a un importo pari a un quindicesimo
   per ciascun giorno di ritardo.»
   10 days: 12.5 % × 10/15 = 833.33; 60 days: 12.5 % = 1,250.00; 200 days:
   25 % = 2,500.00.
2. **Ravvedimento.** Art. 14 c. 1: a) «a un decimo del minimo … se esso
   viene eseguito nel termine di trenta giorni»; b) «a un nono del minimo …
   entro novanta giorni»; c) «a un ottavo del minimo … entro il termine per
   la presentazione della dichiarazione relativa all'anno nel corso del quale
   e' stata commessa la violazione». 10 days: 833.33/10 = **83.33**; 60
   days: 1,250/9 = **138.88**; 200 days: 2,500/8 = **312.50**.
3. **Interest.** Art. 14 c. 4: «interessi moratori calcolati al tasso legale
   con maturazione giorno per giorno»: 10,000 × 1.6 % × days/365 = **4.38**,
   **26.30**, **87.67**.
4. **Totals.** 10 days **10,087.71**; 60 days **10,165.18**; 200 days
   **10,400.17**.
5. **After the communication.** Art. 14 c. 2: for Agenzia taxes ravvedimento
   is barred by «la notifica degli atti di liquidazione … comprese le
   comunicazioni recanti le somme dovute ai sensi degli articoli 243, 245»
   of TU adempimenti. TU adempimenti art. 292 c. 2: paying within sixty days
   «la sanzione e' applicata nella misura di cui all'articolo
   69-viciesquater, comma 1, lettera a)» — «ridotto ad un terzo» — of the full
   25 %: 2,500/3 = **833.33**; «gli interessi sono dovuti fino all'ultimo
   giorno del mese antecedente a quello dell'elaborazione della
   comunicazione»: TU versamenti art. 97 c. 1, «al tasso del 4 per cento
   annuo» from the day after the deadline to 30 June 2028 (366 days, 2028 is
   a leap year): 10,000 × 4 % × 366/365 = **401.09**. Total **11,234.42**.
6. **Comparison.** A ravvedimento made on 30 June 2028, the day before the
   communication is prepared, would still fall under c) (before 31 October
   2028): 312.50 + 10,000 × 1.6 % × 366/365 = 160.43, total **10,472.93**:
   762.49 euro less than the notice route.

## Result against the model

The two encodings agreed with the hand computation once linked; the links
were missing: art. 14 c. 4 took «il minimo» as a number, with nothing
computing it from the art. 38 sanction for the actual delay, and art. 292
c. 2 named the sanction and interest without computing them. Added
`Sanzioni.Collegamenti.ravvedimentoVersamentoC` and
`Collegamenti.AdempimentiSanzioni.dovutoComunicazioneC`.
-/
namespace LeanLeggi.Codice.Scenari
open LeanLeggi.Codice
open LeanLeggi.Codice.Sanzioni (VersamentoRavvedimento riduzioneRavvedimento sanzioneArt38c1)
open LeanLeggi.Codice.Sanzioni.Collegamenti (ravvedimentoVersamentoC fattiTardivoVersamento)

namespace Ritardo

def saldo : Euro := 1000000

/-- Legal interest rate (input), 1.6 %. -/
def tassoLegale : Sanzioni.Frazione := (16, 1000)

/-- Step 1. -/
theorem ritardo_art38 :
    sanzioneArt38c1 saldo (some 10) = 83333 ∧ sanzioneArt38c1 saldo (some 60) = 125000 ∧
    sanzioneArt38c1 saldo (some 200) = 250000 := by decide

/-- Step 2: letters a), b), c). -/
theorem ritardo_riduzioni :
    riduzioneRavvedimento (fattiTardivoVersamento 10 true) = some (1, 10) ∧
    riduzioneRavvedimento (fattiTardivoVersamento 60 true) = some (1, 9) ∧
    riduzioneRavvedimento (fattiTardivoVersamento 200 true) = some (1, 8) := by decide

def totale (v : VersamentoRavvedimento) : Euro := v.tributo + v.interessi + v.sanzioneRidotta

/-- Steps 2–4. -/
theorem ritardo_10 :
    ravvedimentoVersamentoC saldo 10 (fattiTardivoVersamento 10 true) tassoLegale = some ⟨saldo, 438, 8333⟩ ∧
    (ravvedimentoVersamentoC saldo 10 (fattiTardivoVersamento 10 true) tassoLegale).map totale = some 1008771 := by
  decide

theorem ritardo_60 :
    ravvedimentoVersamentoC saldo 60 (fattiTardivoVersamento 60 true) tassoLegale = some ⟨saldo, 2630, 13888⟩ ∧
    (ravvedimentoVersamentoC saldo 60 (fattiTardivoVersamento 60 true) tassoLegale).map totale = some 1016518 := by
  decide

theorem ritardo_200 :
    ravvedimentoVersamentoC saldo 200 (fattiTardivoVersamento 200 true) tassoLegale = some ⟨saldo, 8767, 31250⟩ ∧
    (ravvedimentoVersamentoC saldo 200 (fattiTardivoVersamento 200 true) tassoLegale).map totale = some 1040017 := by
  decide

/-- Step 5: after the communication ravvedimento is barred, and the art.
292 c. 2 payment costs 11,234.42. -/
theorem ritardo_comunicazione :
    ravvedimentoVersamentoC saldo 400 (fattiTardivoVersamento 400 true true) tassoLegale = none ∧
    Collegamenti.AdempimentiSanzioni.dovutoComunicazioneC saldo 0 366 = (saldo, 83333, 40109) := by decide

/-- Step 6. -/
theorem ritardo_confronto :
    (ravvedimentoVersamentoC saldo 366 (fattiTardivoVersamento 366 true) tassoLegale).map totale = some 1047293 ∧
    (let (t, s, i) := Collegamenti.AdempimentiSanzioni.dovutoComunicazioneC saldo 0 366; t + s + i) = 1123442 := by
  decide

end Ritardo
end LeanLeggi.Codice.Scenari
