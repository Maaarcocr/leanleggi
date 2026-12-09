import LeanLeggi.Codice.Scenari.PersoneDipendente
import LeanLeggi.Codice.Scenari.PersoneForfetario
/-!
# Anomalies found by the `Persone*` scenarios

Each theorem states, over the encodings, an oddity that the faithful reading
of the text produces in one of the end-to-end cases.
-/
namespace LeanLeggi.Codice.Scenari.PersoneAnomalie
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.ParteA
open LeanLeggi.Codice.ImposteRedditi.Collegamenti (FattiIrpef impostaNettaC)
open LeanLeggi.Codice.Collegamenti.VersamentiRedditi (ritenutaPeriodoPagaC conguaglioFineAnnoC)

/-! ## The employer cannot apply the art. 13 c. 10 credit -/

/-- TU versamenti art. 33 c. 3 a) (monthly withholding) and c. 4 (year-end
adjustment) let the employer apply «le detrazioni previste negli articoli 12
e 13, commi 1, 2, 3, 4, 5, 6, 7, 8 e 9» of TU redditi. The further credit of
1,000 euro for employees with income between 20,000 and 40,000 euro was
added to TU redditi as art. 13 c. 10 (from L. 207/2024 art. 1 c. 6, repealed
by TU redditi art. 376 c. 1 pppppp)), and the list in art. 33 was not
extended to it. Read literally, no employer can grant it, in the month or
at the adjustment: every eligible employee is over-withheld by up to 1,000
euro and must file a return to get it back. (L. 207/2024 art. 1 c. 9, which
told withholding agents to apply the c. 6 credit, was not repealed and was
not moved into the testo unico; it now refers to a repealed comma.)

For the employee of `PersoneDipendente` (income 29,059.20), the tax at the
art. 33 c. 4 adjustment exceeds the net tax of TU redditi art. 11 c. 4,
mortgage aside, by exactly the 1,000 euro of art. 13 c. 10. -/
theorem ritenuta_senza_ulteriore_detrazione :
    let f := Dipendente.fatti
    let r := Dipendente.reddito
    ulterioreDetrazioneLavoro r 365 365 = 100000 ∧
    (conguaglioFineAnnoC r [ImposteRedditi.Collegamenti.detrazioniArt12 f, detrazioneArt13 .lavoro r 365 365 false]
        Dipendente.ritenuteAnno 1000000 []).1 + Dipendente.ritenuteAnno
      - impostaNettaC { f with oneri14 := [] } = 100000 := by decide

/-- The same gap in the monthly withholding: for 2,421.60 euro a month the
employer withholds 234.05; with the c. 10 credit spread over the twelve
months it would withhold 83.33 less. -/
theorem ritenuta_mensile_senza_c10 :
    ritenutaPeriodoPagaC Dipendente.pagaMensile 12 365 365 false Dipendente.detrFamiliari true = 23405 ∧
    ritenutaPeriodoPagaC Dipendente.pagaMensile 12 365 365 false (Dipendente.detrFamiliari + 100000) true = 15072 := by
  decide

/-! ## The 100,000 euro cliff of the regime forfetario -/

/-- TU redditi art. 238 c. 1: «Il regime forfetario cessa di avere
applicazione dall'anno stesso in cui i ricavi o i compensi percepiti sono
superiori a euro 100.000», with VAT from the crossing operation. The exit
applies to the whole year, not to the excess. For the lawyer of
`PersoneForfetario` (contributions 10,000, actual costs 3,000) fees of
100,000.00 euro cost 10,200.00 of substitute tax; one more euro of fees,
100,001.00, costs 29,610.43 of ordinary IRPEF (surcharges excluded) plus
220.22 of VAT: 19,630.65 euro more for one euro earned. -/
theorem forfetario_cliff_100000 :
    Forfetario.imposta 10000000 = 1020000 ∧
    impostaNettaC Forfetario.ordinario = 2961043 ∧
    impostaNettaC Forfetario.ordinario + Collegamenti.Iva.ivaSuperamentoForfetarioC Forfetario.fatture
      - Forfetario.imposta 10000000 = 1963065 := by decide

/-- By contrast the 85,000 euro test of art. 232 c. 1 a) only moves the exit
to the next year: in the crossing year the regime still applies, and the tax
grows smoothly (15 % of 78 % of each extra euro). -/
theorem forfetario_85000_continuo :
    Forfetario.imposta 8500100 - Forfetario.imposta 8500000 = 11 := by decide

end LeanLeggi.Codice.Scenari.PersoneAnomalie
