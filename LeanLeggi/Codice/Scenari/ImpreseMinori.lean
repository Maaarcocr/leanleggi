import LeanLeggi.Codice.TributiMinori.Allegato3
import LeanLeggi.Codice.TributiMinori.Allegato4
import LeanLeggi.Codice.TributiMinori.CollegamentiA
/-!
# Scenario: the minor taxes of a trading company (TU tributi minori, allegati 1, 3, 4)

Alfa S.r.l. (capital 10.000 €, subject to VAT) runs its treasury, insures its
car, keeps its books and files a trade mark in 2027. Amounts in euro cents
(`Euro`); the art. 43 amounts of allegato 3 in hundred-thousandths of a euro
(`Euro5`, 1 cent = 1.000).

## A. Financial transaction tax on shares (art. 42)

Art. 42 c. 1: the transfer of shares «emessi da societa' residenti» is taxed
«con l'aliquota dello 0,4 per cento sul valore della transazione»; «L'aliquota
dell'imposta e' ridotta alla meta' per i trasferimenti che avvengono in
mercati regolamentati e sistemi multilaterali di negoziazione»; «Sono altresi'
esclusi … i trasferimenti di proprieta' di azioni negoziate in mercati
regolamentari … emesse da societa' la cui capitalizzazione media nel mese di
novembre dell'anno precedente … sia inferiore a 500 milioni di euro».

1. 10 March 2027: purchase on the stock exchange of shares of Gamma S.p.A.
   (listed, average capitalisation November 2026: 2 billion €) for 250.000 €:
   0,2 % → 500,00 € (50.000).
2. Same day: purchase on the exchange of shares of Delta S.p.A. (listed,
   capitalisation 300 million €) for 250.000 €: excluded → 0.
3. 22 March 2027: purchase off-market, from a private seller, of 10 % of
   Beta S.p.A. (unlisted, Italian) for 1.000.000 €: 0,4 % → 4.000,00 €
   (400.000). Beta is a small company too, but its shares are not «negoziate
   in mercati regolamentari», so the small-cap exclusion does not reach it.

Art. 45 c. 1: art. 42 tax «e' dovuta dal soggetto a favore del quale avviene il
trasferimento» (Alfa, not the seller); it is paid by the intermediary «che
riceve direttamente dall'acquirente … l'ordine» (purchases 1–2), «Negli altri
casi … dal contribuente» (purchase 3), «entro il giorno 16 del mese
successivo»: 16 April 2027 for all three (a Friday). A purchase from Alfa's
parent company (control under art. 2359 c.c.) would fall under exclusion d).

## B. Derivative (art. 43 and allegato 3)

4. 10 March 2027: Alfa buys OTC from a bank a call option on Gamma shares,
   notional 80.000 €, physical settlement. Art. 43 c. 1: «imposta in misura
   fissa, determinata con riferimento alla tipologia di strumento e al valore
   del contratto, secondo la tabella, di cui all'allegato 3». Allegato 3,
   row «Contratti futures, warrants, certificates, covered warrants e
   contratti di opzione su azioni», column «50-100» (thousands): «5» euro
   «per ciascuna controparte» → 5,00 € for Alfa and 5,00 € for the bank (art.
   45: «da ciascuna delle controparti»).
   - On a regulated market the fixed tax is «ridotta a un quinto»: 1,00 €.
   - An option on the FTSE MIB index of the same notional is in the row «…
     su rendimenti, misure o indici relativi ad azioni»: 0,75 €.
   - On exercise, Alfa receives the shares off-market against the strike of
     80.000 €: «il trasferimento della proprieta' di tali strumenti … e'
     soggetto all'imposta con le modalita' e nella misura previste
     dall'articolo 42» → 0,4 % = 320,00 € (32.000).
   - An option on Delta shares (small cap) still pays the 5 € of art. 43,
     which looks at the instruments «di cui all'articolo 42», not at the
     exclusions; physical delivery of Delta shares then pays 0 under art. 42.

Alfa's FTT for 2027: 500 + 0 + 4.000 + 5 + 320 = 4.825,00 €. Art. 49: it
«non e' deducibile» for income taxes and IRAP.

## C. Insurance premium tax on the company car (art. 2, art. 5, allegato 1)

Alfa renews on 1 February 2027 the policy of its car (not a moped), in a
province (not in Sicily) that raised the RC rate by 3,5 points by resolution
published on the MEF site in October 2026. Premium payment in February 2027:
- RC: premium 900 €, «accessori» (policy fees) 10 €. Art. 5 c. 2: «il premio
  deve essere valutato nella sua integrita' con l'aggiunta di tutti gli
  accessori» → base 910 €. Art. 2 c. 5: the increase has effect «dal primo
  giorno del secondo mese successivo a quello di pubblicazione» → from 1
  December 2026, so February is at 12,5 + 3,5 = 16 % → 145,60 €.
- Fire and theft: 300 €. Art. 2 c. 1: «Tale misura si applica anche alle
  assicurazioni di altri rischi inerenti al veicolo» (12,5 %, = tabella A art.
  19 «12,50»); the provincial variation of c. 4–5 concerns only «L'imposta
  sulle assicurazioni contro la responsabilita' civile» → 37,50 €.
- Driver's accident cover: 50 €, «ivi comprese le assicurazioni relative al
  rischio di infortunio del conducente» (contracts renewed from 1 January
  2026) → 6,25 €.
Total 189,35 €. Paid in two instalments of 455 € each on the RC, the tax is
the same (art. 5 c. 1, «per ogni centesimo di euro di ciascun pagamento»).
Had the resolution been published in January 2027, it would take effect
only from 1 March 2027: February at 12,5 % → 113,75 € on the RC. In Sicily
(art. 2 c. 8) 12,5 % regardless.

Before this scenario no encoding applied the provincial rate to a premium:
`impostaAllegato1` with tabella A art. 19 gives 12,5 % of the whole 1.260 € =
157,50 €. The link `TributiMinori.Collegamenti.impostaPremioVeicoloC` was
added.

## D. Government concession taxes (allegato 4)

- Art. 16 nota 3: for VAT undertakings «la tassa e' dovuta annualmente per le
  sole societa' di capitali nella misura forfettaria di euro 309,86,
  prescindendo dal numero dei libri … ; tale misura e' elevata a euro 516,46
  se il capitale … supera, alla data del 1° gennaio, l'importo di euro
  516.456,90». Alfa (10.000 €): 309,86 €, «entro il termine di versamento
  dell'imposta sul valore aggiunto dovuta per l'anno precedente» (the 16
  March 2027 deadline, an input). An S.p.A. with 600.000 € pays 516,46 €. A
  partnership (S.n.c.) stamping a 600-page journal pays 16.1 «per ogni 500
  pagine o frazione di 500 pagine» 67 € → 134 €.
- Art. 7: Alfa files a trade mark listing goods in Nice classes 9, 35, 42 (35
  listed twice): 3 classes (nota 1). 7.1 a) «per la domanda di primo
  deposito» 34 €; 7.1 b) «riguardante generi di una sola classe» 67 € «per
  ogni classe in piu'» 34 € → 135 €; total 169 €; with a «lettera di incarico»
  (7.4 a) 34 € → 203 €. Nota 5: both paid «prima del deposito della domanda».
  Filed 2 April 2027, the registration lasts «dieci anni a partire dalla data
  di deposito» (nota 2) → 2 April 2037. A renewal filed on 30 September 2037,
  within «i sei mesi successivi al mese di detta scadenza», pays 135 € + the 34
  € of 7.4 b) → 169 €; one filed on 2 November 2037 is out of time. If the
  application is rejected before registration (nota 6), «sono rimborsate le
  somme versate, ad eccezione della tassa di domanda»: 169 − 34 = 135 €.
-/
namespace LeanLeggi.Codice.Scenari.ImpreseMinori
open LeanLeggi.Codice LeanLeggi.Codice.TributiMinori LeanLeggi.Codice.TributiMinori.Allegati

/-! ## A. Art. 42 -/

def acquistoGamma : Trasferimento :=
  { strumentoRilevante := true, inMercatoRegolamentato := true, azioniNegoziateInMercato := true,
    capitalizzazioneMediaNovembre := 200000000000, valore := 25000000 }

def acquistoDelta : Trasferimento :=
  { strumentoRilevante := true, inMercatoRegolamentato := true, azioniNegoziateInMercato := true,
    capitalizzazioneMediaNovembre := 30000000000, valore := 25000000 }

def acquistoBeta : Trasferimento :=
  { strumentoRilevante := true, capitalizzazioneMediaNovembre := 0, valore := 100000000 }

/-- Delivery of Gamma shares on exercise of the option, off-market, strike 80.000 €. -/
def consegnaGamma : Trasferimento :=
  { strumentoRilevante := true, azioniNegoziateInMercato := true,
    capitalizzazioneMediaNovembre := 200000000000, valore := 8000000 }

/-- Delivery of Delta shares (small cap) on exercise. -/
def consegnaDelta : Trasferimento :=
  { strumentoRilevante := true, azioniNegoziateInMercato := true,
    capitalizzazioneMediaNovembre := 30000000000, valore := 8000000 }

theorem minori_itfBorsa : imposta42 acquistoGamma = 50000 := by decide
theorem minori_itfSmallCap : imposta42 acquistoDelta = 0 := by decide
theorem minori_itfOtc : imposta42 acquistoBeta = 400000 := by decide

/-- Debtor: the transferee, not the seller nor an interposed intermediary. -/
theorem minori_debitore :
    debitore true .cessionario = true ∧ debitore true .cedente = false ∧
    debitore true .interposto = false := by decide

/-- Who pays over and when: the bank for exchange purchases, Alfa for the
private purchase; by 16 April 2027. -/
theorem minori_versamento :
    versante true = .intermediarioCheRiceveOrdine ∧ versante false = .contribuente ∧
    termineVersamentoITF ⟨2027, 3, 10⟩ = ⟨2027, 4, 16⟩ ∧
    termineVersamentoITF ⟨2027, 3, 22⟩ = ⟨2027, 4, 16⟩ := by decide

/-- A purchase within the group (art. 45 d) is not taxed. -/
theorem minori_infragruppo : esenteITF false (some .infragruppo) = true := by decide

/-! ## B. Art. 43 and allegato 3 -/

/-- 5 € per counterparty OTC (in `Euro5`), 1 € on a regulated market. -/
theorem minori_opzioneOtc :
    imposta43Controparti .opzione .azioni true 8000000 false = (500000, 500000) ∧
    imposta43Allegato3 .opzione .azioni true 8000000 true = 100000 := by decide

/-- An index option of the same notional: 0,75 €. -/
theorem minori_opzioneIndice :
    imposta43Allegato3 .opzione .rendimentiIndiciMisure true 8000000 false = 75000 := by decide

/-- Physical settlement off-market: art. 42 on the strike, 320 €. -/
theorem minori_regolamentoFisico :
    regolamentoFisicoTassato consegnaGamma = 32000 := by decide

/-- Small-cap underlying: art. 43 is still due, delivery is not taxed. -/
theorem minori_opzioneSmallCap :
    imposta43Allegato3 .opzione .azioni true 8000000 false = 500000 ∧
    regolamentoFisicoTassato consegnaDelta = 0 := by decide

/-- Alfa's FTT for the year (cents; the art. 43 tax converted from `Euro5`),
4.825 €, none of it deductible (art. 49). -/
theorem minori_itfTotale :
    imposta42 acquistoGamma + imposta42 acquistoDelta + imposta42 acquistoBeta +
      imposta43Allegato3 .opzione .azioni true 8000000 false / 1000 +
      regolamentoFisicoTassato consegnaGamma = 482500 ∧
    quotaDeducibileITF 482500 = 0 := by decide

/-! ## C. Motor policy -/

open LeanLeggi.Codice.TributiMinori.Collegamenti (impostaPremioVeicoloC aliquotaPremioVeicoloC)

/-- RC at 16 %: 145,60 €. -/
theorem minori_rcAuto :
    impostaPremioVeicoloC .rcObbligatoria ⟨2027, 2, 1⟩ false false 350
      (meseAss 2026 10) (meseAss 2027 2) 90000 1000 0 0 = some 14560 := by decide

/-- Fire and theft at 12,5 %: 37,50 €; driver's accident: 6,25 €. -/
theorem minori_altriRischi :
    impostaPremioVeicoloC .altroRischioVeicolo ⟨2027, 2, 1⟩ false false 350
      (meseAss 2026 10) (meseAss 2027 2) 30000 0 0 0 = some 3750 ∧
    impostaPremioVeicoloC .infortunioConducente ⟨2027, 2, 1⟩ false false 350
      (meseAss 2026 10) (meseAss 2027 2) 5000 0 0 0 = some 625 := by decide

/-- Total 189,35 €. -/
theorem minori_polizzaTotale :
    (impostaPremioVeicoloC .rcObbligatoria ⟨2027, 2, 1⟩ false false 350
        (meseAss 2026 10) (meseAss 2027 2) 90000 1000 0 0).getD 0 +
      (impostaPremioVeicoloC .altroRischioVeicolo ⟨2027, 2, 1⟩ false false 350
        (meseAss 2026 10) (meseAss 2027 2) 30000 0 0 0).getD 0 +
      (impostaPremioVeicoloC .infortunioConducente ⟨2027, 2, 1⟩ false false 350
        (meseAss 2026 10) (meseAss 2027 2) 5000 0 0 0).getD 0 = 18935 := by decide

/-- Two RC instalments of 455 € each: the same 145,60 €. -/
theorem minori_rate : impostaSuPagamenti [45500, 45500] 1600 0 = 14560 := by decide

/-- Resolution published in January 2027: not yet in force in February. -/
theorem minori_delibera_tardiva :
    impostaPremioVeicoloC .rcObbligatoria ⟨2027, 2, 1⟩ false false 350
      (meseAss 2027 1) (meseAss 2027 2) 90000 1000 0 0 = some 11375 := by decide

/-- Sicily: 12,5 %. -/
theorem minori_sicilia :
    impostaPremioVeicoloC .rcObbligatoria ⟨2027, 2, 1⟩ false true 350
      (meseAss 2026 10) (meseAss 2027 2) 90000 1000 0 0 = some 11375 := by decide

/-- Without the link: allegato 1 A.19 on the whole premium, 157,50 €. -/
theorem minori_senzaCollegamento :
    impostaAllegato1 { ramo := .veicoliNaviAeromobili, immatricolatoInItalia := true } {}
      { voceA := some .a19 } 126000 = 15750 := by decide

/-! ## D. Allegato 4 -/

def alfa : Impresa := { soggettoIva := true, societaDiCapitali := true, capitaleAl1Gennaio := 1000000 }

theorem minori_bollaturaSrl :
    tassaArt16 alfa [{ pagine := 600 }, { pagine := 200 }] = 30986 ∧
    termineForfait16 false ⟨2027, 3, 16⟩ ⟨2027, 4, 30⟩ = ⟨2027, 3, 16⟩ := by decide

theorem minori_bollaturaSpa :
    tassaArt16 { soggettoIva := true, societaDiCapitali := true, capitaleAl1Gennaio := 60000000 } [] =
      51646 := by decide

theorem minori_bollaturaSnc :
    tassaArt16 { soggettoIva := true, societaDiCapitali := false, capitaleAl1Gennaio := 0 }
      [{ pagine := 600 }] = 13400 := by decide

/-- Three distinct classes; 34 + 135 = 169 €; 203 € with the letter of
appointment; via art. 83 c. 1 the 7.1 b) item gives the same 135 €. -/
theorem minori_marchio :
    numeroClassi [9, 35, 42, 35] = 3 ∧
    t7_1a + t7_1b (numeroClassi [9, 35, 42, 35]) = 16900 ∧
    t7_1a + t7_1b 3 + t7_4a = 20300 ∧
    tassaConcessioneAllegato4 (some (.a7_1b 3)) false = 13500 ∧
    pagamentoMarchioTempestivo ⟨2027, 4, 1⟩ ⟨2027, 4, 2⟩ = true := by decide

theorem minori_marchioScadenza : scadenzaMarchio ⟨2027, 4, 2⟩ = ⟨2037, 4, 2⟩ := by decide

theorem minori_rinnovo :
    tassaRinnovoMarchio ⟨2037, 4, 2⟩ ⟨2037, 9, 30⟩ 3 = some 16900 ∧
    tassaRinnovoMarchio ⟨2037, 4, 2⟩ ⟨2037, 11, 2⟩ 3 = none ∧
    tassaRinnovoMarchio ⟨2037, 4, 2⟩ ⟨2037, 1, 15⟩ 3 = some 13500 := by decide

theorem minori_rimborso : rimborsoMarchio true 16900 t7_1a = 13500 := by decide

end LeanLeggi.Codice.Scenari.ImpreseMinori
