import LeanLeggi.Codice.Iva.CollegamentiA
import LeanLeggi.Codice.Iva.Art108_116
import LeanLeggi.Codice.Collegamenti.Iva
import LeanLeggi.Codice.Collegamenti.VersamentiSanzioni
/-!
# Scenario: a VAT trader with pro-rata, a car, a plafond and a late F24

## Facts

"Beta S.r.l.", monthly VAT payer, calendar year 2027. Amounts in euro (cents
in the theorems).

* 2026: taxable sales 1,600,000, exports (TU IVA art. 45 c. 1 a)) 400,000,
  exempt operations of art. 37 (own activity) 500,000. December 2026 VAT
  payment 12,000.
* Each month of 2027: taxable sales 100,000 (VAT 22 %, 22,000), exports
  50,000, exempt 40,000; general purchases 60,000 + VAT 13,200 (used for all
  operations).
* March 2027: a car for 30,000 + VAT 6,600, not used exclusively in the
  business (not its object, not an agent).
* Each month: raw materials 30,000 bought without VAT under a declaration of
  intent (plafond); in December an extra 50,000 order.
* September liquidation (11,440) paid on Monday 25 October 2027; November
  liquidation (11,440, due Thursday 16 December) paid on 24 January 2028,
  both by spontaneous ravvedimento. Legal interest rate taken as 2 % (an
  input: c.c. art. 1284, set by decree).
* 2028: pro-rata falls to 65 %.

## Hand computation

1. **Pro-rata 2026** (art. 57 c. 1: «rapporto tra l'ammontare delle
   operazioni che danno diritto a detrazione … e lo stesso ammontare
   aumentato delle operazioni esenti»; exports give the right to deduct,
   art. 56 c. 3 a)): 2,000,000 / 2,500,000 = **80 %**.
2. **Car** (art. 58 c. 1 c): «ammessa in detrazione nella misura del 40 per
   cento se tali veicoli non sono utilizzati esclusivamente»): 6,600 → 2,640
   enters the pro-rata.
3. **Monthly liquidation** (art. 56 c. 5: «Nel corso dell'anno la detrazione
   e' provvisoriamente operata con l'applicazione della percentuale di
   detrazione dell'anno precedente»): 80 % of 13,200 = 10,560; to pay
   22,000 − 10,560 = **11,440** (art. 109 c. 1). March: + 80 % of 2,640 =
   2,112, pay **9,328**.
4. **December acconto** (art. 111 c. 1: «88 per cento, del versamento
   effettuato … per il mese di dicembre dell'anno precedente o, se inferiore,
   di quello da effettuare per lo stesso mese dell'anno in corso»): 88 % of
   min(12,000; 11,440) = **10,067.20**, paid by 27 December; the December
   liquidation then leaves 1,372.80.
5. **Pro-rata 2027**: 1,800,000 / 2,280,000 = 78.947 %, «arrotondata
   all'unita' … inferiore» = **79 %**.
6. **Year-end adjustment** (art. 56 c. 5 «salvo conguaglio alla fine
   dell'anno»): base 12 × 13,200 + 2,640 = 161,040; provisional 80 % =
   128,832; definitive 79 % = 127,221.60; adjustment **−1,610.40**.
7. **Annual balance** (art. 56 c. 1; art. 114 c. 1): output 264,000 − input
   127,221.60 − periodic payments 135,168 = **1,610.40** to pay; no
   excess.
8. **Plafond 2027** (art. 47 c. 1: «nel limite dell'ammontare complessivo
   delle cessioni … di cui agli articoli 45, comma 1, lettere a), b) e c), 48
   e 49, nonche' delle cessioni intraunionali … per l'anno solare
   precedente»): **400,000**. Habitual exporter (art. 46 c. 1 a): exports
   «superiore al 10 per cento del volume d'affari»): 400,000 > 250,000.
   After 11 months 330,000 is used; the December 30,000 fits (360,000), the
   extra 50,000 does not (410,000 > 400,000).
9. **Car in 2028** (art. 59 c. 3: «in caso di variazione della percentuale di
   detrazione superiore a dieci punti … un quinto della differenza»): 65 % vs
   79 %: (1,716 − 2,085.60) / 5 = **−73.92**.
10. **Late September payment** (TU versamenti art. 8 c. 1: due 16 October
    2027, a Saturday, so «tempestivo se effettuato il primo giorno lavorativo
    successivo», Monday 18 October). Paid 25 October: 7 days late. TU
    sanzioni art. 38 c. 1: 25 % «ridotta alla meta'», «ulteriormente ridotta
    a un importo pari a un quindicesimo per ciascun giorno di ritardo»:
    11,440 × 12.5 % × 7/15 = 667.33; ravvedimento art. 14 c. 1 a) («a un
    decimo del minimo … entro trenta giorni»): **66.73**; interest
    (c. 4, legal rate, day by day): 11,440 × 2 % × 7/365 = **4.38**. Counted
    from the nominal 16 October (9 days) it would be 85.80.
11. **Late November payment**: 39 days, art. 38 c. 1 halved: 1,430;
    art. 14 c. 1 b) («a un nono … entro novanta giorni»): **158.88**;
    interest 24.44.

All steps agree with the model. Two inputs had no link: the delay of
art. 38 c. 1 as moved by art. 8 c. 1, and the art. 14 + art. 38 combination
for late payments; `VersamentiSanzioni.giorniRitardoArt8`,
`sanzioneVersamentoArt8C` and `ravvedimentoVersamentoC` were added.
-/
namespace LeanLeggi.Codice.Scenari
open LeanLeggi.Codice
open LeanLeggi.Codice.Iva

open LeanLeggi.Codice.Iva.Collegamenti (detrazioneProRataC acquistoInSospensioneC)

namespace ImpreseIva

/-! ### Pro-rata -/

def anno2026 : OperazioniAnno := ⟨160000000 + 40000000, 50000000, 0, 0⟩
def anno2027 : OperazioniAnno := ⟨12 * 10000000 + 12 * 5000000, 12 * 4000000, 0, 0⟩

theorem iva_prorata2026 : percentualeDetrazione anno2026 = 80 := by decide
theorem iva_prorata2027 : percentualeDetrazione anno2027 = 79 := by decide

/-! ### Car -/

def ivaAuto : Euro := 660000

theorem iva_auto40 : percentualeDetraibileArt58 .c_veicolo { attivitaPropria := false } = 40 := by decide

def ivaAutoAmmessa : Euro := pct ivaAuto (percentualeDetraibileArt58 .c_veicolo { attivitaPropria := false }) 100

theorem iva_autoAmmessa : ivaAutoAmmessa = 264000 := by decide

/-! ### Monthly liquidations -/

def debitoMese : Euro := 2200000
def ivaAcquistiMese : Euro := 1320000

def detrazioneMese (ivaAcquisti : Euro) : Euro := (detrazioneProRataC ivaAcquisti anno2026 anno2027).1

theorem iva_detrazioneMese : detrazioneMese ivaAcquistiMese = 1056000 := by decide

theorem iva_liquidazioneOrdinaria :
    ParteB.esitoLiquidazione debitoMese (detrazioneMese ivaAcquistiMese) 0 = (1144000, 0) := by decide

theorem iva_liquidazioneMarzo :
    ParteB.esitoLiquidazione debitoMese (detrazioneMese ivaAcquistiMese + detrazioneMese ivaAutoAmmessa) 0 =
      (932800, 0) := by decide

/-- Payments of the twelve liquidations (before the December acconto). -/
def versamentiPeriodici : Euro :=
  11 * (ParteB.esitoLiquidazione debitoMese (detrazioneMese ivaAcquistiMese) 0).1 +
    (ParteB.esitoLiquidazione debitoMese (detrazioneMese ivaAcquistiMese + detrazioneMese ivaAutoAmmessa) 0).1

theorem iva_versamentiPeriodici : versamentiPeriodici = 13516800 := by decide

/-! ### December acconto -/

theorem iva_accontoDicembre : ParteB.accontoStorico 1200000 1144000 = 1006720 := by decide
theorem iva_accontoDovuto : ParteB.accontoDovuto (ParteB.accontoStorico 1200000 1144000) = 1006720 := by decide
theorem iva_saldoDicembre : 1144000 - ParteB.accontoStorico 1200000 1144000 = 137280 := by decide

/-- Missing the acconto entirely: art. 111 c. 5 → TU sanzioni art. 38 c. 1. -/
theorem iva_accontoOmesso : LeanLeggi.Codice.Collegamenti.Iva.sanzioneAccontoIva 1006720 0 = 251680 := by decide

/-! ### Year-end adjustment and annual balance -/

def baseProRata : Euro := 12 * ivaAcquistiMese + ivaAutoAmmessa

theorem iva_conguaglio : detrazioneProRataC baseProRata anno2026 anno2027 = (12883200, -161040) := by decide

def detraibileDefinitivo : Euro :=
  (detrazioneProRataC baseProRata anno2026 anno2027).1 + (detrazioneProRataC baseProRata anno2026 anno2027).2

theorem iva_detraibileDefinitivo : detraibileDefinitivo = 12722160 := by decide

theorem iva_saldoAnnuale :
    impostaDovutaPeriodo (12 * debitoMese) detraibileDefinitivo - versamentiPeriodici = 161040 ∧
    ParteB.eccedenzaAnnuale detraibileDefinitivo versamentiPeriodici (12 * debitoMese) = 0 := by decide

/-! ### Plafond -/

def esportatore : FattiEsportatoreAbituale :=
  { esportazioniAnnoPrecedente := 40000000, volumeAffariRettificato := 250000000,
    esportazioni12Mesi := 0, volumeAffari12Mesi := 0, attivitaDaMenoDi12Mesi := false, sceltaMobile := false }

def intento : DichiarazioneIntento := ⟨true, true⟩

theorem iva_plafond : plafondArt47 40000000 0 0 0 = 40000000 := by decide
theorem iva_esportatoreAbituale : esportatoreAbituale esportatore = true := by decide

theorem iva_dicembreEntroPlafond :
    acquistoInSospensioneC esportatore intento 40000000 0 0 0 (11 * 3000000) 3000000 = true := by decide

theorem iva_extraFuoriPlafond :
    acquistoInSospensioneC esportatore intento 40000000 0 0 0 (12 * 3000000) 5000000 = false := by decide

/-! ### Car in 2028 -/

theorem iva_rettificaAuto2028 :
    rettificaProRata ivaAutoAmmessa (percentualeDetrazione anno2027) 65 false = -7392 := by decide

/-! ### Late F24 payments -/

/-- Working days of 2027–28 as day numbers (1 = Friday 1 January 2027): no
Saturday, Sunday or national holiday. -/
def lavorativo (d : Giorno) : Bool :=
  let w := (d - 1) % 7
  w != 1 && w != 2 && !([1, 6, 88, 115, 121, 153, 227, 305, 342, 359, 360] : List Giorno).contains d

def scadenzaSettembre : Giorno := 289   -- Saturday 16 October 2027
def pagamentoSettembre : Giorno := 298  -- Monday 25 October 2027

theorem iva_scadenzaSpostata : Versamenti.primoLavorativoDal lavorativo scadenzaSettembre = 291 := by decide
theorem iva_tempestivoLunedi : Versamenti.tempestivo lavorativo scadenzaSettembre 291 = true := by decide
theorem iva_ritardo : LeanLeggi.Codice.Collegamenti.VersamentiSanzioni.giorniRitardoArt8 lavorativo scadenzaSettembre pagamentoSettembre = 7 := by
  decide

theorem iva_sanzioneSettembre :
    LeanLeggi.Codice.Collegamenti.VersamentiSanzioni.sanzioneVersamentoArt8C lavorativo scadenzaSettembre (some pagamentoSettembre) 1144000 = 66733 := by
  decide

/-- Counting from the nominal Saturday would give 9 days and 858 euro × 1/10. -/
theorem iva_sanzioneDaSabato : Sanzioni.sanzioneArt38c1 1144000 (some 9) = 85800 := by decide

def fattiRavv (giorni : Nat) : Sanzioni.FattiRavvedimento :=
  { constatata := false, accessiNoti := false, tributoEntrate := true, tributoDoganeAccise := false,
    notificaLiquidazioneOAccertamento := false, soloMancatoPagamento := true, giorniDallaViolazione := giorni,
    giorniDalTermineDichiarazione := none, entroTermineDichiarazioneAnno := true, dichiarazionePeriodica := true,
    schemaAttoComunicato := false, verbaleConstatazione := false, schemaRelativoAlVerbale := false,
    istanzaAdesione := false, adesioneAlVerbale := false, esclusaLetteraF := false }

theorem iva_ravvedimentoSettembre :
    LeanLeggi.Codice.Collegamenti.VersamentiSanzioni.ravvedimentoVersamentoC (fattiRavv 7) lavorativo scadenzaSettembre pagamentoSettembre
      1144000 (2, 100) = some ⟨1144000, 438, 6673⟩ := by decide

def scadenzaNovembre : Giorno := 350   -- Thursday 16 December 2027
def pagamentoNovembre : Giorno := 389  -- Monday 24 January 2028

theorem iva_ravvedimentoNovembre :
    LeanLeggi.Codice.Collegamenti.VersamentiSanzioni.giorniRitardoArt8 lavorativo scadenzaNovembre pagamentoNovembre = 39 ∧
    LeanLeggi.Codice.Collegamenti.VersamentiSanzioni.ravvedimentoVersamentoC (fattiRavv 39) lavorativo scadenzaNovembre pagamentoNovembre
      1144000 (2, 100) = some ⟨1144000, 2444, 15888⟩ := by decide

end ImpreseIva
end LeanLeggi.Codice.Scenari
