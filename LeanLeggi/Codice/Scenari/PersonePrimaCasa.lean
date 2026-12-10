import LeanLeggi.Codice.ImposteRedditi.Art027_045
import LeanLeggi.Codice.Collegamenti.RegistroMinoriA
import LeanLeggi.Codice.Collegamenti.Iva
import LeanLeggi.Codice.Registro.Allegato2
import LeanLeggi.Codice.Registro.Allegato3Tariffa
import LeanLeggi.Codice.Registro.Art071_086
/-!
# Scenario: buying a first home for 200,000 euro, from a private seller and from a builder; resale within five years

## Facts

* Dwelling of category A/2 (not A1, A8, A9), price 200,000.00 euro.
  Cadastral rent 779.22 euro, revalued by 5 % (TU redditi art. 39 c. 6) to
  818.18; cadastral value 818.18 × 110 = **89,999.80** (the nearest value
  to 90,000 a rent in cents allows).
* The buyer is a natural person not acting in business, resident in the
  comune, owns no other house there and none bought with the reliefs, and
  makes the nota I declarations in the deed. In the private sale he asks the
  notary for the «prezzo-valore».
* Variant 1: the seller is a private person (registration tax). Variant 2:
  the seller is the builder (IVA).
* After three years the buyer sells the house and buys no other main home
  within a year. The office recovers the relief; payment one year after the
  resale. Default interest rate of the D.M. under TU versamenti art. 28: an
  input, 2.5 % a year; it is taken to run from the resale (the day the
  higher tax became due, art. 29), which is the scenario's reading.

## Hand computation

### Variant 1: private seller

1. **Base.** TU registro art. 47 c. 5: for sales of dwellings the base is
   «determinata ai sensi dell'articolo 299, comma 10» of TU adempimenti:
   «la base imponibile … e' costituita dal valore dell'immobile determinato
   ai sensi dell'articolo 299, comma 4 … indipendentemente dal corrispettivo
   pattuito»: **89,999.80** (coefficient 110 for the first home).
2. **Registro.** Allegato 1 parte I art. 1 c. 1: «se il trasferimento ha
   per oggetto case di abitazione … ove ricorrano le condizioni di cui alla
   nota I: 2 per cento»: 1,799.996, rounded to the euro (art. 45 c. 1):
   **1,800**; above the minimum of c. 2 (1,000).
3. **Ipotecaria and catastale.** Art. 1 c. 3: «sono soggetti a ciascuna
   delle imposte ipotecaria e catastale nella misura fissa di euro 50»:
   **50 + 50**.
4. **Bollo and tasse ipotecarie.** Art. 1 c. 3: «sono esenti dall'imposta di
   bollo, dalle tasse per i servizi ipotecari e catastali»: **0**.
5. Total **1,900**.

### Variant 2: builder with IVA

6. **IVA.** TU IVA tabella A parte II n. 19: «case di abitazione ad
   eccezione di quelle di categoria catastale A1, A8 e A9 … in presenza delle
   condizioni di cui alla nota I»: **4 %** of 200,000 = **8,000**.
7. **Registro.** TU registro art. 44 c. 1: on acts for supplies subject to
   IVA «l'imposta si applica in misura fissa»: **200**.
8. **Ipotecaria** (allegato 2 art. 1 note: «misura fissa di euro 200,00 per
   i trasferimenti soggetti all'imposta sul valore aggiunto») **200**;
   **catastale** (art. 79 c. 2) **200**.
9. **Bollo.** Allegato 3 tariffa parte I art. 1 c. 2 a): «euro 230,00».
10. Total **8,830** (plus the fixed tasse ipotecarie, not computed here).

### Resale within five years

11. Nota I c. 4: on «trasferimento … prima del decorso del termine di cinque
    anni» without repurchase within a year, «sono dovute le imposte di
    registro, ipotecaria e catastale nella misura ordinaria, nonche' una
    sanzione … e gli interessi di mora».
    *Variant 1*: ordinary registro 9 % × 89,999.80 = 8,099.98 → **8,100**;
    ipotecaria and catastale stay 50 + 50 (art. 1 c. 3 covers every art. 1
    act). Ordinary taxes 8,200, paid 1,900: **6,300** due. TU sanzioni art.
    44-bis c. 1: «30 per cento delle imposte di registro, ipotecaria e
    catastale dovute nella misura ordinaria»: 30 % × 8,200 = **2,460**.
    Interest 6,300 × 2.5 % × 365/365 = **157.50**. Total **8,917.50**.
    *Variant 2*: tabella A parte II n. 19: «si applicano le disposizioni
    indicate nella predetta nota»; rate without the relief parte IV n. 114,
    10 %: difference 6 % × 200,000 = **12,000**; sanction «30 per cento della
    differenza» = **3,600**; interest 12,000 × 2.5 % = **300**. Total
    **15,900**.

## Result against the model

All figures agreed with the model's encodings. One link was missing: the
nota I conditions in tabella A parte II n. 19 were a boolean input, and the
«aliquota esigibile in assenza di agevolazioni» of the recovery a number
typed by the caller. Added `Collegamenti.Iva.aliquotaCasaC` and
`recuperoII19C`, which compute them from the TU registro nota I and parte IV
n. 114.
-/
namespace LeanLeggi.Codice.Scenari
open LeanLeggi.Codice

namespace PrimaCasa

/-- Revalued cadastral rent (TU redditi art. 39 c. 6). -/
def renditaRivalutata : Euro := ImposteRedditi.ParteA.renditaRivalutata 77922

def prezzo : Euro := 20000000

/-- The buyer's position: resident, no other house, declarations made. -/
def condizioni : Registro.Allegati.CondizioniNotaI :=
  { residenzaNelComune := true, dichiaraNessunaCasaNelComune := true, dichiaraNessunaCasaAgevolata := true }

def fatti : Registro.Allegati.FattiArt1 := { oggetto := .casaAbitazione false, condizioni }

/-- Step 1: prezzo-valore. -/
def base : Euro :=
  Collegamenti.baseCessioneC true true true .primaCasa renditaRivalutata (.a_traslativo prezzo)

theorem primaCasa_base : renditaRivalutata = 81818 ∧ base = 8999980 := by decide

/-- Registro of an art. 1 transfer: the tariff (with its floor), rounded to
the euro (art. 45 c. 1). -/
def registro (f : Registro.Allegati.FattiArt1) (b : Euro) : Option Euro :=
  (Registro.Allegati.impostaTariffa (.I_1 f) b).map Registro.arrotondaEuro

/-- Step 2. -/
theorem primaCasa_registro :
    Registro.Allegati.aliquotaI_1 fatti = (2, 100) ∧ registro fatti base = some 180000 := by decide

/-- Steps 3–4. -/
theorem primaCasa_connessi :
    Registro.Allegati.connessiI_1 .ipotecaria = .fissa 5000 ∧
    Registro.Allegati.connessiI_1 .catastale = .fissa 5000 ∧
    Registro.Allegati.connessiI_1 .bollo = .nonDovuta ∧
    Registro.Allegati.connessiI_1 .tasseIpotecarieCatastali = .nonDovuta := by decide

def totalePrivato : Euro := 180000 + 5000 + 5000

/-! ### Variant 2 -/

/-- Step 6: 4 %, with the nota I conditions computed by the registro encoding. -/
theorem primaCasa_iva :
    Collegamenti.Iva.aliquotaCasaC .altra condizioni true = 4 ∧
    Iva.imposta prezzo (Collegamenti.Iva.aliquotaCasaC .altra condizioni true) = 800000 := by decide

/-- Steps 7–9. -/
theorem primaCasa_iva_fisse :
    Registro.misuraArt44 { soggettaIva := true } false Registro.Allegati.fissa200 (2, 100) = .fissa 20000 ∧
    Registro.Allegati.misuraIpotecaria (.t1 true false) = .fissa 20000 ∧
    Registro.impostaCatastale { soggettoIva := true } prezzo = 20000 ∧
    Registro.Allegati.impostaVoce .I_1_2_a = 23000 := by decide

def totaleCostruttore : Euro := 800000 + 20000 + 20000 + 20000 + 23000

theorem primaCasa_totali : totalePrivato = 190000 ∧ totaleCostruttore = 883000 := by decide

/-! ### Resale within five years -/

def fattiOrdinari : Registro.Allegati.FattiArt1 := { oggetto := .casaAbitazione false }

theorem primaCasa_ordinaria :
    Registro.Allegati.aliquotaI_1 fattiOrdinari = (9, 100) ∧ registro fattiOrdinari base = some 810000 := by decide

/-- Ordinary and relieved registro + ipotecaria + catastale. -/
def ordinarie : Euro := 810000 + 5000 + 5000
def agevolate : Euro := totalePrivato

/-- Interest rate of the D.M. (input), 2.5 % a year in 1/10,000. -/
def tasso : Int := 250

/-- Step 11, variant 1: 6,300 + 2,460 + 157.50. -/
theorem primaCasa_decadenza_registro :
    Registro.Allegati.decadenzaPrimaCasa false true false = true ∧
    Sanzioni.decadenzaPrimaCasa ordinarie none = 246000 ∧
    Collegamenti.interessiMoraC tasso (ordinarie - agevolate) 1095 1460 = 15750 ∧
    Collegamenti.recuperoDecadenzaC false true false ordinarie agevolate false tasso 365 = 891750 := by decide

/-- Repurchase within a year: nothing is due. -/
theorem primaCasa_riacquisto :
    Collegamenti.recuperoDecadenzaC false true true ordinarie agevolate false tasso 365 = 0 := by decide

/-- Step 11, variant 2: 12,000 + 3,600 + 300. -/
theorem primaCasa_decadenza_iva :
    Collegamenti.Iva.recuperoII19C prezzo .altra true false true false = 1200000 ∧
    Collegamenti.recuperoDecadenzaC false true false
      (Iva.imposta prezzo (Collegamenti.Iva.aliquotaCasaC .altra {} true)) 800000 true tasso 365 = 1590000 := by
  decide

end PrimaCasa
end LeanLeggi.Codice.Scenari
