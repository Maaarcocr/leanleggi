import LeanLeggi.Codice.Scenari.ImpreseIres
import LeanLeggi.Codice.Adempimenti.CollegamentiB
import LeanLeggi.Codice.Collegamenti.AdempimentiRedditi
import LeanLeggi.Codice.Collegamenti.SanzioniGiustiziaA
/-!
# Scenario: assessment of an SRL for 100,000 euro more income

## Facts

"Alfa S.r.l." of `ImpreseIres` (variant A): IRES return for 2027 filed in
2028, declared net income 781,000 (reddito complessivo 1,081,000 less
300,000 of losses, all the stock), IRES 187,440. In 2033 the office finds
100,000 of undeclared revenue, without false documents or fraud (TU sanzioni
art. 27 c. 5 does not apply). Interest is left out of every total (its rate
is set outside these acts).

## Hand computation

1. **Term** (TU adempimenti art. 293 c. 1: «entro il 31 dicembre del quinto
   anno successivo a quello in cui e' stata presentata la dichiarazione»):
   **31 December 2033**; 2031 for a VAT subject tracing every payment above
   500 euro (c. 7). If the invitation to appear is for 15 November 2033,
   fewer than ninety days before the lapse, the term moves by 120 days to
   **30 April 2034** (art. 349 c. 2).
2. **Higher tax**: assessed net income 881,000, IRES 211,440 (TU redditi
   art. 86 c. 1); «maggiore imposta» (TU sanzioni art. 27 c. 7) **24,000**.
   No losses are left to offset (TU adempimenti art. 262 c. 4).
3. **Sanction** (art. 27 c. 3: «70 per cento della maggior imposta»):
   **16,800**. The c. 6 one-third cut needs a higher tax «inferiore al tre
   per cento dell'imposta … dichiarat[a]» (5,623.20): not met.
4. **Route A, acquiescence** (TU sanzioni art. 69-viciesnovies: «ridotte a
   un terzo», not below one third of the minimum): sanction **5,600**;
   total **29,600**; up to 8 quarterly instalments (TU adempimenti art. 360
   c. 2 → art. 353 c. 2).
5. **Route B, accertamento con adesione** at the same 100,000: sanction «un
   terzo del minimo» (art. 69-viciessepties) **5,600**, total **29,600**.
   Settled at 70,000: IRES 16,800, sanction 1/3 × 70 % × 16,800 =
   **3,920**, total **20,720**; at most 8 quarterly instalments (art. 353
   c. 2, sums not above 50,000), 2,590 each; settled (art. 354) only if the
   first is paid within twenty days of the act (art. 353 c. 1). After
   adhesion to the verbale (art. 69-viciessexies, «ridotta alla meta'»):
   2,800.
6. **Route C, appeal**. Value of the dispute (TU giustizia art. 57 c. 2:
   «l'importo del tributo al netto degli interessi e delle eventuali
   sanzioni») **24,000**: a panel, not the single judge (art. 49 c. 1, up to
   10,000), and a lawyer is needed (above 3,000). Provisional collection:
   one third of the tax after notice (TU versamenti art. 94 c. 1) **8,000**,
   no sanction; after a first-degree rejection two thirds (TU giustizia
   art. 126 c. 1 a)) less what was paid, **8,000** more, and two thirds of
   the sanction (c. 5) **11,200**; after a second-degree rejection the rest:
   **8,000** of tax and the full sanction. Lost: **40,800**. Conciliation
   (TU sanzioni art. 69-tricies, «quaranta … cinquanta … sessanta per cento
   del minimo»): at 100,000, **30,720 / 32,400 / 34,080** in first, second
   degree and Cassazione; settled at 80,000 in first degree: IRES 19,200 +
   40 % × 13,440 = **24,576**, payable in up to 8 instalments (art. 102
   c. 4 → art. 353).
7. **Ravvedimento before the notice**, after the draft act («schema di atto»,
   art. 6-bis L. 212/2000), with no adhesion request: one sixth of the
   minimum (TU sanzioni art. 14 c. 1 e)) **2,800**, total **26,800**.

| route | tax | sanction | total |
|---|---|---|---|
| ravvedimento after the draft act | 24,000 | 2,800 | 26,800 |
| adhesion to the verbale | 24,000 | 2,800 | 26,800 |
| acquiescence | 24,000 | 5,600 | 29,600 |
| adesione at 100,000 | 24,000 | 5,600 | 29,600 |
| adesione at 70,000 | 16,800 | 3,920 | 20,720 |
| conciliation 1st degree at 100,000 | 24,000 | 6,720 | 30,720 |
| conciliation 1st degree at 80,000 | 19,200 | 5,376 | 24,576 |
| conciliation 2nd degree / Cassazione | 24,000 | 8,400 / 10,080 | 32,400 / 34,080 |
| appeal lost | 24,000 | 16,800 | 40,800 |

### Variant: losses left (variant B of `ImpreseIres`)

Declared reddito 1,081,000, losses used 864,800 (the 80 % cap), 135,200
left. TU adempimenti art. 262 c. 4 lets the taxpayer offset earlier losses
«utilizzabili … ai sensi degli articoli 8 e 93»: art. 93 c. 1 allows 80 % of
1,181,000 = 944,800, so only **80,000** more; **20,000** stays taxable,
higher IRES 4,800, sanction 3,360. The unwired art. 262 c. 4 encoding, fed
the whole 135,200, would leave nothing taxable: the input had to be wired
(`AdempimentiRedditi.computoPerditeC`).

All the other steps agree with the model.
-/
namespace LeanLeggi.Codice.Scenari
open LeanLeggi.Codice
open LeanLeggi.Codice.ImposteRedditi


namespace ImpreseAccertamento

/-! ### Step 1: term -/

open Adempimenti.ParteB in
theorem acc_termine :
    termineAccertamento { caso := .ordinario, annoDichiarazione := 2028 } = ⟨2033, 12, 31⟩ ∧
    termineAccertamento { caso := .ordinario, annoDichiarazione := 2028, tracciabilitaOltre500 := true } =
      ⟨2031, 12, 31⟩ := by decide

open Adempimenti.ParteB in
theorem acc_proroga :
    prorogaDecadenzaAdesione ⟨2033, 11, 15⟩ ⟨2033, 12, 31⟩ = ⟨2034, 4, 30⟩ ∧
    prorogaDecadenzaAdesione ⟨2033, 9, 15⟩ ⟨2033, 12, 31⟩ = ⟨2033, 12, 31⟩ := by decide

/-! ### Step 2: higher tax -/

def maggiorReddito : Euro := 10000000
def impostaDichiarata : Euro := ParteB.A86.imposta ImpreseIres.imponibile
def impostaAccertata (m : Euro) : Euro := ParteB.A86.imposta (ImpreseIres.imponibile + m)

theorem acc_imposte : impostaDichiarata = 18744000 ∧ impostaAccertata maggiorReddito = 21144000 := by decide

theorem acc_maggioreImposta :
    Sanzioni.maggioreImposta (impostaAccertata maggiorReddito) impostaDichiarata = 2400000 := by decide

/-- No losses left: nothing to offset. -/
theorem acc_nessunaPerdita :
    LeanLeggi.Codice.Collegamenti.AdempimentiRedditi.computoPerditeC maggiorReddito 0
      ⟨ImpreseIres.redditoComplessivo, ImpreseIres.perditePregresse, 0, 100, false⟩ true = (10000000, 0, 0, 60) := by
  decide

/-! ### Step 3: sanction -/

def sanzione (m : Euro) : Euro :=
  Sanzioni.Collegamenti.infedeleDichiarazioneRedditiC (impostaAccertata m) impostaDichiarata

theorem acc_sanzione : sanzione maggiorReddito = 1680000 := by decide

theorem acc_nessunaRiduzioneC6 :
    Sanzioni.infedeleRedditiRidotta 2400000 0 impostaDichiarata 0 false false false false = none := by decide

/-! ### Route A: acquiescence -/

theorem acc_acquiescenza :
    Sanzioni.acquiescenza (sanzione maggiorReddito) (sanzione maggiorReddito) true = 560000 ∧
    2400000 + Sanzioni.acquiescenza (sanzione maggiorReddito) (sanzione maggiorReddito) true = 2960000 ∧
    Adempimenti.ParteB.maxRateAcquiescenza 2960000 = 8 := by decide

/-! ### Route B: adesione -/

theorem acc_adesionePiena :
    Sanzioni.sanzioneAdesione (sanzione maggiorReddito) false = some 560000 := by decide

def maggiorRedditoAdesione : Euro := 7000000

theorem acc_adesione70 :
    Sanzioni.maggioreImposta (impostaAccertata maggiorRedditoAdesione) impostaDichiarata = 1680000 ∧
    Sanzioni.sanzioneAdesione (sanzione maggiorRedditoAdesione) false = some 392000 := by decide

theorem acc_adesioneRate :
    Adempimenti.ParteB.maxRateAdesione 2072000 false = 8 ∧
    Collegamenti.SanzioniGiustizia.rateUguali 2072000 8 = List.replicate 8 259000 := by decide

theorem acc_perfezionamento :
    Adempimenti.ParteB.definizionePerfezionata ⟨2033, 12, 10⟩ (some ⟨2033, 12, 28⟩) = true ∧
    Adempimenti.ParteB.definizionePerfezionata ⟨2033, 12, 10⟩ (some ⟨2034, 1, 2⟩) = false := by decide

theorem acc_adesioneVerbale :
    Sanzioni.sanzioneAdesioneVerbale (sanzione maggiorReddito) false = some 280000 := by decide

/-! ### Route C: appeal -/

def atto : GiustiziaTributaria.AttoImpugnato := { tributo := 2400000, sanzioni := 1680000 }

theorem acc_valoreLite :
    GiustiziaTributaria.valoreLite atto = 2400000 ∧
    GiustiziaTributaria.monocratico atto = false ∧
    GiustiziaTributaria.difesaPersonaleAmmessa atto = false ∧
    GiustiziaTributaria.Collegamenti.composizioneAssegnataC .primo atto = .collegiale := by decide

open Collegamenti.SanzioniGiustizia in
theorem acc_riscossionePendente :
    importoDaVersareTributo 2400000 0 .pendentePrimo = 800000 ∧
    esecutivaSentenzaC 1680000 0 .pendentePrimo = 0 := by decide

open Collegamenti.SanzioniGiustizia in
theorem acc_rigettoPrimo :
    importoDaVersareTributo 2400000 800000 .rigettoPrimo = 800000 ∧
    esecutivaSentenzaC 1680000 0 .rigettoPrimo = 1120000 := by decide

open Collegamenti.SanzioniGiustizia in
theorem acc_rigettoSecondo :
    importoDaVersareTributo 2400000 1600000 (.sentenzaSecondo 2400000) = 800000 ∧
    esecutivaSentenzaC 1680000 0 (.sentenzaSecondo 1680000) = 1680000 := by decide

theorem acc_soccombenza : 2400000 + sanzione maggiorReddito = 4080000 := by decide

open Collegamenti.SanzioniGiustizia in
theorem acc_conciliazione :
    sommaDovutaConciliazioneC 2400000 0 (sanzione maggiorReddito) .primo = 3072000 ∧
    sommaDovutaConciliazioneC 2400000 0 (sanzione maggiorReddito) .secondo = 3240000 ∧
    sommaDovutaConciliazioneC 2400000 0 (sanzione maggiorReddito) .cassazione = 3408000 := by decide

open Collegamenti.SanzioniGiustizia in
theorem acc_conciliazione80 :
    Sanzioni.maggioreImposta (impostaAccertata 8000000) impostaDichiarata = 1920000 ∧
    sommaDovutaConciliazioneC 1920000 0 (sanzione 8000000) .primo = 2457600 ∧
    (rateizzazioneSecondoArt353C 2457600 8).isSome = true ∧
    (rateizzazioneSecondoArt353C 2457600 9).isSome = false := by decide

/-! ### Ravvedimento after the draft act -/

def fattiSchema : Sanzioni.FattiRavvedimento :=
  { constatata := false, accessiNoti := false, tributoEntrate := true, tributoDoganeAccise := false,
    notificaLiquidazioneOAccertamento := false, soloMancatoPagamento := false, giorniDallaViolazione := 1800,
    giorniDalTermineDichiarazione := some 1800, entroTermineDichiarazioneAnno := false, dichiarazionePeriodica := true,
    schemaAttoComunicato := true, verbaleConstatazione := false, schemaRelativoAlVerbale := false,
    istanzaAdesione := false, adesioneAlVerbale := false, esclusaLetteraF := false }

theorem acc_ravvedimentoSchema :
    (Sanzioni.riduzioneRavvedimento fattiSchema).map (Sanzioni.frazione (sanzione maggiorReddito)) = some 280000 := by
  decide

/-- Asking for adesione closes letter e): ravvedimento is no longer reduced
by it. -/
theorem acc_ravvedimentoConIstanza :
    Sanzioni.riduzioneRavvedimento { fattiSchema with istanzaAdesione := true } = none := by decide

/-! ### Variant: losses left -/

def perditeB : LeanLeggi.Codice.Collegamenti.AdempimentiRedditi.PerditeAccertamento :=
  ⟨ImpreseIres.redditoComplessivo, 86480000, 13520000, 100, false⟩

theorem accB_perdite : LeanLeggi.Codice.Collegamenti.AdempimentiRedditi.perditePregresseUtilizzabili perditeB maggiorReddito = 8000000 := by decide

theorem accB_computo :
    LeanLeggi.Codice.Collegamenti.AdempimentiRedditi.computoPerditeC maggiorReddito 0 perditeB true = (2000000, 0, 8000000, 60) := by decide

theorem accB_imposta :
    ParteB.A86.imposta 2000000 = 480000 ∧ Sanzioni.infedeleDichiarazioneRedditi 480000 = 336000 := by decide

/-- Fed the whole stock, the unwired encoding offsets all of the increase. -/
theorem accB_senzaTetto :
    Adempimenti.ParteB.computoPerdite maggiorReddito 0 13520000 true = (0, 0, 10000000, 60) := by decide

end ImpreseAccertamento
end LeanLeggi.Codice.Scenari
