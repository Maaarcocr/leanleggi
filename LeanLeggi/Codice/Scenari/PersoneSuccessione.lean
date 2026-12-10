import LeanLeggi.Codice.Registro.CollegamentiA
import LeanLeggi.Codice.Registro.Allegato2
import LeanLeggi.Codice.Adempimenti.Art298_305
/-!
# Scenario: an estate of 1,000,000 euro left to two children

## Facts

* The deceased, resident in Italy, leaves two children as sole heirs in equal
  shares; no debts, no gifts in life, no reductions of art. 110.
* Estate: a dwelling (category A/2) with cadastral rent 1,000.00 euro, and
  bank deposits; total value 1,000,000 euro.
* Neither child meets the first-home conditions (variant: one does).

## Hand computation

1. **Value of the house.** TU adempimenti art. 299 c. 4 (by reference of
   c. 5, which bars rectification «per gli immobili … per i quali il reddito
   catastale … sia dichiarato in misura non inferiore» to the cadastral
   value): revalued rent 1,050.00 (TU redditi art. 39 c. 6) × 120 (letter f),
   «altri fabbricati») = **126,000.00**. Deposits 874,000.00, total
   1,000,000.00.
2. **Each child's share.** 500,000.00 net (art. 93 c. 1: «sul valore
   complessivo netto dei beni … devoluti» to each beneficiary).
3. **Succession tax.** TU registro art. 93 c. 1 a): «devoluti a favore del
   coniuge e dei parenti in linea retta … 4 per cento, da applicare sul valore
   complessivo netto eccedente, per ciascun beneficiario, 1.000.000 di euro»:
   500,000 < 1,000,000, so **0** for each.
4. **Ipotecaria.** Allegato 2 art. 1: «2 per cento» on the transcription of
   the succession (base: the value for succession tax, art. 72 cc. 1–2):
   2 % × 126,000 = **2,520**.
5. **Catastale.** Art. 79 c. 1: «imposta del 10 per mille sul valore»:
   **1,260**. Art. 84: both rounded to the euro, not below 200.
6. **Variant: one heir has the first-home conditions.** Allegato 2 art. 1
   note: «Le imposte ipotecaria e catastale sono applicate nella misura fissa
   di euro 200 per i trasferimenti della proprieta' di case di abitazione …
   derivanti da successioni o donazioni, quando, in capo al beneficiario
   ovvero, in caso di pluralita' di beneficiari, in capo ad almeno uno di
   essi, sussistano i requisiti»: **200 + 200**.
7. **Declaration.** Art. 112 c. 1 / 113 c. 8: an estate with immovables
   always needs the declaration.
8. **Contrast.** 3,000,000 euro to the same two children: each 1,500,000, 4 %
   of 500,000 = **20,000** each. 1,000,000 to a brother instead: art. 93 c. 1
   b), 6 % above 100,000 = **54,000**.

## Result against the model

All figures agreed with the encodings. The house's value for the succession
is not linked to art. 299 inside the model (art. 99 takes the market value as
an input, and the safe harbour of art. 299 c. 5 is a separate test): the
scenario computes the cadastral value with `valoreCatastale` and checks
`esenteDaRettifica`, but no wired variant joins them (the declaration of a
value at least equal to the cadastral one is a choice of the heirs, so the
market value stays an input).
-/
namespace LeanLeggi.Codice.Scenari
open LeanLeggi.Codice

namespace Successione

/-- Step 1. -/
def valoreCasa : Euro := Adempimenti.ParteB.valoreCatastale .altraAbitazioneOAltro 105000

theorem successione_casa :
    valoreCasa = 12600000 ∧
    Adempimenti.ParteB.esenteDaRettifica .altraAbitazioneOAltro 105000 valoreCasa false false (cessione := false)
      = true := by decide

def depositi : Euro := 100000000 - valoreCasa

/-- Step 2: the net value of each child's share. -/
def quota : Euro := (Registro.valoreImmobileSuccessione valoreCasa (25, 1000) (fun _ => 0) .pienaProprieta + depositi) / 2

theorem successione_quota : quota = 50000000 := by decide

/-- Step 3. -/
theorem successione_imposta :
    Registro.Collegamenti.impostaSuccessioneNettaC .lineaRetta quota false {} none = 0 := by decide

/-- Steps 4–5. -/
theorem successione_ipocatastali :
    Registro.Allegati.impostaIpotecariaVoce false valoreCasa (.t1 false false) = 252000 ∧
    Registro.impostaIpoCatastaleFinale (Registro.impostaCatastale {} valoreCasa) Registro.misuraFissaCatastale
      = 126000 := by decide

/-- Step 6. -/
theorem successione_primaCasa :
    Registro.Allegati.impostaIpotecariaVoce false valoreCasa (.t1 false true) = 20000 ∧
    Registro.Allegati.catastalePrimaCasaSuccessione = .fissa 20000 := by decide

/-- Step 7. -/
theorem successione_dichiarazione : Registro.Collegamenti.dichiarazioneDovutaC true 100000000 true = true := by decide

/-- Step 8. -/
theorem successione_confronto :
    Registro.Collegamenti.impostaSuccessioneNettaC .lineaRetta 150000000 false {} none = 2000000 ∧
    Registro.Collegamenti.impostaSuccessioneNettaC .fratelloSorella 100000000 false {} none = 5400000 := by decide

end Successione
end LeanLeggi.Codice.Scenari
