import LeanLeggi.Codice.Registro.Allegato1
import LeanLeggi.Codice.Registro.Art099_111
/-!
# TU imposta di registro — Allegato 4: prospetto dei coefficienti

Coefficients by age of the beneficiary, for life annuities and usufruct (TU
artt. 50 c. 2 c), 52, 99, 102). The prospetto stops at 99 years: for older
persons it gives no coefficient (`none`), see `AnomalieAllegati`.
-/
namespace LeanLeggi.Codice.Registro.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.Registro

/-- @fonte tu_registro all.4 fascia.0-20
@fonte tu_registro all.4 fascia.21-30
@fonte tu_registro all.4 fascia.31-40
@fonte tu_registro all.4 fascia.41-45
@fonte tu_registro all.4 fascia.46-50
@fonte tu_registro all.4 fascia.51-53
@fonte tu_registro all.4 fascia.54-56
@fonte tu_registro all.4 fascia.57-60
@fonte tu_registro all.4 fascia.61-63
@fonte tu_registro all.4 fascia.64-66
@fonte tu_registro all.4 fascia.67-69
@fonte tu_registro all.4 fascia.70-72
@fonte tu_registro all.4 fascia.73-75
@fonte tu_registro all.4 fascia.76-78
@fonte tu_registro all.4 fascia.79-82
@fonte tu_registro all.4 fascia.83-86
@fonte tu_registro all.4 fascia.87-92
@fonte tu_registro all.4 fascia.93-99
«Prospetto dei coefficienti — Eta' del beneficiario / Coefficienti: da 0 a
20: 38; da 21 a 30: 36; da 31 a 40: 34; da 41 a 45: 32; da 46 a 50: 30; da 51
a 53: 28; da 54 a 56: 26; da 57 a 60: 24; da 61 a 63: 22; da 64 a 66: 20; da
67 a 69: 18; da 70 a 72: 16; da 73 a 75: 14; da 76 a 78: 12; da 79 a 82: 10;
da 83 a 86: 8; da 87 a 92: 6; da 93 a 99: 4». Rows (from, to, coefficient). -/
def prospettoCoefficienti : List (Nat × Nat × Int) :=
  [(0, 20, 38), (21, 30, 36), (31, 40, 34), (41, 45, 32), (46, 50, 30), (51, 53, 28),
   (54, 56, 26), (57, 60, 24), (61, 63, 22), (64, 66, 20), (67, 69, 18), (70, 72, 16),
   (73, 75, 14), (76, 78, 12), (79, 82, 10), (83, 86, 8), (87, 92, 6), (93, 99, 4)]

/-- The coefficient for an age, `none` beyond the prospetto. -/
def coefficienteAllegato4 (eta : Nat) : Option Int :=
  (prospettoCoefficienti.find? fun (da, a, _) => da ≤ eta && eta ≤ a).map (·.2.2)

/-- Coefficient as a total function for the article encodings, which take
`Nat → Int`; only used where `coefficienteAllegato4` is `some`. -/
def coefficiente (eta : Nat) : Int := (coefficienteAllegato4 eta).getD 0

/-! @nonnormativo tu_registro all.4 nota «Il prospetto era gia' in vigore per l'imposta di registro, dal 1° gennaio 2024 … esteso anche all'imposta sulle successioni e donazioni» (historical note) -/

/-- The age the valuation of an annuity uses, if any. -/
def etaRendita : Rendita → Option Nat
  | .vitalizia e => some e
  | .determinataConCessazione _ e => some e
  | _ => none

/-- Whether the prospetto covers the annuity. -/
def copertaDalProspetto (r : Rendita) : Bool :=
  match etaRendita r with
  | some e => (coefficienteAllegato4 e).isSome
  | none => true

/-! ## Wiring into the articles -/

/-- TU art. 50 c. 2 with allegato 4 and the 40× multiple (registro). `none`
when the age is beyond the prospetto. -/
def valoreRenditaRegistro (annualita : Euro) (saggioLegale : Aliquota) (r : Rendita) : Option Euro :=
  if copertaDalProspetto r then
    some (valoreRendita annualita saggioLegale multiploRenditaPerpetua coefficiente r)
  else none

/-- TU art. 52 c. 1 with allegato 4: usufruct and bare ownership (registro). -/
def valoreUsufruttoRegistro (pienaProprieta : Euro) (saggioLegale : Aliquota) (r : Rendita) : Option Euro :=
  if copertaDalProspetto r then
    some (valoreUsufrutto pienaProprieta saggioLegale multiploRenditaPerpetua coefficiente r)
  else none

def valoreNudaProprietaRegistro (pienaProprieta : Euro) (saggioLegale : Aliquota) (r : Rendita) :
    Option Euro :=
  (valoreUsufruttoRegistro pienaProprieta saggioLegale r).map (pienaProprieta - ·)

/-- TU art. 102 c. 1 with allegato 4 (successions and gifts). -/
def valoreRenditaSuccessioneAll4 (annualita : Euro) (saggio : Aliquota) (r : Rendita) : Option Euro :=
  if copertaDalProspetto r then some (valoreRenditaEreditaria annualita saggio coefficiente r) else none

/-- TU art. 99 c. 1 with allegato 4 (immovables in a succession). -/
def valoreImmobileSuccessioneAll4 (valoreVenale : Euro) (saggio : Aliquota) (d : DirittoImmobile) :
    Option Euro :=
  match d with
  | .usufruttoUsoAbitazione r =>
      if copertaDalProspetto r then some (valoreImmobileSuccessione valoreVenale saggio coefficiente d) else none
  | _ => some (valoreImmobileSuccessione valoreVenale saggio coefficiente d)

/-! ## Content checks -/

theorem coeff65 : coefficienteAllegato4 65 = some 20 := by decide
theorem coeff20e21 : coefficienteAllegato4 20 = some 38 ∧ coefficienteAllegato4 21 = some 36 := by decide

/-- Usufruct for a 65-year-old on a 100,000 euro house, legal rate 2.5 %:
annuity 2,500 × 20 = 50,000 euro; bare ownership 50,000 euro. -/
theorem usufrutto65 :
    valoreUsufruttoRegistro (euro 100000) (25, 1000) (.vitalizia 65) = some (euro 50000)
    ∧ valoreNudaProprietaRegistro (euro 100000) (25, 1000) (.vitalizia 65) = some (euro 50000) := by
  decide

/-- The coefficients fall with age (each row lower than the previous one). -/
theorem decrescenti :
    (prospettoCoefficienti.zip prospettoCoefficienti.tail).all
      (fun (p, q) => q.2.2 < p.2.2 && q.1 == p.2.1 + 1) = true := by decide

end LeanLeggi.Codice.Registro.Allegati
