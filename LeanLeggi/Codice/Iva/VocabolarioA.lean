import LeanLeggi.Codice.Base
/-!
# TU IVA (D.Lgs. 10/2026): vocabulary shared by the files for artt. 1–85
-/
namespace LeanLeggi.Codice.Iva
open LeanLeggi.Codice

/-- The four kinds of operations the tax applies to (art. 1, art. 8). -/
inductive TipoOperazione
  | cessioneBeni | prestazioneServizi | importazione | acquistoIntraUE
  deriving DecidableEq, Repr

/-- Where something is located for IVA purposes (art. 2 c. 1 a)–c)). -/
inductive Luogo
  /-- «territorio dello Stato» (art. 2 c. 1 a)) -/
  | italia
  /-- another member state, inside the EU territory of art. 2 c. 1 b) -/
  | altroStatoUE
  /-- third country or third territory (including the excluded territories) -/
  | terzo
  deriving DecidableEq, Repr

/-- How an operation is treated. -/
inductive Regime
  | imponibile | nonImponibile | esente | fuoriCampo
  deriving DecidableEq, Repr

/-- Status of the counterparty for place-of-supply rules (B2B / B2C). -/
inductive Committente
  | soggettoPassivo | nonSoggettoPassivo
  deriving DecidableEq, Repr

/-- A day count (days are `Giorno := Int` in `Base`). -/
abbrev Giorni := Int

/-- A month index, counted from an arbitrary origin (month `m`, year `m / 12`). -/
abbrev Mese := Int

/-- Sum of a list of amounts. -/
def somma (xs : List Euro) : Euro := xs.foldl (· + ·) 0

/-- Tax on base `base` at an integer percent rate (`imposta b 22` = 22 % of b). -/
def imposta (base : Euro) (aliquotaPct : Int) : Euro := pct base aliquotaPct 100

end LeanLeggi.Codice.Iva
