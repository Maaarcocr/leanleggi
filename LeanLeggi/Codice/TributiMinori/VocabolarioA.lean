import LeanLeggi.Codice.Base
/-!
# TU tributi erariali minori (D.Lgs. 174/2024): shared vocabulary

Calendar dates, absolute months, rates in basis points and euro rounding,
used across the files of `LeanLeggi/Codice/TributiMinori/`.
-/
namespace LeanLeggi.Codice.TributiMinori
open LeanLeggi.Codice

/-- A rate in basis points (1/10000): 12,5 per cento = 1250, 0,05 per cento = 5. -/
abbrev PuntiBase := Int

/-- Apply a rate in basis points to an amount (truncated). -/
def applicaPB (base : Euro) (aliq : PuntiBase) : Euro := pct base aliq 10000

/-- An absolute month: `anno * 12 + (mese - 1)`. -/
abbrev MeseAss := Nat

def meseAss (anno mese : Nat) : MeseAss := anno * 12 + (mese - 1)
def annoDi (m : MeseAss) : Nat := m / 12
/-- Month of the year, 1..12. -/
def meseDi (m : MeseAss) : Nat := m % 12 + 1

def bisestile (anno : Nat) : Bool := anno % 4 == 0 && (anno % 100 != 0 || anno % 400 == 0)

/-- Last day of a month. -/
def ultimoGiorno (anno mese : Nat) : Nat :=
  match mese with
  | 2 => if bisestile anno then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- A calendar date. -/
structure Data where
  anno : Nat
  mese : Nat
  giorno : Nat
  deriving DecidableEq, Repr

namespace Data
/-- Order key (lexicographic on year, month, day). -/
def chiave (d : Data) : Nat := d.anno * 10000 + d.mese * 100 + d.giorno
/-- `a` is not later than `b`. -/
def le (a b : Data) : Bool := a.chiave ≤ b.chiave
def lt (a b : Data) : Bool := a.chiave < b.chiave
def mAss (d : Data) : MeseAss := meseAss d.anno d.mese
/-- Same day `k` months later (the day number is kept; calendar overflow is
not normalised, which is harmless for comparisons). -/
def piuMesi (d : Data) (k : Nat) : Data :=
  let m := d.mAss + k
  ⟨annoDi m, meseDi m, d.giorno⟩
end Data

/-- Rounding of an amount due to the whole euro: up if the cents are 50 or
more, down otherwise (amounts in cents, non-negative). -/
def arrotondaEuro (x : Euro) : Euro :=
  if x ≥ 0 then (x + 50) / 100 * 100 else -((-x + 50) / 100 * 100)

/-- Sum of a list of amounts. -/
def somma (xs : List Euro) : Euro := xs.foldl (· + ·) 0

end LeanLeggi.Codice.TributiMinori
