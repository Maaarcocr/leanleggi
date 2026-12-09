import LeanLeggi.Codice.Base
/-!
# TU adempimenti e accertamento (D.Lgs. 141/2026): shared vocabulary for artt. 181–end

Calendar dates and deadline arithmetic used by the rules on cooperation,
assessment terms, notifications and settlement.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-- A calendar date. -/
structure Data where
  anno : Int
  mese : Nat
  giorno : Nat
  deriving DecidableEq, Repr

namespace Data

/-- Leap year (Gregorian). -/
def bisestile (a : Int) : Bool := (a % 4 == 0 && a % 100 != 0) || a % 400 == 0

/-- Days in month `m` of year `a`. -/
def giorniMese (a : Int) (m : Nat) : Nat :=
  match m with
  | 2 => if bisestile a then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Day number (days from 1 March of year 0, proleptic Gregorian). -/
def toGiorno (d : Data) : Giorno :=
  let y : Int := if d.mese ≤ 2 then d.anno - 1 else d.anno
  let m : Int := if d.mese ≤ 2 then d.mese + 9 else d.mese - 3
  let era := (if y ≥ 0 then y else y - 399) / 400
  let yoe := y - era * 400
  let doy := (153 * m + 2) / 5 + d.giorno - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe

/-- Inverse of `toGiorno`. -/
def ofGiorno (z : Giorno) : Data :=
  let era := (if z ≥ 0 then z else z - 146096) / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  { anno := if m ≤ 2 then y + 1 else y, mese := m.toNat, giorno := d.toNat }

def le (a b : Data) : Bool := a.toGiorno ≤ b.toGiorno
def lt (a b : Data) : Bool := a.toGiorno < b.toGiorno

/-- `d` plus `n` days. -/
def addGiorni (d : Data) (n : Int) : Data := ofGiorno (d.toGiorno + n)

/-- `d` plus `n` months, clamped to the last day of the target month
(civil computation «a mesi», art. 2963 c.c.). -/
def addMesi (d : Data) (n : Nat) : Data :=
  let t := d.mese - 1 + n
  let a := d.anno + (t / 12 : Nat)
  let m := t % 12 + 1
  { anno := a, mese := m, giorno := min d.giorno (giorniMese a m) }

def addAnni (d : Data) (n : Nat) : Data := addMesi d (12 * n)

/-- 31 December of year `a`. -/
def fineAnno (a : Int) : Data := ⟨a, 12, 31⟩

/-- Days from `a` to `b` (positive if `b` is later). -/
def giorniTra (a b : Data) : Int := b.toGiorno - a.toGiorno

/-- Day of week, 0 = Monday … 6 = Sunday. -/
def giornoSettimana (d : Data) : Nat := ((d.toGiorno + 2) % 7).toNat

end Data

theorem data_roundtrip : Data.ofGiorno (Data.toGiorno ⟨2026, 12, 9⟩) = ⟨2026, 12, 9⟩ := by decide
theorem data_mercoledi : Data.giornoSettimana ⟨2026, 12, 9⟩ = 2 := by decide
theorem data_addMesi : Data.addMesi ⟨2026, 1, 31⟩ 1 = ⟨2026, 2, 28⟩ := by decide

/-- A time limit, with the event it runs from. -/
structure Termine where
  decorrenza : Data
  giorni : Option Nat := none
  mesi : Option Nat := none
  deriving Repr

def Termine.scadenza (t : Termine) : Data :=
  match t.giorni, t.mesi with
  | some g, _ => t.decorrenza.addGiorni g
  | none, some m => t.decorrenza.addMesi m
  | none, none => t.decorrenza

/-- Done within the time limit. -/
def entro (t : Termine) (atto : Data) : Bool := atto.le t.scadenza

/-- `x` divided by `d`, rounded up (used for instalments). -/
def divCeil (x : Int) (d : Int) : Int := (x + d - 1) / d

end LeanLeggi.Codice.Adempimenti.ParteB
