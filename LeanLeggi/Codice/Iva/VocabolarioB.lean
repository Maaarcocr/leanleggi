import LeanLeggi.Codice.Base
/-!
# TU IVA (D.Lgs. 10/2026): shared vocabulary for artt. 86–171

Calendar dates, month arithmetic and deadlines used by the files
`Art086_*` … `Art158_*`. Amounts are `Euro` (cents) from `Base.lean`.
-/
namespace LeanLeggi.Codice.Iva.ParteB
open LeanLeggi.Codice

/-- Euro amount from whole euro. -/
def euro (n : Int) : Euro := n * 100

/-- A calendar date (proleptic Gregorian). -/
structure Data where
  anno : Int
  mese : Nat
  giorno : Nat
  deriving DecidableEq, Repr

/-- Days since 1970-01-01 (H. Hinnant's `days_from_civil`). -/
def Data.toGiorno (d : Data) : Giorno :=
  let y : Int := if d.mese ≤ 2 then d.anno - 1 else d.anno
  let era : Int := (if y ≥ 0 then y else y - 399) / 400
  let yoe : Int := y - era * 400
  let m : Int := d.mese
  let mp : Int := if m > 2 then m - 3 else m + 9
  let doy : Int := (153 * mp + 2) / 5 + d.giorno - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

instance : LE Data := ⟨fun a b => a.toGiorno ≤ b.toGiorno⟩
instance (a b : Data) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.toGiorno ≤ b.toGiorno))
instance : LT Data := ⟨fun a b => a.toGiorno < b.toGiorno⟩
instance (a b : Data) : Decidable (a < b) := inferInstanceAs (Decidable (a.toGiorno < b.toGiorno))

def bisestile (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def giorniNelMese (y : Int) (m : Nat) : Nat :=
  match m with
  | 2 => if bisestile y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- A month of a year (mese 1–12). -/
structure Mese where
  anno : Int
  mese : Nat
  deriving DecidableEq, Repr

def Data.meseDi (d : Data) : Mese := ⟨d.anno, d.mese⟩

/-- `m` plus `k` months. -/
def Mese.add (m : Mese) (k : Nat) : Mese :=
  let t : Int := m.anno * 12 + (m.mese - 1 : Int) + k
  ⟨t / 12, (t % 12).toNat + 1⟩

/-- Day `g` of month `m` (clamped to the month's length). -/
def Mese.giorno (m : Mese) (g : Nat) : Data := ⟨m.anno, m.mese, min g (giorniNelMese m.anno m.mese)⟩

def Mese.ultimoGiorno (m : Mese) : Data := ⟨m.anno, m.mese, giorniNelMese m.anno m.mese⟩

/-- «entro il giorno g del mese successivo» (or k-th following month). -/
def giornoDelMeseSuccessivo (d : Data) (g : Nat) (k : Nat := 1) : Data := (d.meseDi.add k).giorno g

/-- Date `d` plus `n` days. -/
def Data.addGiorni (d : Data) (n : Int) : Data :=
  -- civil_from_days
  let z := d.toGiorno + n + 719468
  let era := (if z ≥ 0 then z else z - 146096) / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let dd := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  ⟨if m ≤ 2 then y + 1 else y, m.toNat, dd.toNat⟩

/-- Date plus `k` months (same day, clamped). -/
def Data.addMesi (d : Data) (k : Nat) : Data := (d.meseDi.add k).giorno d.giorno

/-- Date plus `k` years. -/
def Data.addAnni (d : Data) (k : Nat) : Data := ⟨d.anno + k, d.mese, min d.giorno (giorniNelMese (d.anno + k) d.mese)⟩

/-- 31 December of year `y`. -/
def fineAnno (y : Int) : Data := ⟨y, 12, 31⟩

/-- Quarter (1–4) of a month. -/
def trimestreDi (m : Nat) : Nat := (m + 2) / 3

/-- Last month of quarter `t`. -/
def ultimoMeseTrimestre (t : Nat) : Nat := 3 * t

/-- `d` falls within [a, b]. -/
def Data.entro (d a b : Data) : Bool := decide (a ≤ d) && decide (d ≤ b)

/-- The parties to a supply. -/
inductive Parte | cedentePrestatore | cessionarioCommittente
  deriving DecidableEq, Repr

/-- Periodicity of IVA settlements. -/
inductive Periodicita | mensile | trimestrale
  deriving DecidableEq, Repr

theorem toGiorno_epoch : (Data.mk 1970 1 1).toGiorno = 0 := by decide
theorem addGiorni_ex : (Data.mk 2026 12 25).addGiorni 10 = ⟨2027, 1, 4⟩ := by decide
theorem mese_add_ex : (Mese.mk 2026 12).add 1 = ⟨2027, 1⟩ := by decide

end LeanLeggi.Codice.Iva.ParteB
