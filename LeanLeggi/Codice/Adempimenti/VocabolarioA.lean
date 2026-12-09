import LeanLeggi.Codice.Base
/-!
# TU adempimenti e accertamento (D.Lgs. 141/2026): shared vocabulary (artt. 1–180)

Calendar dates and deadline helpers used across the files of this act.
Deadlines in the code are given in days, months or as fixed calendar dates
(«entro il 16 marzo di ciascun anno»); they are rendered with `Data`.
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-- A calendar date (Gregorian). `mese` is 1–12. -/
structure Data where
  anno : Nat
  mese : Nat
  giorno : Nat
  deriving DecidableEq, Repr

/-- Lexicographic key: earlier dates have smaller keys. -/
def Data.chiave (d : Data) : Nat := d.anno * 10000 + d.mese * 100 + d.giorno

/-- `a` is on or before `b`. -/
def Data.leB (a b : Data) : Bool := a.chiave ≤ b.chiave
/-- `a` is strictly before `b`. -/
def Data.ltB (a b : Data) : Bool := a.chiave < b.chiave

def bisestile (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def giorniMese (y m : Nat) : Nat :=
  match m with
  | 2 => if bisestile y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Day number (days since 1 March of year 0), Hinnant's algorithm on `Nat`. -/
def Data.ordinale (d : Data) : Nat :=
  let y := if d.mese ≤ 2 then d.anno - 1 else d.anno
  let era := y / 400
  let yoe := y % 400
  let mp := (d.mese + 9) % 12
  let doy := (153 * mp + 2) / 5 + d.giorno - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe

/-- Inverse of `Data.ordinale`. -/
def Data.ofOrdinale (z : Nat) : Data :=
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let g := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400
  ⟨if m ≤ 2 then y + 1 else y, m, g⟩

/-- `n` days after `d`. -/
def Data.piuGiorni (d : Data) (n : Nat) : Data := Data.ofOrdinale (d.ordinale + n)

/-- `n` days before `d`. -/
def Data.menoGiorni (d : Data) (n : Nat) : Data := Data.ofOrdinale (d.ordinale - n)

/-- `n` months after `d` (day clamped to the end of the target month). -/
def Data.piuMesi (d : Data) (n : Nat) : Data :=
  let t := d.mese - 1 + n
  let y := d.anno + t / 12
  let m := t % 12 + 1
  ⟨y, m, min d.giorno (giorniMese y m)⟩

/-- Days elapsed from `a` to `b` (0 if `b` precedes `a`). -/
def giorniTra (a b : Data) : Nat := b.ordinale - a.ordinale

/-- Act done on or before a deadline. -/
def entro (atto scadenza : Data) : Bool := atto.leB scadenza

/-- Act done within `n` days of an event. -/
def entroGiorni (evento atto : Data) (n : Nat) : Bool := entro atto (evento.piuGiorni n)

/-- Act done within `n` months of an event. -/
def entroMesi (evento atto : Data) (n : Nat) : Bool := entro atto (evento.piuMesi n)

/-- A fixed annual deadline «entro il `g` `m` di ciascun anno». -/
def scadenzaAnnua (anno m g : Nat) : Data := ⟨anno, m, g⟩

/-- Last day of the month containing `d`. -/
def Data.fineMese (d : Data) : Data := ⟨d.anno, d.mese, giorniMese d.anno d.mese⟩

theorem piuGiorni_esempio : (Data.mk 2026 12 20).piuGiorni 15 = ⟨2027, 1, 4⟩ := by decide
theorem piuMesi_esempio : (Data.mk 2026 8 31).piuMesi 6 = ⟨2027, 2, 28⟩ := by decide

/-- Who receives a communication under the code. -/
inductive Destinatario
  | anagrafeTributaria | agenziaEntrate | amministrazioneFinanziaria
  | guardiaDiFinanza | comune | contribuente
  deriving DecidableEq, Repr

/-- Generic shape of a data-transmission obligation: who sends what to whom,
by when, and whether it must be telematic. -/
structure Comunicazione where
  destinatario : Destinatario
  /-- deadline, if fixed by the code -/
  scadenza : Option Data := none
  /-- «esclusivamente per via telematica» -/
  soloTelematica : Bool := false
  deriving Repr

/-- A communication is duly made when sent by its deadline (if any) and, if
required, telematically. -/
def Comunicazione.adempiuta (c : Comunicazione) (inviata : Option Data) (telematica : Bool) : Bool :=
  match inviata with
  | none => false
  | some d => (c.scadenza.all fun s => entro d s) && (!c.soloTelematica || telematica)

end LeanLeggi.Codice.Adempimenti
