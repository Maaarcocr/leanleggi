import LeanLeggi.Codice.Base
/-!
# D.P.R. 435/2001 and D.L. 3/2020: shared vocabulary

Calendar dates for the payment terms of D.P.R. 435/2001 art. 17 («entro il 30
giugno», «entro l'ultimo giorno del sesto mese successivo», «entro il
trentesimo giorno successivo») and small helpers. Money in euro cents.
The date arithmetic is the same as in `Codice/Adempimenti/VocabolarioA`
(Hinnant's day number), redefined here so that the act files import only
`Codice.Base`.
-/
namespace LeanLeggi.Codice.Dpr435Dl3
open LeanLeggi.Codice

/-- Whole euros to cents. -/
def euro (n : Int) : Euro := n * 100

/-- Amount «rapportato al periodo di lavoro»: `giorni` days out of
`giorniAnno`, truncated. -/
def proRata (importo : Euro) (giorni giorniAnno : Int) : Euro :=
  if giorniAnno = 0 then 0 else importo * giorni / giorniAnno

/-- Sum of a list of amounts. -/
def somma (xs : List Euro) : Euro := xs.foldl (· + ·) 0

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

def bisestile (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def giorniMese (y m : Nat) : Nat :=
  match m with
  | 2 => if bisestile y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Day number (days since 1 March of year 0). -/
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

/-- `n` days after `d` («entro il trentesimo giorno successivo»). -/
def Data.piuGiorni (d : Data) (n : Nat) : Data := Data.ofOrdinale (d.ordinale + n)

/-- Last day of the `k`-th month after the month of `d` (k = 0: the month of
`d` itself). «entro l'ultimo giorno del sesto mese successivo a quello di
chiusura» is `fineMeseDopo chiusura 6`. -/
def fineMeseDopo (d : Data) (k : Nat) : Data :=
  let t := d.mese - 1 + k
  let y := d.anno + t / 12
  let m := t % 12 + 1
  ⟨y, m, giorniMese y m⟩

/-- Act done on or before a deadline. -/
def entro (atto scadenza : Data) : Bool := atto.leB scadenza

theorem fineMeseDopo_esempio : fineMeseDopo ⟨2026, 12, 31⟩ 6 = ⟨2027, 6, 30⟩ := by decide
theorem piuGiorni_esempio : (Data.mk 2027 6 30).piuGiorni 30 = ⟨2027, 7, 30⟩ := by decide

end LeanLeggi.Codice.Dpr435Dl3
