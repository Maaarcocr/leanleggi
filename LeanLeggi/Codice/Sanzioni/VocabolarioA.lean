import LeanLeggi.Codice.Base
/-!
# TU sanzioni tributarie (D.Lgs. 173/2024): shared vocabulary

Used by every file under `LeanLeggi/Codice/Sanzioni/`.

* A sanction provided by law is an interval (`Forbice`) of euro cents: a
  fixed sanction is a degenerate interval, a proportional one is computed from
  a base (tax not paid, tax evaded, consideration not invoiced, ...).
* Fractions are pairs `(num, den)` of integers.
* Dates are calendar triples (`Data`); spans are counted in days or months as
  numbers, as in the text.
* Criminal penalties (Titolo II) are intervals of months of imprisonment.
-/
namespace LeanLeggi.Codice.Sanzioni
open LeanLeggi.Codice

/-- A fraction `(num, den)`. -/
abbrev Frazione := Int × Int

/-- Apply a fraction to an amount (truncated). -/
def frazione (x : Euro) (f : Frazione) : Euro := pct x f.1 f.2

/-- `euro n` = n euro, in cents. -/
def euro (n : Int) : Euro := n * 100

/-- A range of pecuniary sanction, in euro cents. -/
structure Forbice where
  min : Euro
  max : Euro
  deriving Repr, DecidableEq

namespace Forbice
/-- Fixed sanction. -/
def fissa (x : Euro) : Forbice := ⟨x, x⟩
/-- From `a` to `b` euro. -/
def euri (a b : Int) : Forbice := ⟨euro a, euro b⟩
/-- `x` is a lawful amount within the range. -/
def contiene (f : Forbice) (x : Euro) : Bool := decide (f.min ≤ x) && decide (x ≤ f.max)
/-- Scale both ends by a fraction. -/
def scala (f : Forbice) (q : Frazione) : Forbice := ⟨frazione f.min q, frazione f.max q⟩
/-- Proportional range: from `a` to `b` (fractions) of `base`. -/
def proporzionale (base : Euro) (a b : Frazione) : Forbice := ⟨frazione base a, frazione base b⟩
/-- «con un minimo di» `m`: both ends at least `m`. -/
def conMinimo (f : Forbice) (m : Euro) : Forbice := ⟨Max.max f.min m, Max.max f.max m⟩
/-- Sum of two ranges (two sanctions that add up). -/
def somma (f g : Forbice) : Forbice := ⟨f.min + g.min, f.max + g.max⟩
/-- Higher of two ranges, pointwise. -/
def maggiore (f g : Forbice) : Forbice := ⟨Max.max f.min g.min, Max.max f.max g.max⟩
end Forbice

/-- A calendar date. -/
structure Data where
  anno : Nat
  mese : Nat
  giorno : Nat
  deriving Repr, DecidableEq

namespace Data
/-- Lexicographic order: `a` not later than `b`. -/
def le (a b : Data) : Bool :=
  decide (a.anno < b.anno) || (a.anno == b.anno &&
    (decide (a.mese < b.mese) || (a.mese == b.mese && decide (a.giorno ≤ b.giorno))))
/-- 31 December of year `a`. -/
def fineAnno (a : Nat) : Data := ⟨a, 12, 31⟩
end Data

/-- `giorni ≤ termine`: an act done `giorni` days after the starting event is
within a deadline of `termine` days. -/
def entroGiorni (giorni termine : Nat) : Bool := decide (giorni ≤ termine)

/-- Interest accrued day by day at an annual rate `tasso` (fraction) on a
capital, for `giorni` days (365-day year). -/
def interessiGiornalieri (capitale : Euro) (tasso : Frazione) (giorni : Nat) : Euro :=
  capitale * tasso.1 * giorni / (tasso.2 * 365)

/-- Subjective element of the violation (art. 4). -/
inductive Elemento
  | dolo | colpaGrave | colpaLieve | nessuno
  deriving DecidableEq, Repr

/-- Imprisonment range in months (Titolo II). -/
structure Reclusione where
  minMesi : Nat
  maxMesi : Nat
  deriving Repr, DecidableEq

namespace Reclusione
/-- From `a` to `b` years. -/
def anni (a b : Nat) : Reclusione := ⟨12 * a, 12 * b⟩
/-- Scale both ends by `n/d` (months, truncated). -/
def scala (r : Reclusione) (n d : Nat) : Reclusione := ⟨r.minMesi * n / d, r.maxMesi * n / d⟩
end Reclusione

/-- «del `n` per cento di `base`, con un minimo di euro `m`». -/
def percentualeConMinimo (base : Euro) (n : Int) (minimo : Euro) : Euro :=
  max (pct base n 100) minimo

/-- «aumentata dalla meta' al doppio»: from 1.5× to 2×. -/
def dallaMetaAlDoppio (s : Euro) : Forbice := ⟨s + s / 2, 2 * s⟩

/-- «ridotta di un terzo»: two thirds remain. -/
def ridottaDiUnTerzo (s : Euro) : Euro := s - s / 3

/-- @fonte tu_sanzioni 38 1
Late or omitted direct payment (advances, periodic, balance): «sanzione
amministrativa pari al 25 per cento di ogni importo non versato»; for
payments made «con un ritardo non superiore a novanta giorni» it is halved;
«con un ritardo non superiore a quindici giorni» it is further reduced «a un
quindicesimo per ciascun giorno di ritardo» (art. 14 aside). `giorniRitardo =
none` means never paid. Used by many other articles («la sanzione prevista
dall'articolo 38, comma 1»). -/
def sanzioneArt38c1 (nonVersato : Euro) (giorniRitardo : Option Nat := none) : Euro :=
  match giorniRitardo with
  | none => pct nonVersato 25 100
  | some g =>
    if g ≤ 15 then nonVersato * 25 * g / (100 * 2 * 15)
    else if g ≤ 90 then nonVersato * 25 / (100 * 2)
    else pct nonVersato 25 100

theorem art38c1_pieno : sanzioneArt38c1 (euro 1000) = euro 250 := by decide
theorem art38c1_90 : sanzioneArt38c1 (euro 1000) (some 60) = euro 125 := by decide
theorem art38c1_15 : sanzioneArt38c1 (euro 1500) (some 1) = 1250 := by decide

end LeanLeggi.Codice.Sanzioni
