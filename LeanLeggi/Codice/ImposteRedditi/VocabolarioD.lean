import LeanLeggi.Codice.Base
/-!
# Shared vocabulary for TU imposte sui redditi, artt. 281–378

Small helpers used across the files `Art281_*` … `Art371_*`.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteD
open LeanLeggi.Codice

/-- A calendar date (year, month 1–12, day). -/
structure Data where
  anno : Nat
  mese : Nat
  giorno : Nat
  deriving DecidableEq, Repr

/-- Lexicographic order on dates. -/
def Data.le (a b : Data) : Bool :=
  a.anno < b.anno || (a.anno == b.anno && (a.mese < b.mese || (a.mese == b.mese && a.giorno ≤ b.giorno)))

/-- Strictly before. -/
def Data.lt (a b : Data) : Bool := a.le b && a != b

/-- The month `k` months after month `m` of year `y`, as (year, month). -/
def meseSuccessivo (y m k : Nat) : Nat × Nat :=
  let t := (m - 1) + k
  (y + t / 12, t % 12 + 1)

/-- «entro il giorno 16 del <k>-esimo mese successivo» to an event in month
`m` of year `y`. -/
def giorno16MeseSuccessivo (d : Data) (k : Nat) : Data :=
  let (y, m) := meseSuccessivo d.anno d.mese k
  ⟨y, m, 16⟩

/-- A fraction n/d of a period's amount (used for «quote costanti»). -/
def quotaCostante (ammontare : Euro) (numeroQuote : Nat) : Euro :=
  if numeroQuote = 0 then 0 else ammontare / numeroQuote

/-- Amount deductible in period `i` (0 = first period) under a schedule of
percentages (each in hundredths of a percent, i.e. basis points). -/
def quotaPiano (ammontare : Euro) (piano : List Int) (i : Nat) : Euro :=
  pct ammontare (piano.getD i 0) 10000

/-- Tax period indices relative to a reference period: `Periodo` is the
year in which the period ends (for calendar-year subjects, the year). -/
abbrev Periodo := Nat

/-- A rate expressed in basis points (1/100 of a percent): 2400 = 24 %. -/
abbrev PuntiBase := Int

/-- Apply a rate in basis points. -/
def aliquotaPB (base : Euro) (r : PuntiBase) : Euro := pct base r 10000

/-- Ratio as numerator/denominator (both Int); `rapportoGE a b n d` tests
a/b ≥ n/d without division. Requires `b > 0`. -/
def rapportoGE (a b n d : Int) : Bool := a * d ≥ n * b

theorem giorno16_dicembre : giorno16MeseSuccessivo ⟨2026, 12, 5⟩ 2 = ⟨2027, 2, 16⟩ := by decide

/-! ## Pillar Two vocabulary (artt. 308–360) -/

/-- A jurisdiction. -/
inductive Paese | italia | estero (id : Nat)
  deriving DecidableEq, Repr

/-- Location of an entity: `none` = entità apolide. -/
abbrev Localizzazione := Option Paese

/-- A ratio num/den (den > 0 expected). -/
structure Rapporto where
  num : Int
  den : Int
  deriving DecidableEq, Repr

/-- Apply a ratio to an amount (truncated). -/
def Rapporto.applica (r : Rapporto) (x : Euro) : Euro := if r.den = 0 then 0 else x * r.num / r.den

/-- `a < b` between ratios with positive denominators. -/
def Rapporto.lt (a b : Rapporto) : Bool := a.num * b.den < b.num * a.den

/-- Aliquota minima d'imposta: 15 %. -/
def aliquotaMinimaP2 : Rapporto := ⟨15, 100⟩

/-- 750 million euro, in cents. -/
def euro750Milioni : Euro := 75000000000

/-- The three taxes of art. 309 c. 1. -/
inductive ImpostaP2
  /-- a) imposta minima integrativa (IIR) -/
  | integrativa
  /-- b) imposta minima suppletiva (UTPR) -/
  | suppletiva
  /-- c) imposta minima nazionale (QDMTT) -/
  | nazionale
  deriving DecidableEq, Repr

end LeanLeggi.Codice.ImposteRedditi.ParteD
