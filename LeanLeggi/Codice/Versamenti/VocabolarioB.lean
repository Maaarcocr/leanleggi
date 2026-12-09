import LeanLeggi.Codice.Base
/-!
# TU versamenti e riscossione (D.Lgs. 33/2025) — vocabulary for artt. 121–243

Calendar arithmetic (civil dates ↔ day numbers, month and year ends), the
actors of collection procedures, and the kinds of creditors and receivables
used by the files `Art121_*` … `Art223_*`.
-/
namespace LeanLeggi.Codice.Versamenti.ParteB
open LeanLeggi.Codice

/-- Whole euros to cents. -/
def euroInteri (n : Int) : Euro := n * 100

/-! ## Calendar -/

/-- A civil date (Gregorian). `mese` is 1–12, `giorno` 1–31. -/
structure DataCivile where
  anno : Int
  mese : Nat
  giorno : Nat
  deriving DecidableEq, Repr

def annoBisestile (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def giorniDelMese (y : Int) (m : Nat) : Nat :=
  match m with
  | 2 => if annoBisestile y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Day number of a civil date (days since 1970-01-01; years ≥ 0). -/
def DataCivile.num (d : DataCivile) : Giorno :=
  let y : Int := if d.mese ≤ 2 then d.anno - 1 else d.anno
  let era := y / 400
  let yoe := y - era * 400
  let m : Int := d.mese
  let mp := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + (d.giorno : Int) - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Civil date of a day number (inverse of `DataCivile.num`). -/
def civileDi (z0 : Giorno) : DataCivile :=
  let z := z0 + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  ⟨if m ≤ 2 then y + 1 else y, m.toNat, d.toNat⟩

/-- Year of a day number. -/
def annoDi (g : Giorno) : Int := (civileDi g).anno

/-- «31 dicembre» of year `y`. -/
def trentunoDicembre (y : Int) : Giorno := (DataCivile.mk y 12 31).num

/-- Year and month `k` months after (`y`, `m`). -/
def spostaMese (y : Int) (m : Nat) (k : Nat) : Int × Nat :=
  let t : Int := (m : Int) - 1 + k
  (y + t / 12, (t % 12).toNat + 1)

/-- Last day of the month `k` months after the month of `d` («l'ultimo
giorno del k-esimo mese successivo»; `k = 0` is the month of `d` itself). -/
def fineMeseSuccessivo (d : DataCivile) (k : Nat) : Giorno :=
  let (y, m) := spostaMese d.anno d.mese k
  (DataCivile.mk y m (giorniDelMese y m)).num

/-- The same day `k` months later, clamped to the end of the month. -/
def aggiungiMesi (d : DataCivile) (k : Nat) : Giorno :=
  let (y, m) := spostaMese d.anno d.mese k
  (DataCivile.mk y m (min d.giorno (giorniDelMese y m))).num

/-- Same day `k` years later (29 February goes to 28 February). -/
def aggiungiAnni (d : DataCivile) (k : Nat) : Giorno := aggiungiMesi d (12 * k)

/-- Day of the week, 0 = Monday … 6 = Sunday (1970-01-01 was a Thursday). -/
def giornoSettimana (g : Giorno) : Nat := ((g + 3) % 7).toNat

/-- «entro n giorni da t»: the act at `atto` is within `n` days of `t`. -/
def entro (t : Giorno) (n : Nat) (atto : Giorno) : Bool := atto ≤ t + n

/-- «decorso il termine di n giorni da t» at day `oggi`. -/
def decorso (t : Giorno) (n : Nat) (oggi : Giorno) : Bool := oggi > t + n

/-- The `n`-th working day after `da`, given which days are working days
(searches at most a year ahead; `da + 366` if not found). -/
def giornoLavorativoN (lavorativo : Giorno → Bool) (da : Giorno) (n : Nat) : Giorno :=
  let rec go (g : Giorno) (k : Nat) (fuel : Nat) : Giorno :=
    match fuel with
    | 0 => da + 366
    | f + 1 =>
      if lavorativo (g + 1) then (if k + 1 == n then g + 1 else go (g + 1) (k + 1) f)
      else go (g + 1) k f
  if n == 0 then da else go da 0 366

/-! ## Actors -/

/-- Who acts or is bound in the collection procedures. -/
inductive Attore
  | agenteRiscossione | ufficialeRiscossione | messoNotificatore
  | enteCreditore | ufficioRuolo | agenziaEntrate | mef | direttoreGeneraleFinanze
  | debitore | coobbligato | terzo | terzoPignorato | aggiudicatario | ricorrente
  | giudiceEsecuzione | giudiceLavoro | giudiceDelegato | curatore | commissarioLiquidatore
  | cancelliere | conservatoreRegistri | comune | prefetto | ufficialeGiudiziario
  | ufficioCollegamento | autoritaRichiedente | autoritaAdita | commissioneEuropea
  | pubblicaAmministrazione
  deriving DecidableEq, Repr

/-- An obligation reduced to its rule content: who must act, toward whom,
and the deadline in days from the triggering event (if any). -/
structure Obbligo where
  obbligato : Attore
  destinatario : Option Attore := none
  termineGiorni : Option Nat := none
  deriving Repr

/-- The obligation is met by an act done at `atto`, triggered at `evento`. -/
def Obbligo.rispettato (o : Obbligo) (evento atto : Giorno) : Bool :=
  match o.termineGiorni with
  | some n => atto ≥ evento && entro evento n atto
  | none => true

/-! ## Creditors and receivables -/

/-- Holders of the receivables (art. 121 and following). -/
inductive Creditore
  | stato
  | agenziaFiscale
  | autoritaIndipendente
  | entePrevidenziale
  | altroEntePubblicoNonEconomico
  | entePubblicoEconomico
  | regione | provincia | comune | altroEnteLocale
  | gestoreTariffaIdrica          -- tariffa art. 156 d.lgs. 152/2006
  | spaPartecipazionePubblica
  | privato
  deriving DecidableEq, Repr

/-- An item of revenue to be collected by roll. -/
structure Entrata where
  creditore : Creditore
  tributaria : Bool
  impostaRedditi : Bool := false
  iva : Bool := false
  /-- the law sets a decadence term for its iscrizione a ruolo -/
  termineDecadenzaIscrizione : Bool := false
  /-- arises from a private-law relationship -/
  causaPrivatistica : Bool := false
  deriving Repr

/-- A reference to an article (and comma) of this TU. -/
structure Rif where
  art : Nat
  comma : Option Nat := none
  deriving DecidableEq, Repr

end LeanLeggi.Codice.Versamenti.ParteB

namespace LeanLeggi.Codice.Versamenti.ParteB
theorem num_epoch : (DataCivile.mk 1970 1 1).num = 0 := by decide
theorem num_2027 : civileDi (DataCivile.mk 2027 1 1).num = ⟨2027, 1, 1⟩ := by decide
theorem fineMese_feb : civileDi (fineMeseSuccessivo ⟨2027, 12, 15⟩ 2) = ⟨2028, 2, 29⟩ := by decide
theorem sabato : giornoSettimana (DataCivile.mk 2026 12 12).num = 5 := by decide
end LeanLeggi.Codice.Versamenti.ParteB
