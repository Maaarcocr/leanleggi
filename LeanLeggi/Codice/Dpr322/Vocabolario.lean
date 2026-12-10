import LeanLeggi.Codice.Base
/-!
# D.P.R. 22 luglio 1998, n. 322: shared vocabulary

Calendar dates and deadline helpers for the regulation on income-tax, IRAP,
withholding-agent and VAT returns. Its deadlines are fixed calendar windows
(«tra il 15 aprile e il 31 ottobre dell'anno successivo»), month counts
(«entro l'ultimo giorno del decimo mese successivo»), day counts («entro
novanta giorni dalla scadenza») and the Saturday roll-over of art. 2 c. 9;
all are rendered with `Data`.
-/
namespace LeanLeggi.Codice.Dpr322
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

/-- Leap year. -/
def bisestile (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- Days in month `m` of year `y`. -/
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

/-- `n` months after `d` (day clamped to the end of the target month: the
civil computation «a mesi»). -/
def Data.piuMesi (d : Data) (n : Nat) : Data :=
  let t := d.mese - 1 + n
  let y := d.anno + t / 12
  let m := t % 12 + 1
  ⟨y, m, min d.giorno (giorniMese y m)⟩

/-- Last day of the month containing `d`. -/
def Data.fineMese (d : Data) : Data := ⟨d.anno, d.mese, giorniMese d.anno d.mese⟩

/-- «entro l'ultimo giorno del `n`-esimo mese successivo a quello» of `d`. -/
def ultimoGiornoMeseSuccessivo (d : Data) (n : Nat) : Data :=
  (Data.piuMesi ⟨d.anno, d.mese, 1⟩ n).fineMese

/-- Day of the week: 0 = Monday … 5 = Saturday, 6 = Sunday. -/
def Data.giornoSettimana (d : Data) : Nat := (d.ordinale + 2) % 7

/-- Act done on or before a deadline. -/
def entro (atto scadenza : Data) : Bool := atto.leB scadenza

/-- Act done inside a window, both ends included. -/
def nellaFinestra (atto inizio fine : Data) : Bool := inizio.leB atto && atto.leB fine

/-- 31 December of year `y`. -/
def fineAnno (y : Nat) : Data := ⟨y, 12, 31⟩

theorem giornoSettimana_esempio : (Data.mk 2026 12 9).giornoSettimana = 2 := by decide
theorem sabato_esempio : (Data.mk 2027 10 30).giornoSettimana = 5 := by decide
theorem ultimoGiorno_esempio : ultimoGiornoMeseSuccessivo ⟨2026, 12, 31⟩ 10 = ⟨2027, 10, 31⟩ := by decide
theorem piuGiorni_esempio : (Data.mk 2027 10 31).piuGiorni 90 = ⟨2028, 1, 29⟩ := by decide

/-! ## Returns, filers and channels -/

/-- The returns this regulation governs. -/
inductive TipoDichiarazione
  /-- income taxes (IRPEF, IRES) -/
  | redditi
  /-- IRAP -/
  | irap
  /-- withholding agents' return (art. 4) -/
  | sostituti
  /-- annual VAT return (art. 8) -/
  | iva
  /-- substitute taxes on income (art. 3 c. 12) -/
  | sostitutive
  deriving DecidableEq, Repr

/-- Who files. -/
inductive Dichiarante
  | personaFisica
  /-- società o associazioni of art. 5 TUIR (TU redditi art. 5) -/
  | societaPersone
  /-- subject to IRES -/
  | soggettoIres
  /-- not required to file an income return, IRAP only (art. 2 c. 3) -/
  | soloIrap
  deriving DecidableEq, Repr

/-- How a return reaches the Agency (art. 3). -/
inductive Canale
  /-- an office of Poste italiane S.p.a. -/
  | ufficioPostale
  /-- a bank under convention -/
  | bancaConvenzionata
  /-- directly by the filer, telematically (Entratel or Internet) -/
  | telematicoDiretto
  /-- telematically through an intermediary of art. 3 cc. 2-bis and 3 -/
  | telematicoIncaricato
  /-- registered mail (or equivalent with certain date) sent from abroad (c. 5) -/
  | raccomandataEstero
  deriving DecidableEq, Repr

/-- Telematic channels. -/
def Canale.telematico : Canale → Bool
  | .telematicoDiretto | .telematicoIncaricato => true
  | _ => false

/-- Outcome of the filing date against the deadline (art. 2 c. 7). -/
inductive EsitoPresentazione
  | tempestiva
  /-- late within ninety days: valid, sanctions for the delay apply -/
  | tardivaValida
  /-- more than ninety days late: deemed omitted, but a title for collection -/
  | omessaTitoloRiscossione
  /-- never filed -/
  | omessa
  deriving DecidableEq, Repr

end LeanLeggi.Codice.Dpr322
