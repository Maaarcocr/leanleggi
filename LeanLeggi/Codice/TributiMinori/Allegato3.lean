import LeanLeggi.Codice.TributiMinori.Art038_050
/-!
# TU tributi erariali minori, allegato 3: imposta sulle transazioni finanziarie su derivati

(ex tabella 3 allegata all'art. 1 c. 492 L. 228/2012.) «Tabella: imposta
sulle transazioni finanziarie per strumenti finanziari (valori in euro per
ciascuna controparte)».

**Source.** Normattiva shows the table only as «Parte di provvedimento in
formato grafico»; the text encoded here is that of the Gazzetta Ufficiale
(S.O. n. 40/L to G.U. n. 279 of 28 November 2024, p. 67). No amendment to
the annex is recorded in the update notes.

The table has three rows of instruments and eight brackets of «Valore
nozionale del contratto (in migliaia di euro)»: 0-2,5 · 2,5-5 · 5-10 ·
10-50 · 50-100 · 100-500 · 500-1000 · «Superiore a 1000». The smallest amount
is 0,01875 euro, below the cent: amounts are kept in hundred-thousandths of
a euro (`Euro5`, 0,01875 € = 1875), so that the fifth of art. 43 c. 1 is
exact too.

Wired to: art. 43 c. 1 (`imposta43`, see `imposta43Allegato3`).
-/
namespace LeanLeggi.Codice.TributiMinori.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.TributiMinori

/-- An amount in hundred-thousandths of a euro (1 cent = 1000). -/
abbrev Euro5 := Int

/-- Instruments named in the rows of the table. -/
inductive StrumentoITF
  | futures | warrant | certificate | coveredWarrant | opzione
  /-- «Contratti di scambio (swaps)» -/
  | swap
  /-- «Contratti a termine» -/
  | termine
  /-- «Contratti finanziari differenziali» -/
  | differenziale
  /-- «Qualsiasi altro titolo che comporta un regolamento in contanti
  determinato con riferimento alle azioni e ai relativi rendimenti, indici o
  misure» -/
  | altroTitoloContanti
  /-- «Le combinazioni di contratti o di titoli sopraindicati» -/
  | combinazione
  deriving DecidableEq, Repr

/-- What the instrument refers to. -/
inductive SottostanteITF
  /-- «su azioni» -/
  | azioni
  /-- «su rendimenti, misure o indici relativi ad azioni» -/
  | rendimentiIndiciMisure
  deriving DecidableEq, Repr

/-- The three rows of amounts. -/
inductive RigaAllegato3 | r1 | r2 | r3
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori all.3 tabella.1
@fonte tu_tributi_minori all.3 tabella.2
@fonte tu_tributi_minori all.3 tabella.3
Row of an instrument:
* 1 «Contratti futures, certificates, covered warrants e contratti di
  opzione su rendimenti, misure o indici relativi ad azioni»;
* 2 «Contratti futures, warrants, certificates, covered warrants e contratti
  di opzione su azioni»;
* 3 «Contratti di scambio (swaps) su azioni e relativi rendimenti, indici o
  misure»; «Contratti a termine collegati ad azioni e relativi rendimenti,
  indici o misure»; «Contratti finanziari differenziali collegati alle azioni
  e ai relativi rendimenti, indici o misure»; «Qualsiasi altro titolo che
  comporta un regolamento in contanti …»; «Le combinazioni di contratti o di
  titoli sopraindicati».
A (plain) warrant on yields or indices is named in no row (`none`): if it is
settled in cash it is an «altro titolo» of row 3. -/
def rigaAllegato3 : StrumentoITF → SottostanteITF → Option RigaAllegato3
  | .futures, .rendimentiIndiciMisure | .certificate, .rendimentiIndiciMisure
  | .coveredWarrant, .rendimentiIndiciMisure | .opzione, .rendimentiIndiciMisure => some .r1
  | .warrant, .rendimentiIndiciMisure => none
  | .futures, .azioni | .warrant, .azioni | .certificate, .azioni
  | .coveredWarrant, .azioni | .opzione, .azioni => some .r2
  | .swap, _ | .termine, _ | .differenziale, _ | .altroTitoloContanti, _ | .combinazione, _ => some .r3

/-- @fonte tu_tributi_minori all.3 tabella
Bracket of the notional value (in euro cents), 0..7, for the columns
«0-2,5», «2,5-5», «5-10», «10-50», «50-100», «100-500», «500-1000» and
«Superiore a 1000» (thousands of euro). The bounds are shared by adjacent
columns («0-2,5», «2,5-5»): read with the upper bound included, as
«Superiore a 1000» suggests (1.000.000 € is in «500-1000»). -/
def scaglioneAllegato3 (valoreNozionale : Euro) : Nat :=
  if valoreNozionale ≤ 250000 then 0
  else if valoreNozionale ≤ 500000 then 1
  else if valoreNozionale ≤ 1000000 then 2
  else if valoreNozionale ≤ 5000000 then 3
  else if valoreNozionale ≤ 10000000 then 4
  else if valoreNozionale ≤ 50000000 then 5
  else if valoreNozionale ≤ 100000000 then 6
  else 7

/-- @fonte tu_tributi_minori all.3 tabella.1
@fonte tu_tributi_minori all.3 tabella.2
@fonte tu_tributi_minori all.3 tabella.3
Amounts of the table, euro «per ciascuna controparte», by row and bracket
(in `Euro5`):
* row 1: 0,01875 · 0,0375 · 0,075 · 0,375 · 0,75 · 3,75 · 7,5 · 15;
* row 2: 0,125 · 0,25 · 0,5 · 2,5 · 5 · 25 · 50 · 100;
* row 3: 0,25 · 0,5 · 1 · 5 · 10 · 50 · 100 · 200. -/
def importiAllegato3 : RigaAllegato3 → List Euro5
  | .r1 => [1875, 3750, 7500, 37500, 75000, 375000, 750000, 1500000]
  | .r2 => [12500, 25000, 50000, 250000, 500000, 2500000, 5000000, 10000000]
  | .r3 => [25000, 50000, 100000, 500000, 1000000, 5000000, 10000000, 20000000]

/-- @fonte tu_tributi_minori all.3 tabella
«(valori in euro per ciascuna controparte)»: the amount of the table for the
instrument and its notional value, due by each counterparty; `none` for an
instrument in no row. -/
def importoAllegato3 (s : StrumentoITF) (u : SottostanteITF) (valoreNozionale : Euro) :
    Option Euro5 :=
  (rigaAllegato3 s u).map fun r => (importiAllegato3 r).getD (scaglioneAllegato3 valoreNozionale) 0

/-- @fonte tu_tributi_minori 43 1
Art. 43 c. 1 with allegato 3, for one counterparty (in `Euro5`): the fixed
tax «determinata con riferimento alla tipologia di strumento e al valore del
contratto, secondo la tabella, di cui all'allegato 3», «ridotta a un quinto»
on regulated markets and MTFs; nothing when the underlying is not mainly art.
42 instruments or the instrument is in no row. The decree of art. 50 sets
the implementing details. -/
def imposta43Allegato3 (s : StrumentoITF) (u : SottostanteITF) (sottostantePrevalente42 : Bool)
    (valoreNozionale : Euro) (inMercatoRegolamentato : Bool) : Euro5 :=
  match importoAllegato3 s u valoreNozionale with
  | some i => imposta43 sottostantePrevalente42 i inMercatoRegolamentato
  | none => 0

/-- Tax of a transaction: the per-counterparty amount, for both parties. -/
def imposta43Controparti (s : StrumentoITF) (u : SottostanteITF) (sottostantePrevalente42 : Bool)
    (valoreNozionale : Euro) (inMercatoRegolamentato : Bool) : Euro5 × Euro5 :=
  let t := imposta43Allegato3 s u sottostantePrevalente42 valoreNozionale inMercatoRegolamentato
  (t, t)

/-! ## Checks -/

/-- An option on shares with a notional of 20.000 € pays 2,50 € per
counterparty OTC, 0,50 € on a regulated market. -/
theorem opzione_azioni :
    imposta43Controparti .opzione .azioni true 2000000 false = (250000, 250000) ∧
    imposta43Controparti .opzione .azioni true 2000000 true = (50000, 50000) := by decide

/-- An index future of 1.000 € pays 0,01875 € OTC, 0,00375 € on a market. -/
theorem future_indice_minimo :
    imposta43Allegato3 .futures .rendimentiIndiciMisure true 100000 false = 1875 ∧
    imposta43Allegato3 .futures .rendimentiIndiciMisure true 100000 true = 375 := by decide

/-- A swap above 1 million € pays 200 €. -/
theorem swap_massimo : imposta43Allegato3 .swap .azioni true 200000000 false = 20000000 := by decide

/-- Row 1 is 15 % of row 2 and row 3 twice row 2, in every bracket. -/
theorem righe_proporzionali :
    (importiAllegato3 .r2).map (fun x => x * 15 / 100) = importiAllegato3 .r1 ∧
    (importiAllegato3 .r2).map (2 * ·) = importiAllegato3 .r3 := by decide

/-- The amounts never decrease with the notional value. -/
theorem importi_crescenti :
    [RigaAllegato3.r1, .r2, .r3].all (fun r =>
      let l := importiAllegato3 r
      (l.zip l.tail).all fun (a, b) => a ≤ b) = true := by decide

/-- Every amount is a multiple of 5 hundred-thousandths, so the fifth of art.
43 c. 1 is exact. -/
theorem quinto_esatto :
    [RigaAllegato3.r1, .r2, .r3].all (fun r => (importiAllegato3 r).all (· % 5 == 0)) = true := by
  decide

end LeanLeggi.Codice.TributiMinori.Allegati
