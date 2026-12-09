import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 291–294
VAT lists, automated/formal control payments and instalments, assessment
time limits, tax havens.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 291 — Elenchi IVA -/

/-- @fonte tu_adempimenti 291 1
Annual publication of taxpayers rectified or assessed under artt. 283 and
285: only those who did not file, or whose return shows tax lower by more
than one tenth than due, or an excess higher by more than one tenth. -/
def inElencoIva (omessa : Bool) (dichiarata dovuta eccedenzaDichiarata eccedenzaSpettante : Euro) : Bool :=
  omessa || 10 * (dovuta - dichiarata) > dovuta ||
  10 * (eccedenzaDichiarata - eccedenzaSpettante) > eccedenzaSpettante

/-- @fonte tu_adempimenti 291 2
@fonte tu_adempimenti 291 3
Annual provincial list of VAT filers with turnover, and a chronological list
of refund applicants and recipients; deposited for one year at the office
and the municipalities, consultable under l. 241/1990 without special fees. -/
def elencoConsultabile (deposito oggi : Data) : Bool :=
  Data.le deposito oggi && Data.lt oggi (deposito.addAnni 1)

/-- @fonte tu_adempimenti 291 4
Other communication or dissemination: 5,000–30,000 euro, up to triple if
ineffective given the offender's means. -/
def sanzioneDiffusioneElenchiIva (inefficace : Bool) : Euro × Euro :=
  (500000, if inefficace then 9000000 else 3000000)

/-! ## Art. 292 — Pagamenti dopo controlli -/

/-- Kind of control and channel. -/
inductive Controllo
  | automatico (invitoTelematicoIntermediario : Bool)   -- artt. 243, 276
  | formale                                            -- art. 245
  | tassazioneSeparata                                 -- art. 244 (c. 11)
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 292 2
@fonte tu_adempimenti 292 3 a
@fonte tu_adempimenti 292 3 b
@fonte tu_adempimenti 292 4
@fonte tu_adempimenti 292 6
@fonte tu_adempimenti 292 11
Days to pay (or pay the first instalment) to avoid roll entry and get the
reduced penalty: sixty from receipt of the communication; ninety from
transmission when the invitation goes electronically through the filing
intermediary (c. 3 a)), otherwise by registered mail (c. 3 b)); thirty for
separately taxed income (c. 11). -/
def giorniPagamento : Controllo → Nat
  | .automatico true => 90
  | .automatico false => 60
  | .formale => 60
  | .tassazioneSeparata => 30

/-- @fonte tu_adempimenti 292 1
@fonte tu_adempimenti 292 2
Sums due after automated controls are entered directly on the roll as
definitive, unless paid (F24) within the term; then the penalty of art.
69-viciesquater c. 1 a) applies and interest runs to the last day of the
month before the communication was prepared. Returns whether roll entry
occurs. -/
def iscrizioneRuoloControlli (c : Controllo) (ricevimento pagamento : Option Data) : Bool :=
  match ricevimento, pagamento with
  | some r, some p => !(Data.le p (r.addGiorni (giorniPagamento c)))
  | _, none => true
  | none, some _ => false

def fineInteressiControlli (elaborazione : Data) : Data :=
  (⟨elaborazione.anno, elaborazione.mese, 1⟩ : Data).addGiorni (-1)

/-- @fonte tu_adempimenti 292 7
@fonte tu_adempimenti 292 8
Up to twenty equal quarterly instalments; the first within sixty days of
receipt; interest on later instalments from the first day of the second
month after the communication was prepared; instalments fall on the last
day of each quarter. Returns the instalment amount (rounded up). -/
def rataControlli (dovuto : Euro) (numeroRate : Nat) : Option Euro :=
  if numeroRate ≥ 1 && numeroRate ≤ 20 then some (divCeil dovuto numeroRate) else none

/-- Due dates of the instalments after the first. -/
def scadenzeRate (primaRata : Data) (numeroRate : Nat) : List Data :=
  (List.range (numeroRate - 1)).map fun i =>
    let t := primaRata.addMesi (3 * (i + 1))
    let m := ((t.mese - 1) / 3) * 3 + 3
    ⟨t.anno, m, Data.giorniMese t.anno m⟩

def inizioInteressiRate (elaborazione : Data) : Data :=
  let d := elaborazione.addMesi 2
  ⟨d.anno, d.mese, 1⟩

theorem rate_esempio : rataControlli 100000 20 = some 5000 := by decide

/-- @fonte tu_adempimenti 292 9
For artt. 82–83 TU sanzioni, automated-control outcomes are communicated by
30 September of the year after filing; meanwhile the taxpayer may pay in
quarterly instalments of at least one twentieth each. -/
def termineComunicazioneEsiti (annoPresentazione : Int) : Data := ⟨annoPresentazione + 1, 9, 30⟩

def rataSpontaneaSufficiente (dovuto rata : Euro) : Bool := 20 * rata ≥ dovuto

/-- @fonte tu_adempimenti 292 10
On default in instalments, art. 96 TU versamenti applies.
@parziale renvoi only; the default rules are in TU versamenti -/
def regolaDecadenzaRateale : Nat := 96

/-! ## Art. 293 — Termini di accertamento -/

/-- Kind of case for the assessment term. -/
inductive CasoTermine
  | ordinario                    -- c. 1
  | omessaONulla                 -- c. 2
  | aiutiDiStato                 -- c. 3
  deriving DecidableEq, Repr

/-- Facts that move the term. -/
structure FattiTermine where
  caso : CasoTermine
  /-- year the return was (or should have been) filed -/
  annoDichiarazione : Int
  /-- c. 1-bis: multi-year negative component first deducted in the return
  of this year (not for non-existent operations) -/
  annoPrimaDeduzione : Option Int := none
  /-- c. 1-bis, second period: a notice has been notified and this period is the one
  running at notification, the previous one or a later one; the ordinary c. 1 term
  then applies again -/
  periodoInteressatoDaNotifica : Bool := false
  /-- c. 6: supplementary return for the elements concerned -/
  annoIntegrativa : Option Int := none
  /-- c. 7: VAT subject tracing all payments above 500 euro (DM) -/
  tracciabilitaOltre500 : Bool := false
  /-- art. 294 c. 3: presumption on undeclared tax-haven assets -/
  paradisoFiscale : Bool := false
  /-- c. 5: days of delay in delivering documents beyond fifteen -/
  ritardoDocumentiRimborsoIva : Nat := 0

/-- @fonte tu_adempimenti 293 1
@fonte tu_adempimenti 293 1-bis
@fonte tu_adempimenti 293 2
@fonte tu_adempimenti 293 3
@fonte tu_adempimenti 293 5
@fonte tu_adempimenti 293 6
@fonte tu_adempimenti 293 7
Notices «a pena di decadenza» by 31 Dec of: the fifth year after filing
(c. 1), counted from the return of first deduction for multi-year negative
components (c. 1-bis; once a notice is notified, c. 1 applies again for
the period running at notification, the previous and the later ones) or from a supplementary return for its elements (c.
6); the seventh year after the due year for omitted or null returns (c.
2); the eighth year for State aid (c. 3). The c. 1 term is cut by two years
for VAT subjects tracing payments above 500 euro (c. 7); terms of cc. 1–2
are doubled for the tax-haven presumption (art. 294 c. 3); for VAT refunds,
deferred by the days between the sixteenth day and delivery of documents
(c. 5). -/
def termineAccertamento (f : FattiTermine) : Data :=
  let anni : Int := match f.caso with
    | .ordinario => if f.tracciabilitaOltre500 then 3 else 5
    | .omessaONulla => 7
    | .aiutiDiStato => 8
  let anni := if f.paradisoFiscale && f.caso != .aiutiDiStato then 2 * anni else anni
  let base := match f.caso with
    | .ordinario =>
      let primaDeduzione := if f.periodoInteressatoDaNotifica then none else f.annoPrimaDeduzione
      (f.annoIntegrativa <|> primaDeduzione).getD f.annoDichiarazione
    | _ => f.annoDichiarazione
  (Data.fineAnno (base + anni)).addGiorni f.ritardoDocumentiRimborsoIva

theorem termine_ordinario : termineAccertamento { caso := .ordinario, annoDichiarazione := 2026 } = ⟨2031, 12, 31⟩ := by decide
theorem termine_omessa : termineAccertamento { caso := .omessaONulla, annoDichiarazione := 2026 } = ⟨2033, 12, 31⟩ := by decide

/-- @fonte tu_adempimenti 293 1-ter
For depreciation and multi-year expense quotas, c. 1-bis applies to
violations detectable at purchase or when the expense was borne (for
goods and services bought from the period running at 31 Dec 2027). -/
def applicaCommaBis (rilevabileAllAcquisto : Bool) (annoAcquisto : Int) (operazioneInesistente : Bool) : Bool :=
  rilevabileAllAcquisto && annoAcquisto ≥ 2027 && !operazioneInesistente

/-- @fonte tu_adempimenti 293 4
Until the term, assessments may be supplemented or modified by new notices
on new elements, which must be specifically stated (with the acts or facts
through which they became known) on pain of annulment. -/
def integrazioneAmmessa (oggi termine : Data) (nuoviElementi indicati : Bool) : Bool :=
  Data.le oggi termine && nuoviElementi && indicati

/-! ## Art. 294 — Paradisi fiscali -/

/-- @fonte tu_adempimenti 294 1
@fonte tu_adempimenti 294 2
Investments and financial assets held in black-list States (DM 4 May 1999,
DM 21 Nov 2001, regardless of their limitations) in breach of art. 58 cc.
1–2 reporting are presumed, save contrary proof, built with untaxed income;
the art. 69-triciessemel c. 1 penalty applies. -/
def presuntoRedditoSottratto (statoBlackList violazioneArt58 provaContraria : Bool) : Bool :=
  presunzione (statoBlackList && violazioneArt58) provaContraria

/-- @fonte tu_adempimenti 294 3
@fonte tu_adempimenti 294 4
Assessment terms of art. 293 cc. 1–2 and the penalty terms of art. 22 TU
sanzioni are doubled. -/
def terminiRaddoppiati (anni : Nat) (presunzioneArt294 : Bool) : Nat := if presunzioneArt294 then 2 * anni else anni

/-- @fonte tu_adempimenti 294 5
@fonte tu_adempimenti 294 6
@fonte tu_adempimenti 294 7
A special unit against international evasion is set up within budget limits;
abroad the Agenzia uses GdF personnel (art. 4 D.Lgs. 68/2001); the GdF
quota of the contingent of art. 168 DPR 18/1967 may be raised by decree
within ordinary budget.
@parziale organisational -/
def personaleEstero : String := "Guardia di finanza, art. 4 D.Lgs. 68/2001"

/-!
@nonnormativo tu_adempimenti 292 5 delegation to the Agenzia director's measure on the electronic reply
-/

end LeanLeggi.Codice.Adempimenti.ParteB
