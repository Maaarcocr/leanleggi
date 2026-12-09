import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 269–275
Representation, heirs, computation of terms, double taxation, publication
of taxpayer lists; VAT competent office.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 269 -/

/-- @fonte tu_adempimenti 269 1
Representation of non-natural persons, when not determinable under civil
law, belongs for tax purposes to those who administer them, «anche di
fatto». -/
def rappresentanteEnte (rappresentanteCivile : Option String) (amministratoreDiFatto : String) : String :=
  rappresentanteCivile.getD amministratoreDiFatto

/-! ## Art. 270 -/

/-- Who receives a special power of attorney. -/
inductive Procuratore
  | coniugeOParente (grado : Nat)    -- spouse = 0; relatives and in-laws up to 4th
  | dipendentePersonaGiuridica
  | professionistaQualificato         -- albi, art. 57 c. 12 list, CCIAA experts, accountants, auditors, graduates, UNI 11511
  | funzionarioCAF
  | altro
  deriving DecidableEq, Repr

/-- How the signature is authenticated. -/
inductive Autenticazione | nessuna | notaio | dalProcuratore | responsabileCAF
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 270 1
@fonte tu_adempimenti 270 2
The taxpayer may be represented by a general or special attorney (save
art. 57 c. 13 TU giustizia tributaria). A special power is in writing with
authenticated signature; no authentication for spouse, relatives and
in-laws within the fourth degree, or employees of legal persons; qualified
professionals may authenticate it themselves; for CAF officials, the CAF
manager authenticates. -/
def procuraValida (scritta : Bool) (p : Procuratore) (a : Autenticazione) : Bool :=
  scritta &&
  match p with
  | .coniugeOParente g => g ≤ 4 || a == .notaio
  | .dipendentePersonaGiuridica => true
  | .professionistaQualificato => a == .notaio || a == .dalProcuratore
  | .funzionarioCAF => a == .responsabileCAF
  | .altro => a == .notaio

/-! ## Art. 271 — Eredi -/

/-- @fonte tu_adempimenti 271 1
Heirs are jointly liable for tax obligations whose prerequisite occurred
before the death. -/
def eredeResponsabile (presupposto morte : Data) : Bool := Data.lt presupposto morte

/-- @fonte tu_adempimenti 271 2
Heirs communicate their details and fiscal domicile to the office of the
deceased's domicile; by registered letter it is made on the day of
dispatch. -/
def dataComunicazioneEredi (spedizioneRaccomandata consegnaDiretta : Option Data) : Option Data :=
  consegnaDiretta <|> spedizioneRaccomandata

/-- @fonte tu_adempimenti 271 3
Terms pending at death or expiring within four months of it are extended by
six months for heirs; intermediaries file the return by January of the year
after the extended deadline. -/
def terminePerEredi (morte decorrenza scadenza : Data) : Data :=
  if Data.le morte scadenza && (Data.le decorrenza morte || Data.le scadenza (morte.addMesi 4)) then
    scadenza.addMesi 6
  else scadenza

/-- Deadline for electronic filing by intermediaries engaged by heirs. -/
def termineTelematicoEredi (scadenzaProrogata : Data) : Data := ⟨scadenzaProrogata.anno + 1, 1, 31⟩

/-- @fonte tu_adempimenti 271 4
Acts in the deceased's name may be notified to heirs impersonally at the
last domicile; effective against heirs who did not make the c. 2
communication at least thirty days before. -/
def notificaImpersonaleEfficace (notifica : Data) (comunicazioneErede : Option Data) : Bool :=
  match comunicazioneErede with
  | none => true
  | some c => !(Data.le (c.addGiorni 30) notifica)

/-! ## Art. 272 — Computo dei termini -/

/-- @fonte tu_adempimenti 272 1
Terms are computed under art. 2963 c.c.: the first day is excluded; terms
in months end on the same-numbered day (or the month's last day); a term
ending on a holiday moves to the next non-holiday day. -/
def scadenza2963 (inizio : Data) (giorni : Option Nat) (mesi : Option Nat) (festivo : Data → Bool) : Data :=
  let base := match giorni, mesi with
    | some g, _ => inizio.addGiorni g
    | none, some m => inizio.addMesi m
    | none, none => inizio
  -- shift forward over holidays (at most 10 days)
  (List.range 10).foldl (fun d _ => if festivo d then d.addGiorni 1 else d) base

set_option maxRecDepth 100000 in
theorem termine_festivo :
    scadenza2963 ⟨2026, 12, 15⟩ (some 10) none (fun d => d.giornoSettimana ≥ 5 || (d.mese == 12 && (d.giorno == 25 || d.giorno == 26))) = ⟨2026, 12, 28⟩ := by decide

/-! ## Art. 273 -/

/-- @fonte tu_adempimenti 273 1
The same tax cannot be applied more than once on the same prerequisite,
even to different subjects. -/
def doppiaImposizioneVietata (applicazioniStessoPresupposto : Nat) : Bool := applicazioniStessoPresupposto ≤ 1

/-- @fonte tu_adempimenti 273 2
Personal tax paid definitively by the payer after assessment is credited
against the tax due from the recipient on the same income. -/
def impostaPercipiente (dovuta pagataDaEroganteDefinitiva : Euro) : Euro :=
  max 0 (dovuta - pagataDaEroganteDefinitiva)

/-! ## Art. 274 — Elenchi -/

/-- @fonte tu_adempimenti 274 1
@fonte tu_adempimenti 274 2
@fonte tu_adempimenti 274 3
Annual publication of taxpayers assessed and subjected to random global
controls; the lists state whether assessments are final and the declared
income; they include all who did not file and those assessed for higher
income above 5,164.57 euro and 20% of declared income, or in any case
above 25,822.84 euro. -/
def inElenco (dichiarazioneOmessa : Bool) (dichiarato maggiore : Euro) : Bool :=
  dichiarazioneOmessa ||
  (maggiore > 516457 && 100 * maggiore > 20 * dichiarato) || maggiore > 2582284

theorem elenco_esempio : inElenco false 2000000 600000 = true := by decide

/-- @fonte tu_adempimenti 274 4 a
@fonte tu_adempimenti 274 4 b
By 31 December of the year after filing, the central structure prepares
for each municipality lists of a) filers and b) businesses and
professionals. -/
def termineElenchiComunali (annoPresentazione : Int) : Data := Data.fineAnno (annoPresentazione + 1)

/-- @fonte tu_adempimenti 274 6
Lists are deposited for one year at the office and the municipality;
inspection and copies under l. 241/1990 access rules, without special
fees. -/
def consultabile (deposito oggi : Data) : Bool := Data.le deposito oggi && Data.lt oggi (deposito.addAnni 1)

/-- @fonte tu_adempimenti 274 7
Other communication or dissemination, unless a crime, is punished by an
administrative penalty from 5,000 to 30,000 euro, up to triple if
ineffective given the offender's economic conditions. Returns (min, max). -/
def sanzioneDiffusioneElenchi (condizioniEconomicheRendonoInefficace : Bool) : Euro × Euro :=
  (500000, if condizioniEconomicheRendonoInefficace then 9000000 else 3000000)

/-! ## Art. 275 — Ufficio IVA -/

/-- @fonte tu_adempimenti 275 1
@fonte tu_adempimenti 275 2
VAT: office of the fiscal domicile (artt. 264–265); non-residents without PE
or representative (art. 64 c. 3 TU IVA): Direzione provinciale II di Roma;
non-residents of art. 70 TU IVA: the office named by the Director. -/
def ufficioIva (residente stabileOrgORappresentante identificatoArt70 : Bool)
    (domicilio : String) (ufficioDesignato : String) : String :=
  if residente || stabileOrgORappresentante then domicilio
  else if identificatoArt70 then ufficioDesignato
  else "Direzione provinciale II di Roma"

/-!
@nonnormativo tu_adempimenti 274 5 delegation to the Agenzia director's measure of terms and modalities for the lists
-/

end LeanLeggi.Codice.Adempimenti.ParteB
