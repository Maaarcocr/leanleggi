import LeanLeggi.Codice.Dpr435Dl3.Vocabolario
/-!
# D.P.R. 7 dicembre 2001, n. 435, artt. 1–16

Regolamento di semplificazione degli adempimenti (dichiarazioni, registri,
termini di versamento). Text: Normattiva, vigenza 9 Dec 2026.

Artt. 1–9 rewrite articles of D.P.R. 322/1998; art. 11 and artt. 15–16 rewrite
articles of D.P.R. 100/1998, 633/1972, 443/1997, 542/1999, 695/1996 and
441/1997. They are amending clauses: the rule they carry lives in the amended
act, and for D.P.R. 322/1998 it has since been rewritten again (the consolidated
D.P.R. 322 of 9 Dec 2026 has different terms: e.g. art. 2 c. 1 now «tra il 15
aprile ed il 30 giugno … tra il 15 aprile e il 31 ottobre», art. 5 c. 1 «nono
mese», art. 8 c. 1 «tra il 1° febbraio e il 30 aprile», and art. 8-bis is
repealed by L. 190/2014). Nothing operative is left in this act for them.

Artt. 10, 12, 13 and 14 are free-standing rules of this act and are encoded.

@nonnormativo dpr_435_2001 1 1 amending clause: substitutes D.P.R. 322/1998 art. 1 cc. 1–4 (forms, signature); the rule lives in D.P.R. 322
@nonnormativo dpr_435_2001 2 1 amending clause: rewrites D.P.R. 322/1998 art. 2 cc. 1–3, 8, 8-bis, 9 and repeals cc. 4, 4-bis, 5; the terms it set (31 July / 31 October) were replaced since (D.P.R. 322 art. 2 now 30 June / 31 October)
@nonnormativo dpr_435_2001 3 1 amending clause: substitutes D.P.R. 322/1998 art. 3 (filing channels, intermediaries, retention); the rule lives in D.P.R. 322
@nonnormativo dpr_435_2001 4 1 amending clause: rewrites D.P.R. 322/1998 art. 4 cc. 1, 2, 3-bis, 4-bis, 6, 6-bis (withholding agents' return); the rule lives in D.P.R. 322
@nonnormativo dpr_435_2001 5 1 amending clause: rewrites D.P.R. 322/1998 art. 5 cc. 1, 2, 4 (liquidation); the «settimo / decimo mese» terms it set are now «nono mese» in D.P.R. 322
@nonnormativo dpr_435_2001 6 1 amending clause: inserts D.P.R. 322/1998 art. 5-bis (transformation, merger, demerger); the rule lives in D.P.R. 322 (since amended to «nono mese»)
@nonnormativo dpr_435_2001 7 1 repeal of D.P.R. 322/1998 artt. 6 and 7 (joint return), already effective
@nonnormativo dpr_435_2001 8 1 amending clause: rewrites D.P.R. 322/1998 art. 8 cc. 1, 2, 4, 6 (annual VAT return); the 1 February–31 July / 31 October window it set is now 1 February–30 April in D.P.R. 322
@nonnormativo dpr_435_2001 9 1 amending clause: inserted D.P.R. 322/1998 art. 8-bis (comunicazione dati IVA), since repealed by L. 190/2014
@nonnormativo dpr_435_2001 11 1 amending clause: substitutes D.P.R. 100/1998 art. 1 c. 1 (monthly VAT settlement by day 16); the rule lives in D.P.R. 100 (now TU IVA)
@nonnormativo dpr_435_2001 11 1-bis segmentation: quoted text of D.P.R. 100/1998 art. 1 c. 1-bis as substituted by art. 11 c. 1 a), not a comma of this act
@nonnormativo dpr_435_2001 11 1-ter segmentation: quoted text of D.P.R. 100/1998 art. 1 c. 1-ter, followed by letters b)–c) of art. 11 c. 1 (repeal of D.P.R. 100 art. 1 cc. 2, 2-bis, 2-ter; deletion of words in c. 4), not a comma of this act
@nonnormativo dpr_435_2001 11 2 amending clause: deletes words in D.P.R. 633/1972 art. 30 c. 2 (now TU IVA)
@nonnormativo dpr_435_2001 11 3 amending clause: deletes words in D.P.R. 443/1997 art. 1 c. 1
@nonnormativo dpr_435_2001 11 4 amending clause: substitutes D.P.R. 542/1999 art. 7 (quarterly VAT settlement, thresholds in lire); the rule lives in D.P.R. 542 (now TU IVA)
@nonnormativo dpr_435_2001 11 5 amending clause: substitutes D.P.R. 542/1999 art. 8 cc. 2–3 (quarterly refunds and set-off); the rule lives in D.P.R. 542 (now TU IVA)
@nonnormativo dpr_435_2001 15 1 amending clause: substitutes D.P.R. 695/1996 art. 6 c. 4 (receipts recorded by day 15 of the next month); the rule lives in D.P.R. 695
@nonnormativo dpr_435_2001 16 1 amending clause: substitutes D.P.R. 441/1997 art. 2 c. 3 (proof of involuntary loss of goods within 30 days); the rule lives in D.P.R. 441
-/
namespace LeanLeggi.Codice.Dpr435Dl3.Dpr435
open LeanLeggi.Codice LeanLeggi.Codice.Dpr435Dl3

/-! ## Art. 10 — Semplificazione delle registrazioni relative al plafond -/

/-- One month of the plafond schedule of the annual VAT return. -/
structure MesePlafond where
  mese : Nat
  /-- exports of D.P.R. 633/1972 art. 8 c. 1 a)–b), assimilated and
  intra-Community operations -/
  esportazioniAssimilateComunitarie : Euro
  /-- purchases and imports without tax under art. 8 c. 1 c) -/
  acquistiSenzaImposta : Euro
  deriving Repr

/-- @fonte dpr_435_2001 10 1
«I contribuenti che si avvalgono della facolta' di acquistare o importare beni
e servizi senza pagamento dell'imposta … indicano in un apposito prospetto
della dichiarazione annuale … distintamente per mese, l'ammontare delle
esportazioni … e quello degli acquisti e delle importazioni fatti senza
pagamento dell'imposta». The schedule is complete when every month of the
year has its line; the obligation exists only for plafond users. -/
def prospettoPlafondCompleto (avvaleFacolta : Bool) (prospetto : List MesePlafond) : Bool :=
  !avvaleFacolta || (List.range 12).all fun i => prospetto.any (·.mese == i + 1)

/-- @fonte dpr_435_2001 10 1
On request, they give the plafond «utilizzabile all'inizio di ciascun mese,
fino al secondo mese precedente a quello della richiesta», and the purchases
of each month up to the same month: the months to be supplied for a request
made in month `meseRichiesta`.
@parziale months counted within the solar year of the request -/
def mesiDaFornirePlafond (meseRichiesta : Nat) : List Nat :=
  (List.range (meseRichiesta - 2)).map (· + 1)

theorem mesiPlafond_maggio : mesiDaFornirePlafond 5 = [1, 2, 3] := by decide

/-! ## Art. 12 — Registri IVA e beni ammortizzabili tenuti nel libro giornale -/

/-- Registers the act refers to. -/
inductive Registro
  | iva                  -- registers prescribed for VAT (D.P.R. 633/1972, now TU IVA)
  | beniAmmortizzabili   -- D.P.R. 600/1973 art. 16 (now TU adempimenti art. 22)
  | libroGiornale        -- c.c. art. 2214 c. 1
  | cronologico          -- D.P.R. 695/1996 art. 3 c. 2 a)
  deriving DecidableEq, Repr

/-- An entry: when it was made and the deadline the rules of the register it
replaces give for it. -/
structure Annotazione where
  registroSostituito : Registro
  data : Data
  termine : Data
  deriving Repr

/-- @fonte dpr_435_2001 12 1 a
«le registrazioni siano effettuate nel libro giornale nei termini previsti
dalla disciplina dell'imposta sul valore aggiunto per i relativi registri e nel
termine stabilito per la presentazione della dichiarazione per il registro dei
beni ammortizzabili». Each entry carries its own term (the VAT term, or the
filing term for depreciable assets, both inputs). -/
def registrazioniTempestive (annotazioni : List Annotazione) : Bool :=
  annotazioni.all fun a => entro a.data a.termine

/-- @fonte dpr_435_2001 12 1 b
«su richiesta dell'Amministrazione finanziaria, siano forniti, in forma
sistematica, gli stessi dati che sarebbe stato necessario annotare nei
registri». -/
def datiForniti (richiesta forniti : Bool) : Bool := !richiesta || forniti

/-- @fonte dpr_435_2001 12 1
Subjects of D.P.R. 600/1973 art. 13 c. 1 (ordinary accounts; now TU
adempimenti art. 19 c. 1) who keep the books of c.c. art. 2214 c. 1 «hanno
facolta' di non tenere i registri prescritti ai fini dell'imposta sul valore
aggiunto … ed il registro dei beni ammortizzabili», on conditions a) and b). -/
def esoneroRegistriLibroGiornale (soggettoArt13Dpr600 tieneLibriArt2214 : Bool)
    (annotazioni : List Annotazione) (richiesta forniti : Bool) : Bool :=
  soggettoArt13Dpr600 && tieneLibriArt2214 && registrazioniTempestive annotazioni
    && datiForniti richiesta forniti

/-- @fonte dpr_435_2001 12 2
«Le annotazioni nei registri contabili di cui all'articolo 2214 del codice
civile sono equiparate a tutti gli effetti a quelle previste nei registri
prescritti ai fini dell'imposta sul valore aggiunto e nel registro dei beni
ammortizzabili.» An entry made in register `usato` counts as one in the
`prescritto` register. -/
def equiparataLibroGiornale (usato prescritto : Registro) : Bool :=
  usato == prescritto ||
    (usato == .libroGiornale && (prescritto == .iva || prescritto == .beniAmmortizzabili))

/-! ## Art. 13 — Beni ammortizzabili, contabilità semplificata -/

/-- @fonte dpr_435_2001 13 1
Subjects of D.P.R. 600/1973 art. 18 (simplified accounts; now TU adempimenti
art. 23) «possono non tenere il registro dei beni ammortizzabili qualora, a
seguito di richiesta dell'Amministrazione finanziaria, forniscano, ordinati in
forma sistematica, gli stessi dati previsti dall'articolo 16». The exemption
holds unless a request was made and the data were not supplied. -/
def esoneroRegistroBeniSemplificata (contabilitaSemplificata richiesta forniti : Bool) : Bool :=
  contabilitaSemplificata && datiForniti richiesta forniti

/-- @fonte dpr_435_2001 13 2
«La fornitura di tali dati e' equiparata, a tutti gli effetti, alla
annotazione dei medesimi nel registro dei beni ammortizzabili.» Whether the
register counts as kept: kept, or the data supplied under c. 1. -/
def registroBeniTenutoSemplificata (registroTenuto contabilitaSemplificata datiFornitiSuRichiesta : Bool) : Bool :=
  registroTenuto || (contabilitaSemplificata && datiFornitiSuRichiesta)

/-! ## Art. 14 — Esercenti arti e professioni -/

/-- @fonte dpr_435_2001 14 1
Subjects of D.P.R. 600/1973 art. 19 (arts and professions; now TU adempimenti
art. 26) «possono non tenere il registro dei beni ammortizzabili qualora, a
seguito di richiesta …, forniscano … gli stessi dati previsti dall'articolo 16,
primo, secondo e terzo comma». -/
def esoneroRegistroBeniProfessionisti (professionista richiesta forniti : Bool) : Bool :=
  professionista && datiForniti richiesta forniti

/-- @fonte dpr_435_2001 14 2
«La fornitura di tali dati e' equiparata, a tutti gli effetti, all'annotazione
dei medesimi nel registro dei beni ammortizzabili.» -/
def registroBeniTenutoProfessionisti (registroTenuto professionista datiFornitiSuRichiesta : Bool) : Bool :=
  registroTenuto || (professionista && datiFornitiSuRichiesta)

/-- @fonte dpr_435_2001 14 3 a
«le registrazioni siano effettuate nel registro cronologico … nei termini
previsti dalla disciplina dell'imposta sul valore aggiunto per i relativi
registri e nel termine stabilito per la presentazione della dichiarazione per
il registro dei beni ammortizzabili». -/
def registrazioniCronologicoTempestive (annotazioni : List Annotazione) : Bool :=
  registrazioniTempestive annotazioni

/-- @fonte dpr_435_2001 14 3 b
«su richiesta dell'Amministrazione finanziaria, siano forniti, in forma
sistematica, gli stessi dati». -/
def datiFornitiProfessionisti (richiesta forniti : Bool) : Bool := datiForniti richiesta forniti

/-- @fonte dpr_435_2001 14 3
Professionals of c. 1 who opted for ordinary accounts under D.P.R. 695/1996
art. 3 c. 2 «hanno facolta' di non tenere i registri prescritti ai fini
dell'imposta sul valore aggiunto … ed il registro dei beni ammortizzabili», on
conditions a) and b). -/
def esoneroRegistriCronologico (professionista opzioneOrdinariaArt3c2Dpr695 : Bool)
    (annotazioni : List Annotazione) (richiesta forniti : Bool) : Bool :=
  professionista && opzioneOrdinariaArt3c2Dpr695
    && registrazioniCronologicoTempestive annotazioni && datiFornitiProfessionisti richiesta forniti

/-- @fonte dpr_435_2001 14 4
«Le annotazioni nel registro cronologico sono equiparate a tutti gli effetti a
quelle previste nei registri prescritti ai fini dell'imposta sul valore
aggiunto e nel registro dei beni ammortizzabili.» -/
def equiparataCronologico (usato prescritto : Registro) : Bool :=
  usato == prescritto ||
    (usato == .cronologico && (prescritto == .iva || prescritto == .beniAmmortizzabili))

theorem esonero12_esempio :
    esoneroRegistriLibroGiornale true true
      [⟨.iva, ⟨2027, 3, 10⟩, ⟨2027, 3, 15⟩⟩, ⟨.beniAmmortizzabili, ⟨2027, 9, 1⟩, ⟨2027, 10, 31⟩⟩]
      true true = true := by decide

theorem esonero12_tardivo :
    esoneroRegistriLibroGiornale true true
      [⟨.iva, ⟨2027, 3, 20⟩, ⟨2027, 3, 15⟩⟩] false false = false := by decide

end LeanLeggi.Codice.Dpr435Dl3.Dpr435
