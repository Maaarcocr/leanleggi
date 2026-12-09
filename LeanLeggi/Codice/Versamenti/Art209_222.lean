import LeanLeggi.Codice.Versamenti.Art192_208
/-!
# TU versamenti e riscossione: artt. 209–222
(oneri del servizio, discarico, riaffidamento, controlli, riversamenti,
rendicontazione, rimborsi di somme indebite)

@nonnormativo tu_versamenti 209 2 saving clause («Resta fermo quanto previsto dall'articolo 1, comma 6-bis» d.l. 193/2016)
@nonnormativo tu_versamenti 209 5 saving clause («Restano ferme le disposizioni» of l. 234/2021, art. 1 cc. 16–20)
@nonnormativo tu_versamenti 210 2 financial invariance clause
@nonnormativo tu_versamenti 220 2 pure delegation: bank and Poste remittance procedures set by conventions approved by the art. 219 c. 1 decree
@nonnormativo tu_versamenti 220 3 pure delegation to a MEF decree of the duties of offices and agent on rendering accounts
@nonnormativo tu_versamenti 222 4 pure delegation to a MEF decree of the procedures for refunds and for repaying the agent
-/
namespace LeanLeggi.Codice.Versamenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 209 — Oneri di funzionamento -/

/-- @fonte tu_versamenti 209 1
The agent «ha diritto alla copertura dei costi da sostenere per il servizio
nazionale della riscossione, a valere sulle risorse a tal fine stanziate sul
bilancio dello Stato». -/
def coperturaCosti209 (costi stanziamento : Euro) : Euro := min costi stanziamento

/-- Creditors exempt from the quotas of art. 209 c. 3 c) and d). -/
def creditoreEsenteQuote209 (c : Creditore) : Bool :=
  c == .stato || c == .agenziaFiscale || c == .entePrevidenziale

/-- @fonte tu_versamenti 209 3 a
«spese esecutive», borne by the debtor, tied to enforcement and
precautionary procedures, in the measure set by MEF decree (parameter). -/
def speseEsecutive209 (procedureAttivate : Bool) (misuraDecreto : Euro) : Euro :=
  if procedureAttivate then misuraDecreto else 0

/-- @fonte tu_versamenti 209 3 b
A quota borne by the debtor for service of the cartella and other acts, set
by the same decree. -/
def quotaNotifica209 (attiNotificati : Nat) (misuraDecreto : Euro) : Euro := misuraDecreto * attiNotificati

/-- @fonte tu_versamenti 209 3 c
A quota borne by creditors other than State, tax agencies and
social-security bodies, withheld on remittance when the creditor recognizes
the sums as not due, in the measure set by the decree. -/
def quotaSgravio209 (c : Creditore) (provvedimentoSgravio : Bool) (misuraDecreto : Euro) : Euro :=
  if !creditoreEsenteQuote209 c && provvedimentoSgravio then misuraDecreto else 0

/-- @fonte tu_versamenti 209 3 d
A quota «pari all'1 per cento delle somme riscosse», withheld from the same
creditors; it «puo' essere rimodulata fino alla meta', in aumento o in
diminuzione» by MEF decree. `decimiDiPuntoDecreto` = remodulated rate in
tenths of a percent (valid range 5–15, i.e. 0.5 %–1.5 %). -/
def quotaRiscosso209 (c : Creditore) (riscosso : Euro) (decimiDiPuntoDecreto : Option Nat := none) : Euro :=
  if creditoreEsenteQuote209 c then 0
  else
    let r : Nat := match decimiDiPuntoDecreto with
      | some x => if 5 ≤ x && x ≤ 15 then x else 10
      | none => 10
    pct riscosso r 1000

theorem esempio209d : quotaRiscosso209 .comune (euroInteri 10000) = euroInteri 100 := by decide

/-- @fonte tu_versamenti 209 4
The quotas are remitted to the State budget «entro il giorno quindici del
mese successivo a quello in cui il medesimo agente … ha la disponibilita'
delle somme e delle informazioni complete». -/
def termineRiversamentoQuote209 (disponibilita : DataCivile) : Giorno :=
  let (y, m) := spostaMese disponibilita.anno disponibilita.mese 1
  (DataCivile.mk y m 15).num

/-! ## Art. 210 — Pianificazione annuale -/

/-- @fonte tu_versamenti 210 1
AdER collects according to procedures planned yearly in the MEF–Agenzia
convention (art. 59 d.lgs. 300/1999); once the reform of regional and local
collection is in force, the planning is adopted «sentita la Conferenza
unificata». -/
def pianificazioneRegolare210 (inConvenzione riformaLocaleVigente sentitaConferenza : Bool) : Bool :=
  inConvenzione && (!riformaLocaleVigente || sentitaConferenza)

/-! ## Artt. 211–212 — Discarico automatico -/

/-- The facts of a quota entrusted to AdER (artt. 211–213, 216–217). -/
structure Quota where
  affidamento : DataCivile
  riscossaIntegralmente : Bool := false
  /-- at 31 December of the fifth year: collection suspended, or enforcement
  or insolvency procedures pending (art. 212 c. 1 a) -/
  sospesaOPendenteAlTermine : Bool := false
  /-- end of that suspension or procedure -/
  cessazioneSospensioneOProcedura : Option DataCivile := none
  /-- CCII agreements, art. 105 deferrals or legal facilitations concluded in
  the period and still in force at that date (art. 212 c. 1 b) -/
  accordoODilazioneInEssere : Bool := false
  /-- default, revocation or loss of the benefit occurred by that date -/
  inadempimentoRevocaDecadenza : Option DataCivile := none
  /-- suspension ordered for at least 18 months, even non-continuous -/
  sospensioneDiciottoMesi : Bool := false
  revocaSospensione : Option DataCivile := none

/-- «31 dicembre del quinto anno successivo» to the year of `d`. -/
def quintoAnno (d : DataCivile) : Giorno := trentunoDicembre (d.anno + 5)

def dal2025 (q : Quota) : Bool := q.affidamento.num ≥ (DataCivile.mk 2025 1 1).num

/-- @fonte tu_versamenti 211 1
Quotas entrusted from 1 January 2025 and «non riscosse entro il 31 dicembre
del quinto anno successivo a quello di affidamento sono automaticamente
discaricate». -/
def discaricoBase211 (q : Quota) : Option Giorno :=
  if dal2025 q && !q.riscossaIntegralmente then some (quintoAnno q.affidamento) else none

/-- @fonte tu_versamenti 212 1 a
Excluded: at 31 December of the fifth year collection is suspended or
enforcement/insolvency procedures are pending. -/
def esclusa212a (q : Quota) : Bool := q.sospesaOPendenteAlTermine

/-- @fonte tu_versamenti 212 1 b
Excluded: agreements, deferrals or facilitations still in force at that
date, or for which default/revocation/decadence occurred by that date, or a
suspension of at least eighteen months in the period. -/
def esclusa212b (q : Quota) : Bool :=
  q.accordoODilazioneInEssere
  || (match q.inadempimentoRevocaDecadenza with
      | some d => d.num ≤ quintoAnno q.affidamento
      | none => false)
  || q.sospensioneDiciottoMesi

/-- @fonte tu_versamenti 212 2
For excluded quotas the discharge takes place on 31 December of the fifth
year after a) the end of the suspension or procedure; b) the default,
revocation, decadence or revocation of the suspension. `none` = not yet
determined. -/
def dataDiscarico212 (q : Quota) : Option Giorno :=
  if esclusa212a q then q.cessazioneSospensioneOProcedura.map quintoAnno
  else (q.inadempimentoRevocaDecadenza <|> q.revocaSospensione).map quintoAnno

/-- Artt. 211 c. 1 and 212 together. -/
def dataDiscaricoAutomatico (q : Quota) : Option Giorno :=
  if !dal2025 q || q.riscossaIntegralmente then none
  else if esclusa212a q || esclusa212b q then dataDiscarico212 q
  else discaricoBase211 q

theorem esempio211 :
    (dataDiscaricoAutomatico { affidamento := ⟨2025, 3, 1⟩ }).map civileDi = some ⟨2030, 12, 31⟩ := by decide

/-- Grounds for early discharge (art. 211 c. 2). -/
inductive MotivoDiscaricoAnticipato
  /-- a) closure of the bankruptcy or liquidazione giudiziale -/
  | chiusuraFallimento
  /-- b) no attachable assets, found by an art. 224 c. 2 access before discharge -/
  | assenzaBeni (accessoArt224 : Bool)
  /-- c) no new assets compared to those on which recovery failed in the previous two years -/
  | nessunNuovoBene (recuperoEsauritoNelBiennio : Bool)
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 211 2
AdER «puo' trasmettere in qualsiasi momento all'ente titolare del credito …
la comunicazione di discarico anticipato» for quotas entrusted from 1
January 2025, on grounds a)–c). -/
def discaricoAnticipatoAmmesso211 (q : Quota) (m : MotivoDiscaricoAnticipato) : Bool :=
  dal2025 q &&
  match m with
  | .chiusuraFallimento => true
  | .assenzaBeni a => a
  | .nessunNuovoBene r => r

/-- @fonte tu_versamenti 211 3
Creditors may ask the early return of loads not yet collected, except those
with enforcement under way or in art. 212 c. 1 cases: a) loads already
entrusted on 8 August 2024: after the 24th month after taking charge; b)
later loads: between the 24th and the 30th month. -/
def riconsegnaAnticipataAmmessa211 (presaInCarico : DataCivile) (richiesta : Giorno)
    (procedureEsecutiveInCorso casi212 : Bool) : Bool :=
  !procedureEsecutiveInCorso && !casi212 &&
  if presaInCarico.num ≤ (DataCivile.mk 2024 8 8).num then
    richiesta > fineMeseSuccessivo presaInCarico 24
  else
    richiesta > fineMeseSuccessivo presaInCarico 24 && richiesta ≤ fineMeseSuccessivo presaInCarico 30

/-- @fonte tu_versamenti 211 3-bis
For c. 3 b) loads for which 24 months have passed, the request «e'
effettuata entro sei mesi dalla data di pubblicazione del decreto». -/
def riconsegna3bis (presaInCarico pubblicazioneDecreto : DataCivile) (richiesta : Giorno) : Bool :=
  presaInCarico.num > (DataCivile.mk 2024 8 8).num &&
  richiesta > fineMeseSuccessivo presaInCarico 24 && richiesta ≤ aggiungiMesi pubblicazioneDecreto 6

/-- @fonte tu_versamenti 211 4
After discharge or early return, creditors may ask the agent the available
documentation on the collection, «se necessaria per l'esercizio del diritto
di credito» (terms and documents set by decree). -/
@[inline] def documentazioneRichiedibile211 (discaricoORiconsegna necessaria : Bool) : Bool :=
  discaricoORiconsegna && necessaria

/-! ## Art. 213 — Riaffidamento -/

inductive Gestione213
  /-- a) directly by the creditor -/
  | diretta
  /-- b) entrusted to a subject of art. 52 c. 5 b) d.lgs. 446/1997 -/
  | soggetto446
  /-- c) re-entrusted for two years to AdER by adhering to its conditions -/
  | riaffidamentoAder
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 213 1
«Fino alla prescrizione del diritto di credito, il cui termine di decorrenza e'
computato dall'ultimo atto notificato anteriormente al discarico
automatico», discharged sums may be collected in modes a)–c). Returns the
end of the re-entrustment if c). -/
def gestioneAmmessa213 (_g : Gestione213) (ultimoAtto : DataCivile) (anniPrescrizione : Nat) (oggi : Giorno) : Bool :=
  oggi ≤ aggiungiAnni ultimoAtto anniPrescrizione

/-- @fonte tu_versamenti 213 1 c -/
def fineRiaffidamento213 (riaffidamento : DataCivile) : Giorno := aggiungiAnni riaffidamento 2

/-- @fonte tu_versamenti 213 2
The re-entrustment serves recovery «in presenza di nuovi e significativi
elementi reddituali o patrimoniali del debitore», found through the reports
of artt. 108 and 144, or new loads on the same debtor. -/
def finalitaRiaffidamento213 (nuoviElementiDaSegnalazioni108o144 nuoviCarichi : Bool) : Bool :=
  nuoviElementiDaSegnalazioni108o144 || nuoviCarichi

/-- @fonte tu_versamenti 213 3 a
The recovery is preceded, where required, by the art. 146 avviso. -/
def avvisoPreventivo213 (richiestoArt146 avvisoNotificato : Bool) : Bool := !richiestoArt146 || avvisoNotificato

/-- @fonte tu_versamenti 213 3 b
If at the end of the two years procedures are pending or payments under
agreements, deferrals or facilitations are running, AdER continues until
they end and the sums are collected. -/
def aderContinua213 (finitoBiennio procedurePendenti pagamentiInCorso : Bool) : Bool :=
  finitoBiennio && (procedurePendenti || pagamentiInCorso)

/-- @fonte tu_versamenti 213 3 c
Sums not collected in the two years are eliminated from the creditor's
accounts. -/
def eliminazioneScritture213 (finitoBiennio riscosse continuazione : Bool) : Bool :=
  finitoBiennio && !riscosse && !continuazione

/-- @fonte tu_versamenti 213 4
The conditions are published «entro dodici mesi dalla data dell'8 agosto
2024»; adhesion is communicated «entro i successivi dodici mesi». Returns
(publication deadline, latest adhesion). -/
def termini213 (pubblicazione : DataCivile) : Giorno × Giorno :=
  (aggiungiMesi ⟨2024, 8, 8⟩ 12, aggiungiMesi pubblicazione 12)

/-- @fonte tu_versamenti 213 5
After early discharge and until 31 December of the fifth year after
entrustment, a creditor knowing new, detailed and significant elements may,
if not prescribed, re-entrust the sums naming the assets; if unsuccessful,
automatic discharge on 31 December of the fifth year after re-entrustment
(c. 3 a) and art. 212 observed). Returns that discharge date, if allowed. -/
def riaffidamentoDopoAnticipato213 (affidamento riaffidamento : DataCivile) (nuoviElementi prescritto : Bool) :
    Option Giorno :=
  if nuoviElementi && !prescritto && riaffidamento.num ≤ quintoAnno affidamento
  then some (quintoAnno riaffidamento) else none

/-! ## Art. 214 — Controlli e responsabilità -/

/-- @fonte tu_versamenti 214 1
The MEF, also through the Agenzia, checks that recovery conforms to the
annual planning of art. 210, within the convention's result review. -/
def conformitaPianificazione214 (azioniConformi : Bool) : Bool := azioniConformi

/-- Duties of art. 226 c. 1 a)–d). -/
inductive Adempimento226 | a | b | c | d
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 214 2
The creditor checks compliance: a) for quotas from 1 January 2025, with art.
226 c. 1 a), b), d); b) for quotas to 31 December 2024, with b) and d) as
performed from 8 August 2024. -/
def oggettoControllo214 (q : Quota) (x : Adempimento226) (dataAdempimento : DataCivile) : Bool :=
  if dal2025 q then x != .c
  else (x == .b || x == .d) && dataAdempimento.num ≥ (DataCivile.mk 2024 8 8).num

/-- @fonte tu_versamenti 214 3
Share of discharged quotas to be checked in the reference year: a) State tax
credits «tra il 2 e il 6 per cento»; b) others at most 5 per cent. -/
def percentualeControlloValida214 (tributarioErariale : Bool) (percentuale : Nat) : Bool :=
  if tributarioErariale then 2 ≤ percentuale && percentuale ≤ 6 else percentuale ≤ 5

/-- @fonte tu_versamenti 214 4
The control starts with notice of opening; the creditor may ask the
documentation «entro centoventi giorni». -/
def termineDocumentazione214 (richiesta : Giorno) : Giorno := richiesta + 120

/-- @fonte tu_versamenti 214 5
If art. 226 c. 1 d) was not complied with, the creditor gives the agent «un
termine non inferiore a tre mesi» to send the missing data. -/
def termineFlussiValido214 (assegnazione : DataCivile) (termine : Giorno) : Bool :=
  termine ≥ aggiungiMesi assegnazione 3

/-- @fonte tu_versamenti 214 6
When the failures listed caused decadence or prescription, the creditor
notifies a contestation, on pain of decadence, within 180 days from a) the
notice of opening, or b) if documents were asked, their sending or the lapse
of 120 days from the request. -/
def termineContestazione214 (avvio : Giorno) (richiestaDocumenti trasmissione : Option Giorno) : Giorno :=
  match richiestaDocumenti with
  | none => avvio + 180
  | some r =>
    let base := match trasmissione with
      | some t => min t (r + 120)
      | none => r + 120
    base + 180

/-- Loss of the claim caused by the agent's failure (art. 214 cc. 6, 10). -/
inductive PerditaCredito214 | decadenza | prescrizione
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 214 6
For quotas entrusted up to 31 December 2024 only failures of art. 226 c. 1
b) «relativamente agli adempimenti posti in essere a decorrere dalla data di
entrata in vigore del presente decreto» count. `vigoreDecreto` is that date
(the TU's own, not 8 August 2024: see `AnomalieB.art214_c6_vs_c10`). -/
def adempimentoRilevante214_6 (vigoreDecreto dataAdempimento : DataCivile) : Bool :=
  dataAdempimento.num ≥ vigoreDecreto.num

/-- @fonte tu_versamenti 214 6
The creditor may (must, on pain of decadence) serve a contestation when: for
quotas from 1 January 2025, a failure of art. 226 c. 1 a) or b) caused the
decadence or prescription of the claim; for quotas up to 31 December 2024, a
failure of art. 226 c. 1 b), in duties performed from the decree's entry
into force, caused its prescription. -/
def contestabile214 (q : Quota) (violato : Adempimento226) (perdita : PerditaCredito214)
    (vigoreDecreto dataAdempimento : DataCivile) : Bool :=
  if dal2025 q then violato == .a || violato == .b
  else violato == .b && perdita == .prescrizione
    && adempimentoRilevante214_6 vigoreDecreto dataAdempimento

/-- @fonte tu_versamenti 214 7
The contestation must set out the circumstances analytically «a pena di
nullita'»; the agent may reply «entro novanta giorni». -/
def contestazioneValida214 (esposizioneAnalitica : Bool) : Bool := esposizioneAnalitica

/-- @fonte tu_versamenti 214 7 -/
def termineOsservazioni214 (notificaContestazione : Giorno) : Giorno := notificaContestazione + 90

/-- @fonte tu_versamenti 214 8
«L'ente, a pena di decadenza, entro sessanta giorni, notifica … un
provvedimento a carattere definitivo». @parziale the start of the sixty days
is not stated in the text; taken here from the end of the ninety days for
observations. -/
def termineProvvedimento214 (notificaContestazione : Giorno) : Giorno :=
  termineOsservazioni214 notificaContestazione + 60

inductive Esito214 | definizioneAgevolata | ricorsoCorteConti | inerzia
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 214 9
Within ninety days of the rejection the agent may settle by paying «un
ottavo dell'importo del carico affidato», with legal interest from the last
day for serving the cartella, or appeal to the Corte dei conti; otherwise it
owes «un terzo». @fonte tu_versamenti 214 12 Settlement is not available for
traditional own resources and State-aid recovery: without appeal the agent
owes the whole load plus interest. `none` = left to the Corte dei conti. -/
def sommaDovutaAgente214 (carico interessiLegali : Euro) (risorseProprieOAiutiDiStato : Bool)
    (e : Esito214) : Option Euro :=
  match e with
  | .ricorsoCorteConti => none
  | .definizioneAgevolata =>
    if risorseProprieOAiutiDiStato then some (carico + interessiLegali) else some (carico / 8 + interessiLegali)
  | .inerzia =>
    if risorseProprieOAiutiDiStato then some (carico + interessiLegali) else some (carico / 3 + interessiLegali)

/-- @fonte tu_versamenti 214 9 -/
def termineDefinizione214 (notificaRigetto : Giorno) : Giorno := notificaRigetto + 90

/-- @fonte tu_versamenti 214 10
Omissions and defects do not trigger accounting-liability proceedings, save
for wilful misconduct and for gross negligence in breach of a) art. 226 c. 1
a), b) causing decadence or prescription (quotas from 2025), b) art. 226 c. 1
b) for acts from 8 August 2024 causing prescription (quotas to 2024). -/
def giudizioContabileAmmesso214 (q : Quota) (dolo colpaGrave violazioneAoB violazioneB
    decadenzaOPrescrizione prescrizione attoDopo8Agosto2024 : Bool) : Bool :=
  -- `attoDopo8Agosto2024` is `adempimentoRilevante214_10 dataAdempimento`
  dolo ||
  (colpaGrave &&
    if dal2025 q then violazioneAoB && decadenzaOPrescrizione
    else violazioneB && prescrizione && attoDopo8Agosto2024)

/-- @fonte tu_versamenti 214 10
For quotas up to 2024, only duties «posti in essere a decorrere dalla data
dell'8 agosto 2024» count (same date as c. 2 b)). -/
def adempimentoRilevante214_10 (dataAdempimento : DataCivile) : Bool :=
  dataAdempimento.num ≥ (DataCivile.mk 2024 8 8).num

/-- @fonte tu_versamenti 214 11
Comma 10 also applies to re-entrustment under art. 213 c. 1 c) and c. 5. -/
def ambito214_10 (riaffidamento213 : Bool) (quotaOrdinaria : Bool) : Bool := quotaOrdinaria || riaffidamento213

/-- @fonte tu_versamenti 214 12 -/
def definizioneAgevolataDisponibile214 (risorseProprieOAiutiDiStato : Bool) : Bool := !risorseProprieOAiutiDiStato

/-! ## Art. 215 — Commissione sul magazzino -/

/-- @fonte tu_versamenti 215 1
Commission set up by MEF decree: a Corte dei conti section president (also
retired) as chair, one representative each of the Dipartimento delle finanze
and the Ragioneria, one of the regions and autonomous provinces and one of
the local bodies designated by the Conferenza unificata. Returns its size. -/
def componentiCommissione215 : Nat := 5

/-- @fonte tu_versamenti 215 2
The commission reports to the Minister with proposals for discharging the
backlog by a) 31/12/2025 for loads 2000–2010; b) 31/12/2027 for 2011–2017;
c) 31/12/2031 for 2018–2024. -/
def termineRelazione215 (annoAffidamento : Int) : Option Giorno :=
  if 2000 ≤ annoAffidamento && annoAffidamento ≤ 2010 then some (trentunoDicembre 2025)
  else if 2011 ≤ annoAffidamento && annoAffidamento ≤ 2017 then some (trentunoDicembre 2027)
  else if 2018 ≤ annoAffidamento && annoAffidamento ≤ 2024 then some (trentunoDicembre 2031)
  else none

/-- @fonte tu_versamenti 215 3
Members receive no fees, attendance tokens or other emoluments, «neppure
nella forma del rimborso spese». -/
def emolumentoComponente215 (_spese : Euro) : Euro := 0

/-! ## Art. 216 — Risorse proprie e aiuti di Stato (affidati dal 2025) -/

/-- @fonte tu_versamenti 216 1
The chapter applies, except artt. 211 c. 1, 212 and 215, to unpaid quotas of
traditional own resources (Decision 2020/2053) and State-aid recovery
(Reg. 2015/1589) entrusted from 1 January 2025. -/
def disposizioneApplicabile216 (r : Rif) : Bool :=
  !(r = ⟨211, some 1⟩ || r.art == 212 || r.art == 215)

/-- @fonte tu_versamenti 216 2
From 31 December of the fifth year after entrustment the creditor checks
compliance with art. 226 c. 1 a), b), d); in art. 211 c. 2 cases the check
may be immediate. Returns the day from which the check is possible. -/
def inizioVerifica216 (q : Quota) (casoArt211c2 : Bool) : Giorno :=
  if casoArt211c2 then q.affidamento.num else quintoAnno q.affidamento

/-- «31 dicembre del settimo anno successivo». -/
def settimoAnno (d : DataCivile) : Giorno := trentunoDicembre (d.anno + 7)

/-- @fonte tu_versamenti 216 4
Temporarily excluded from the check: a) suspended or pending at 31 December
of the fifth year; b) agreements, deferrals, facilitations in force or
defaulted by then, or suspension of at least 18 months. -/
def esclusa216 (q : Quota) : Bool := esclusa212a q || esclusa212b q

/-- @fonte tu_versamenti 216 5
For excluded quotas the check is done between 31 December of the fifth and
of the seventh year after a) the end of the suspension or procedure, b) the
default, revocation, decadence or revocation of suspension; «In assenza di
verifica le quote … sono discaricate.» Returns the window. -/
def finestraVerifica216 (q : Quota) : Option (Giorno × Giorno) :=
  let ev := if esclusa212a q then q.cessazioneSospensioneOProcedura
            else q.inadempimentoRevocaDecadenza <|> q.revocaSospensione
  ev.map fun d => (quintoAnno d, settimoAnno d)

/-- @fonte tu_versamenti 216 3
Quotas not checked by 31 December of the seventh year after entrustment are
discharged on that date (c. 5 for excluded ones). -/
def discarico216 (q : Quota) (verificata : Bool) : Option Giorno :=
  if verificata || q.riscossaIntegralmente then none
  else if esclusa216 q then (finestraVerifica216 q).map Prod.snd
  else some (settimoAnno q.affidamento)

/-- @fonte tu_versamenti 216 6
After the discharge of cc. 3 and 5, art. 213 applies. -/
def riaffidabile216 (discaricata : Bool) : Bool := discaricata

/-! ## Art. 217 — Risorse proprie e aiuti di Stato (affidati 2000–2024) -/

/-- @fonte tu_versamenti 217 1
Same scope for quotas entrusted from 1 January 2000 to 31 December 2024,
except artt. 211 c. 1, 212 and 215. -/
def disposizioneApplicabile217 (r : Rif) (affidamento : DataCivile) : Bool :=
  affidamento.num ≥ (DataCivile.mk 2000 1 1).num && affidamento.num ≤ (DataCivile.mk 2024 12 31).num
    && disposizioneApplicabile216 r

/-- @fonte tu_versamenti 217 2
If not collected by 31 December 2031 the creditor checks compliance with
art. 226 c. 1 b) and d); in art. 211 c. 2 cases immediately. -/
def inizioVerifica217 (casoArt211c2 : Bool) (oggi : Giorno) : Giorno :=
  if casoArt211c2 then oggi else trentunoDicembre 2031

/-- @fonte tu_versamenti 217 4
Excluded: a) suspended or pending at 31 December 2031; b) agreements,
deferrals, facilitations in force at that date or defaulted by it. (No
18-month-suspension case here, unlike art. 216 c. 4 b).) -/
def esclusa217 (sospesaOPendente2031 accordoInEssere2031 : Bool)
    (inadempimento : Option DataCivile) : Bool :=
  sospesaOPendente2031 || accordoInEssere2031 ||
  match inadempimento with
  | some d => d.num ≤ trentunoDicembre 2031
  | none => false

/-- @fonte tu_versamenti 217 5
For excluded quotas the check is between 31 December of the fifth and of
the seventh year after the end of the suspension or procedure (a) or the
default, revocation, decadence «ovvero di revoca della sospensione» (b);
without check they are discharged at the end of the window. -/
def finestraVerifica217 (evento : DataCivile) : Giorno × Giorno := (quintoAnno evento, settimoAnno evento)

/-- @fonte tu_versamenti 217 3
Quotas not checked by 31 December 2033 are discharged on that date. -/
def discarico217 (verificata riscossa esclusa : Bool) (evento : Option DataCivile) : Option Giorno :=
  if verificata || riscossa then none
  else if esclusa then evento.map fun d => (finestraVerifica217 d).2
  else some (trentunoDicembre 2033)

/-- @fonte tu_versamenti 217 6
After the discharge of cc. 3 and 5, art. 213 applies. -/
def riaffidabile217 (discaricata : Bool) : Bool := discaricata

/-! ## Art. 218 — Rimborso spese procedure pregresse -/

/-- @fonte tu_versamenti 218 1
Refund of expenses (d.m. 21 November 2000) for procedures of 2000–2010 «da
corrispondere in quote costanti», per MEF decree. Returns the constant
quota over `n` instalments. @parziale the number and timing of instalments
are left to the decree. -/
def quotaCostante218 (totale : Euro) (n : Nat) : Euro := if n = 0 then totale else totale / n

/-- @fonte tu_versamenti 218 2
For procedures on behalf of comuni (expenses 2000–2013), repayment «a
partire dal 30 giugno 2018, in venti rate annuali di pari importo» charged to
the State budget; the agent files the request by 31 March 2015. Returns the
k-th instalment (k = 0…19) and its date. -/
def rata218 (totale : Euro) (k : Nat) : Option (Euro × Giorno) :=
  if k < 20 then some (totale / 20, (DataCivile.mk (2018 + k) 6 30).num) else none

/-! ## Art. 219 — Riversamento delle somme riscosse -/

/-- End of the «decade» (1–10, 11–20, 21–end of month) containing `d`. -/
def fineDecade (d : DataCivile) : Giorno :=
  if d.giorno ≤ 10 then (DataCivile.mk d.anno d.mese 10).num
  else if d.giorno ≤ 20 then (DataCivile.mk d.anno d.mese 20).num
  else fineMeseSuccessivo d 0

/-- @fonte tu_versamenti 219 1
Remittance «entro il decimo giorno successivo alla riscossione»; for sums
collected through Poste and banks the term runs from the day set by MEF
decree; for creditors other than the State and social-security bodies it
runs «dal giorno successivo allo scadere di ogni decade di ciascun mese».
@fonte tu_versamenti 219 5 For non-cash payments the start is set by MEF
decree (`decorrenzaDecreto`). -/
def termineRiversamento219 (riscossione : DataCivile) (c : Creditore)
    (decorrenzaDecreto : Option Giorno) : Giorno :=
  match decorrenzaDecreto with
  | some g => g - 1 + 10
  | none => if c == .stato || c == .entePrevidenziale then riscossione.num + 10 else fineDecade riscossione + 10

/-- @fonte tu_versamenti 219 2
Excess payments of at least 50 euro: the agent offers a refund; after three
months from notice without acceptance — or, for excesses under fifty euro,
three months from payment — it remits them to the creditor or, if not
identifiable, to the State budget, «a esclusione di una quota pari al 15 per
cento, che affluisce ad apposita contabilita' speciale». Returns (to the
creditor or budget, to the special account). -/
def ripartizioneEccedenza219 (eccedenza : Euro) (enteIdentificabile : Bool) : Euro × Euro :=
  if enteIdentificabile then (eccedenza, 0)
  else let q := pct eccedenza 15 100; (eccedenza - q, q)

/-- @fonte tu_versamenti 219 2 -/
def eccedenzaRiversabile219 (eccedenza : Euro) (notificaOfferta : Option DataCivile) (pagamento : DataCivile)
    (accettata : Bool) (oggi : Giorno) : Bool :=
  if eccedenza ≥ euroInteri 50 then
    !accettata && match notificaOfferta with
      | some n => oggi > aggiungiMesi n 3
      | none => false
  else oggi > aggiungiMesi pagamento 3

/-- @fonte tu_versamenti 219 2
Remittance is made «il giorno 20 dei mesi di giugno e dicembre». -/
def dataRiversamentoEccedenze219 (oggi : Giorno) : Giorno :=
  let d := civileDi oggi
  let giugno := (DataCivile.mk d.anno 6 20).num
  let dicembre := (DataCivile.mk d.anno 12 20).num
  if oggi ≤ giugno then giugno else if oggi ≤ dicembre then dicembre else (DataCivile.mk (d.anno + 1) 6 20).num

/-- @fonte tu_versamenti 219 3
Refund or remittance is net of the debtor's notification quota (art. 209 c.
3 b)) withheld by the agent. -/
def eccedenzaNetta219 (eccedenza quotaNotifica : Euro) : Euro := max 0 (eccedenza - quotaNotifica)

/-- @fonte tu_versamenti 219 4
The right to claim the excess back from the creditor or the State «entro
l'ordinario termine di prescrizione» remains; State refunds come from the
special account. -/
def restituzioneRichiedibile219 (pagamento : DataCivile) (anniPrescrizione : Nat) (richiesta : Giorno) : Bool :=
  richiesta ≤ aggiungiAnni pagamento anniPrescrizione

/-- @fonte tu_versamenti 219 6
Sums collected under parte I, titolo I, capo III for entities other than the
State are paid over «entro il giorno 27 di ciascun mese per le somme riscosse
dal 1° al 15 dello stesso mese ed entro il giorno 12 di ciascun mese per le
somme riscosse dal 16 all'ultimo giorno del mese precedente». -/
def termineVersamentoEnti219 (riscossione : DataCivile) : Giorno :=
  if riscossione.giorno ≤ 15 then (DataCivile.mk riscossione.anno riscossione.mese 27).num
  else
    let (y, m) := spostaMese riscossione.anno riscossione.mese 1
    (DataCivile.mk y m 12).num

theorem esempio219 : civileDi (termineVersamentoEnti219 ⟨2027, 12, 20⟩) = ⟨2028, 1, 12⟩ := by decide

/-- @fonte tu_versamenti 219 7
Sums collected by the agents and destined to the creditors «non sono
soggette a esecuzione forzata». -/
def pignorabile219 (destinataAiCreditori : Bool) : Bool := !destinataAiCreditori

/-! ## Artt. 220–221 — Contabilità -/

/-- @fonte tu_versamenti 220 1
The agent keeps the accounts of roll collections and the positions of each
taxpayer, also electronically. @parziale methods and terms set by MEF
decree. -/
def obbligoContabilita220 : Obbligo := { obbligato := .agenteRiscossione }

/-- @fonte tu_versamenti 220 4
The agent keeps the accounts of sums collected and paid under parte I,
titolo I, capo III, and renders the administrative account (art. 252 r.d.
827/1924). @parziale methods set by MEF decree. -/
def obbligoContabilitaCapoIII220 : Obbligo := { obbligato := .agenteRiscossione, destinatario := some .mef }

/-- @fonte tu_versamenti 221 1
«Nel bimestre successivo alla chiusura dell'esercizio finanziario o, se
precedente, alla cessazione delle funzioni», the agent renders the conto
giudiziale (State revenue) or a management account (other revenue). -/
def termineConto221 (chiusuraEsercizio : DataCivile) (cessazione : Option DataCivile) : Giorno :=
  let rif := match cessazione with
    | some c => if c.num < chiusuraEsercizio.num then c else chiusuraEsercizio
    | none => chiusuraEsercizio
  aggiungiMesi rif 2

inductive Conto221 | contoGiudiziale | contoGestione
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 221 1 -/
def tipoConto221 (entrataStatale : Bool) : Conto221 := if entrataStatale then .contoGiudiziale else .contoGestione

/-! ## Art. 222 — Somme indebite -/

/-- @fonte tu_versamenti 222 1
On sums paid and recognized as not due, the creditor instructs the agent,
who «entro trenta giorni dal ricevimento di tale incarico» invites the payee
to collect at its counters or to ask a bank transfer. -/
def obbligoComunicazioneRimborso222 : Obbligo :=
  { obbligato := .agenteRiscossione, destinatario := some .debitore, termineGiorni := some 30 }

/-- @fonte tu_versamenti 222 2
The agent advances the refund: a) immediately at the counter; b) within ten
days of the request for a transfer, net of its costs. Returns (amount, latest
day). -/
def rimborso222 (sportello : Bool) (importo speseBonifico : Euro) (presentazioneORichiesta : Giorno) : Euro × Giorno :=
  if sportello then (importo, presentazioneORichiesta)
  else (max 0 (importo - speseBonifico), presentazioneORichiesta + 10)

/-- @fonte tu_versamenti 222 3
The creditor repays the advance «corrispondendo sulle stesse gli interessi
legali a decorrere dal giorno dell'effettuazione del rimborso». -/
def restituzioneAgente222 (anticipato : Euro) (interessiLegali : Nat → Euro) (rimborso restituzione : Giorno) : Euro :=
  anticipato + interessiLegali (restituzione - rimborso).toNat

/-- @fonte tu_versamenti 222 5
If recognized as not due before payment, the roll is corrected. -/
def rettificaRuolo222 (indebite pagate : Bool) : Bool := indebite && !pagate

/-- @fonte tu_versamenti 222 6
Creditors other than the State may set different refund procedures by their
own measure. -/
def modalitaProprieAmmesse222 (c : Creditore) : Bool := c != .stato

end LeanLeggi.Codice.Versamenti.ParteB
