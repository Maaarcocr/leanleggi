import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 242–252-bis
Income tax: competent office, automated liquidation, formal control, credit
transfer fraud, recovery acts, assumption of debts, control of returns.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 242 — Ufficio competente -/

/-- Who is being assessed. -/
inductive SoggettoAccertato
  | individuale
  /-- partner, associate or spouse receiving transparent / art. 5 income, for that income -/
  | partecipante (ufficioSocieta : String)
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 242 1
@fonte tu_adempimenti 242 2
Competence: the office of the fiscal domicile at the date the return was or
should have been filed; for partnership (art. 5 TU redditi), spousal
business or transparent companies (artt. 124–125), the office competent for
the entity, for the participation income, proceeding by partial
assessment. -/
def ufficioCompetente (domicilioAllaDichiarazione : String) : SoggettoAccertato → String
  | .individuale => domicilioAllaDichiarazione
  | .partecipante u => u

/-! ## Art. 243 — Liquidazione automatizzata -/

/-- @fonte tu_adempimenti 243 1
Automated liquidation of taxes, contributions and refunds due on returns
«entro l'inizio del periodo di presentazione delle dichiarazioni relative
all'anno successivo». Returns whether the liquidation is timely. -/
def liquidazioneTempestiva (inizioPresentazioneAnnoSuccessivo liquidazione : Data) : Bool :=
  Data.le liquidazione inizioPresentazioneAnnoSuccessivo

/-- Values declared vs. legally due (amounts in cents). -/
structure DatiLiquidazione where
  imponibileImpostaDichiarati : Euro
  imponibileImpostaCorretti : Euro      -- a) after correcting material/calculation errors
  eccedenzaRiportata : Euro
  eccedenzaDaPrecedente : Euro          -- b)
  detrazioniEsposte : Euro
  detrazioniSpettanti : Euro            -- c)
  deduzioniEsposte : Euro
  deduzioniMassimeLegge : Euro          -- d)
  creditiEsposti : Euro
  creditiSpettanti : Euro               -- e)
  versamentiDichiarati : Euro
  versamentiEffettivi : Euro            -- f)

/-- @fonte tu_adempimenti 243 2 a
@fonte tu_adempimenti 243 2 b
@fonte tu_adempimenti 243 2 c
@fonte tu_adempimenti 243 2 d
@fonte tu_adempimenti 243 2 e
@fonte tu_adempimenti 243 2 f
On the return data and the anagrafe tributaria the administration
corrects material and calculation errors (a, b), reduces excess deductions
from tax, deductions from income and tax credits (c, d, e), and checks
payments (f). Returns the corrected values: the reductions never increase
what was claimed. -/
def correzioni (d : DatiLiquidazione) : DatiLiquidazione :=
  { d with
    imponibileImpostaDichiarati := d.imponibileImpostaCorretti
    eccedenzaRiportata := d.eccedenzaDaPrecedente
    detrazioniEsposte := min d.detrazioniEsposte d.detrazioniSpettanti
    deduzioniEsposte := min d.deduzioniEsposte d.deduzioniMassimeLegge
    creditiEsposti := min d.creditiEsposti d.creditiSpettanti
    versamentiDichiarati := d.versamentiEffettivi }

/-- @fonte tu_adempimenti 243 3
If collection is in danger, the office may check timely payment of
instalments, balance and withholding even before the annual return. -/
def controlloAnticipatoAmmesso (pericoloRiscossione : Bool) : Bool := pericoloRiscossione

/-- @fonte tu_adempimenti 243 4
A differing result (or tax from c. 3 controls) is communicated to the
taxpayer, who may give clarifications within sixty days of receipt. -/
def comunicazioneEsito (risultatoDiverso : Bool) : Bool := risultatoDiverso
def termineChiarimenti (ricevimento : Data) : Data := ricevimento.addGiorni 60

/-- Which loss-offset provision was used (c. 5). -/
inductive ScomputoPerdite
  | art262c4secondo | art257c3 | art352c3 | art355c2   -- reduce in the last return filed
  | art262c4primo                                       -- reduce in the following returns
  deriving DecidableEq, Repr

/-- Where the carried-forward losses are reduced. -/
inductive DoveRiduzione | ultimaDichiarazione | dichiarazioniSuccessive
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 243 5
After losses are offset against higher assessed income, the carried-forward
losses (artt. 8 and 93 TU redditi) are reduced in the last return filed;
for the art. 262 c. 4 first-period offset, in the returns following the
one adjusted (with assessment under art. 262 cc. 1–2 if higher income
results). -/
def dovePerditeRidotte : ScomputoPerdite → DoveRiduzione
  | .art262c4primo => .dichiarazioniSuccessive
  | _ => .ultimaDichiarazione

def perditeResidue (riportabili utilizzate : Euro) : Euro := max 0 (riportabili - utilizzate)

/-- @fonte tu_adempimenti 243 6
Liquidated figures «si considerano, a tutti gli effetti, come dichiarati». -/
def datiDichiarati (d : DatiLiquidazione) : DatiLiquidazione := correzioni d

/-! ## Art. 244 — Tassazione separata -/

/-- @fonte tu_adempimenti 244 1
Outcome of liquidation of separately taxed income sent by registered mail;
payment by pre-filled F24; if unpaid within thirty days of receipt, entry
on the roll with the art. 38 c. 2 TU sanzioni penalty and interest (art.
97 TU versamenti) from the first day of the second month after the
communication was prepared. Returns (payment deadline, start of interest). -/
def tassazioneSeparataTermini (ricevimento elaborazione : Data) : Data × Data :=
  (ricevimento.addGiorni 30, ⟨(elaborazione.addMesi 2).anno, (elaborazione.addMesi 2).mese, 1⟩)

theorem interessi_separata : (tassazioneSeparataTermini ⟨2026, 5, 10⟩ ⟨2026, 3, 15⟩).2 = ⟨2026, 5, 1⟩ := by decide

/-! ## Art. 245 — Controllo formale -/

/-- @fonte tu_adempimenti 245 1
Formal control «entro il 31 dicembre del secondo anno successivo a quello
di presentazione», on selective criteria. -/
def termineControlloFormale (annoPresentazione : Int) : Data := Data.fineAnno (annoPresentazione + 2)

/-- Data for formal control (c. 2). -/
structure DatiControlloFormale where
  ritenuteDichiarate : Euro
  ritenuteDocumentate : Euro            -- a)
  detrazioniDichiarate : Euro
  detrazioniDocumentate : Euro          -- b)
  deduzioniDichiarate : Euro
  deduzioniDocumentate : Euro           -- c)
  creditiSpettanti : Euro               -- d)
  redditiPiuDichiarazioni : List Euro   -- e)

/-- @fonte tu_adempimenti 245 2 a
@fonte tu_adempimenti 245 2 b
@fonte tu_adempimenti 245 2 c
@fonte tu_adempimenti 245 2 d
@fonte tu_adempimenti 245 2 e
@fonte tu_adempimenti 245 2 f
Without prejudice to assessment, offices may exclude withholdings not
documented (a), deductions from tax (b) and from income (c) not due on the
documents or art. 7 c. 7 lists; determine tax credits (d); liquidate IRPEF
on the sum of incomes from several returns of the same year (e); correct
withholding agents' errors (f). Returns (allowed withholdings, allowed
tax deductions, allowed income deductions, total income). -/
def esitoControlloFormale (d : DatiControlloFormale) : Euro × Euro × Euro × Euro :=
  (min d.ritenuteDichiarate d.ritenuteDocumentate,
   min d.detrazioniDichiarate d.detrazioniDocumentate,
   min d.deduzioniDichiarate d.deduzioniDocumentate,
   d.redditiPiuDichiarazioni.foldl (· + ·) 0)

/-- @fonte tu_adempimenti 245 3
The taxpayer or withholding agent is invited (also by phone, in writing or
electronically) to clarify and to produce receipts and documents. -/
inductive ModalitaInvito | telefonica | scritta | telematica
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 245 4
Offices do not request documents on information in the anagrafe tributaria
or transmitted by third parties, unless to verify subjective requirements
not shown there or data inconsistent with the return; such requests are
«inefficaci». -/
def richiestaDocumentoEfficace (datoGiaPosseduto requisitoSoggettivoNonDesumibile
    datiDifformi : Bool) : Bool :=
  !datoGiaPosseduto || requisitoSoggettivoNonDesumibile || datiDifformi

/-- @fonte tu_adempimenti 245 5
The outcome is communicated with reasons; the taxpayer may point out
elements within sixty days of receipt. -/
def termineSegnalazioneControlloFormale (ricevimento : Data) : Data := ricevimento.addGiorni 60

/-! ## Art. 246 — Cessioni dei crediti -/

/-- Risk profile criteria (c. 1 a)–c)). -/
structure ProfiliRischio where
  incoerenzaAnagrafe : Bool     -- a)
  rischioCreditiSoggetti : Bool -- b)
  precedentiCessioni : Bool     -- c)

/-- @fonte tu_adempimenti 246 1
@fonte tu_adempimenti 246 1 a
@fonte tu_adempimenti 246 1 b
@fonte tu_adempimenti 246 1 c
Within five working days of the communication the Agenzia may suspend for
up to thirty days the effects of credit transfer communications (artt.
121–122 DL 34/2020) presenting risk profiles a)–c). Returns whether a
suspension is lawful (working days elapsed, days of suspension). -/
def sospensioneLegittima (p : ProfiliRischio) (giorniLavorativiTrascorsi giorniSospensione : Nat) : Bool :=
  (p.incoerenzaAnagrafe || p.rischioCreditiSoggetti || p.precedentiCessioni) &&
  giorniLavorativiTrascorsi ≤ 5 && giorniSospensione ≤ 30

/-- Effect of the communication. -/
inductive EffettoComunicazione | nonEffettuata | efficace | sospesa
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 246 2
Risks confirmed: communication deemed not made (outcome notified); not
confirmed, or suspension period elapsed: it takes effect. -/
def effettoComunicazione (sospesa : Bool) (esito : Option Bool) (periodoDecorso : Bool) : EffettoComunicazione :=
  if !sospesa then .efficace else
  match esito with
  | some true => .nonEffettuata
  | some false => .efficace
  | none => if periodoDecorso then .efficace else .sospesa

/-- @fonte tu_adempimenti 246 3
All credits of transfers deemed not made are checked in any case within
the legal terms. -/
def controlloObbligatorio (e : EffettoComunicazione) : Bool := e == .nonEffettuata

/-- @fonte tu_adempimenti 246 4
AML-obliged entities do not acquire the credit where the conditions of
artt. 35 and 42 D.Lgs. 231/2007 (suspicious transaction / abstention) are
met. -/
def acquisizioneConsentita (presuppostiArt35o42 : Bool) : Bool := !presuppostiArt35o42

/-- @fonte tu_adempimenti 246 5
@fonte tu_adempimenti 246 7
If unused credits from options under art. 121 c. 1 a)–b) become unusable
for reasons other than expiry, the last transferee communicates it within
thirty days of knowledge (from 1 Dec 2023); failure is sanctioned under
art. 69-quinquies TU sanzioni. Returns the deadline, if due. -/
def termineComunicazioneInutilizzabilita (conoscenza : Data) (causaDiversaDaScadenza : Bool) : Option Data :=
  if causaDiversaDaScadenza && Data.le ⟨2023, 12, 1⟩ conoscenza then some (conoscenza.addGiorni 30) else none

def sanzionabileArt69quinquies (termine : Option Data) (comunicazione : Option Data) : Bool :=
  match termine, comunicazione with
  | some t, some c => Data.lt t c
  | some _, none => true
  | none, _ => false

/-! ## Art. 247 — Atti di recupero -/

/-- Kind of unlawfully used credit. -/
inductive TipoCredito | nonSpettante | inesistente
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 247 1 a
@fonte tu_adempimenti 247 1 c
A reasoned recovery act, notified under artt. 266 and 268, for credits
used in set-off (art. 3 TU versamenti), «a pena di decadenza» by 31 Dec of
the fifth (non-spettanti) or eighth (inesistenti) year after use. Not for
sums under DL 36/2002 art. 1 c. 3 and DL 282/2002 art. 1 c. 2. -/
def termineRecuperoCrediti (t : TipoCredito) (annoUtilizzo : Int) : Data :=
  Data.fineAnno (annoUtilizzo + match t with | .nonSpettante => 5 | .inesistente => 8)

theorem recupero_inesistente : termineRecuperoCrediti .inesistente 2026 = ⟨2034, 12, 31⟩ := by decide

def attoRecuperoApplicabile (escluseDL36_282 : Bool) : Bool := !escluseDL36_282

/-- @fonte tu_adempimenti 247 1 b
Artt. 18 c. 3 and 20 c. 3 TU sanzioni apply (immediate imposition of
penalties with the act).
@parziale only the renvoi is recorded; the content is in TU sanzioni -/
def norme_sanzioni_applicabili : List (Nat × Nat) := [(18, 3), (20, 3)]

/-- @fonte tu_adempimenti 247 1 d
Payment in full within the appeal term, without set-off; failing that,
entry on the roll even if not final (art. 95 TU versamenti). -/
def iscrizioneRuoloRecupero (pagatoPerIntero : Bool) (conCompensazione : Bool) (termineRicorsoDecorso : Bool) : Bool :=
  termineRicorsoDecorso && (!pagatoPerIntero || conCompensazione)

/-- @fonte tu_adempimenti 247 1 e
@fonte tu_adempimenti 247 1 g
Acts issued before the return deadline: office of the domicile in the
previous period; for g) acts: office of the domicile when the violation was
committed, failing which the unit named by the Director. -/
def ufficioRecupero (primaTermineDichiarazione : Bool) (domicilioPrecedente domicilioViolazione : Option String) : String :=
  if primaTermineDichiarazione then domicilioPrecedente.getD "articolazione designata dal direttore"
  else domicilioViolazione.getD "articolazione designata dal direttore"

/-- Courts. -/
inductive Giudice | tributario | ordinario | amministrativo
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 247 1 f
Disputes on recovery acts: TU giustizia tributaria (D.Lgs. 175/2024). -/
def giudiceAttoRecupero : Giudice := .tributario

/-- @fonte tu_adempimenti 247 1 g
Absent specific rules, letters a), b), d), f) also apply to recovery of
unpaid taxes and amounts, incl. contributions and tax benefits unduly
obtained and credit transfers without requirements; notified «a pena di
decadenza» by 31 Dec of the fifth year after the violation, save longer
terms. -/
def termineRecuperoGenerale (annoViolazione : Int) (terminePiuAmpio : Option Data) : Data :=
  let base := Data.fineAnno (annoViolazione + 5)
  match terminePiuAmpio with
  | some t => if Data.lt base t then t else base
  | none => base

/-- @fonte tu_adempimenti 247 2
Recovery acts for State aid and de minimis tax measures whose amount is
determined only in the return (art. 10 DM 115/2017): by 31 Dec of the eighth
year after receipt, use or violation. -/
def termineRecuperoAiuti (anno : Int) : Data := Data.fineAnno (anno + 8)

/-! ## Art. 248 — Contributi a fondo perduto -/

/-- @fonte tu_adempimenti 248 1
Covid non-repayable grants not due (also after anti-mafia check failure)
are recovered with art. 247 acts, penalties as in art. 38 c. 7 TU sanzioni
and interest (art. 97 TU versamenti); tax courts have jurisdiction except
for grants under art. 1 c. 1 DL 137/2020 and art. 25 c. 1 DL 34/2020.
Returns the amount recovered (excluding penalties and interest). -/
def contributoDaRecuperare (erogato spettante : Euro) : Euro := max 0 (erogato - spettante)

def giudiceTributarioContributo (art1c1DL137 art25c1DL34 : Bool) : Bool := !(art1c1DL137 || art25c1DL34)

/-- @fonte tu_adempimenti 248 2
If the business ceases after payment, the signatory of the application
keeps the supporting documents and the recovery act is issued against
the signatory. -/
def destinatarioRecuperoContributo (cessata : Bool) (percettore firmatario : String) : String :=
  if cessata then firmatario else percettore

/-! ## Art. 249 — Altre agevolazioni -/

/-- @fonte tu_adempimenti 249 1
@fonte tu_adempimenti 249 2
@fonte tu_adempimenti 249 4
@fonte tu_adempimenti 249 6
For benefits under artt. 121–122 DL 34/2020 the Agenzia uses the powers of
titoli I–III; unpaid amounts (incl. credit transfers without requirements)
are recovered by an art. 247 act with penalties and interest; tax courts
have jurisdiction. -/
def recuperoArt249 (dovuto versato : Euro) : Euro := max 0 (dovuto - versato)

/-- @fonte tu_adempimenti 249 3
Notification «a pena di decadenza» by 31 Dec of the fifth year after the
violation, save different terms. -/
def termineRecuperoArt249 (annoViolazione : Int) (diverso : Option Data) : Data :=
  diverso.getD (Data.fineAnno (annoViolazione + 5))

/-- @fonte tu_adempimenti 249 5
Competence: office of the fiscal domicile (artt. 264–265) when the
violation was committed; otherwise the unit designated by the Director. -/
def ufficioArt249 (domicilioViolazione : Option String) : String :=
  domicilioViolazione.getD "articolazione designata dal direttore"

/-! ## Art. 250 — Proroga aiuti di Stato -/

/-- @fonte tu_adempimenti 250 1
For State aid / de minimis whose registration (art. 10 c. 6 DM 115/2017)
the authorities omitted, notification terms of acts under artt. 247 c. 2,
249 and 293 c. 3 expiring between 31 Dec 2023 and 31 Dec 2027 are extended
by two years. -/
def termineProrogato (termine : Data) (registrazioneOmessa : Bool) : Data :=
  if registrazioneOmessa && Data.le ⟨2023, 12, 31⟩ termine && Data.le termine ⟨2027, 12, 31⟩ then
    termine.addAnni 2 else termine

theorem proroga_esempio : termineProrogato ⟨2025, 12, 31⟩ true = ⟨2027, 12, 31⟩ := by decide

/-! ## Art. 251 — Accollo -/

/-- @fonte tu_adempimenti 251 1
@fonte tu_adempimenti 251 2
@fonte tu_adempimenti 251 3
Whoever assumes another's tax debt pays it in the ordinary ways, never by
setting off its own credits; payments in breach count as not made; recovery
acts, «a pena di decadenza» by 31 Dec of the eighth year after the payment
order, impose the art. 38-bis penalties and recover from the debtor the
amount and interest, with the assuming party jointly liable.
Returns (payment valid?, notification deadline). -/
def accollo (conCompensazione : Bool) (annoDelega : Int) : Bool × Option Data :=
  if conCompensazione then (false, some (Data.fineAnno (annoDelega + 8))) else (true, none)

/-! ## Art. 252 — Controllo delle dichiarazioni -/

/-- @fonte tu_adempimenti 252 1
Controls on selective criteria fixed annually by the Minister, aimed with
priority at subjects other than manufacturing firms working on contract for
others for at least 90%. Returns whether a subject is in the priority
pool. -/
def prioritario (manifatturiera : Bool) (quotaContoTerzi : Nat) : Bool :=
  !(manifatturiera && quotaContoTerzi ≥ 90)

/-- Kind of assessment following the controls. -/
inductive TipoAccertamento | rettifica | dUfficio
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 252 2
Results lead to rectification of filed returns and to assessments ex
officio for omitted returns. -/
def tipoAccertamento (dichiarazionePresentata : Bool) : TipoAccertamento :=
  if dichiarazionePresentata then .rettifica else .dUfficio

/-- @fonte tu_adempimenti 252 3
Income apparently of others is attributed to the taxpayer when it is shown,
also by grave, precise and concordant presumptions, that he is the
effective owner through a nominee. -/
def imputazioneInterposizione (provaPossessoEffettivo presunzioniGPC : Bool) : Bool :=
  provaPossessoEffettivo || presunzioniGPC

/-- @fonte tu_adempimenti 252 4
The taxpayer «puo' comunque richiedere un parere» on applying c. 3 to the
concrete case (art. 11 c. 1 a) Statuto): an interpello is admissible on
the interposition rule.
@parziale the ruling procedure is in the Statuto -/
def interpelloInterposizioneAmmesso (questioneSuComma3 : Bool) : Bool := questioneSuComma3

/-- @fonte tu_adempimenti 252 5
The nominee who proves having paid tax on income later attributed may get
a refund once the assessment of the principal is final, capped at the tax
actually collected from it. -/
def rimborsoInterposto (pagatoInterposto riscossoDaInterponente : Euro) (definitivo : Bool) : Euro :=
  if definitivo then min pagatoInterposto riscossoDaInterponente else 0

/-! ## Art. 252-bis -/

/-- @fonte tu_adempimenti 252-bis 1
A gap between agreed price and market value «puo' costituire un indice
sintomatico» of higher income or non-inherence «soltanto in presenza di
ulteriori elementi indiziari» that, with the gap, are grave, precise and
concordant, «o, in ogni caso, qualora la difformita' … risulti manifesta e
rilevante». -/
def difformitaRilevante (difformita ulterioriElementiGPC manifestaERilevante : Bool) : Bool :=
  difformita && (ulterioriElementiGPC || manifestaERilevante)

/-!
@nonnormativo tu_adempimenti 246 6 delegation to the Agenzia director's measure of criteria and terms
@nonnormativo tu_adempimenti 251 4 delegation to the Agenzia director's measure of technical modalities
-/

end LeanLeggi.Codice.Adempimenti.ParteB
