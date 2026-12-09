import LeanLeggi.Codice.Versamenti.Art072_088
/-!
# TU versamenti e riscossione (D.Lgs. 33/2025), artt. 89–104
Riscossione mediante ruolo: definizioni, ruoli, importo minimo, iscrizioni
definitive e provvisorie, decadenza dalle rateazioni, interessi, cartella di
pagamento e sua notificazione, pagamento.

Non-normative commi in this file:

@nonnormativo tu_versamenti 91 2 pure delegation to a DM on the data, times and procedure of rolls
-/
namespace LeanLeggi.Codice.Versamenti
open LeanLeggi.Codice

/-! ## Art. 89 — Definizioni -/

/-- A roll: list of debtors and amounts formed by the office for collection
through the agente (art. 89 c. 1 b). -/
structure Quota where
  codiceFiscale : String
  /-- d) «quota»: total entered in one roll against one debtor -/
  importo : Euro

/-- @fonte tu_versamenti 89 1
a) agente della riscossione: the body of DL 193/2016 art. 1; b) ruolo:
the list of debtors and sums; c) ufficio: the Agenzia structure (or the
creditor body for part I title V and part II title I); d) quota: the total
against one debtor in one roll; e) ambito: the territorial circumscription
as at 30 September 2006. -/
structure Ruolo where
  ambito : Nat
  straordinario : Bool
  quote : List Quota
  /-- day the roll becomes enforceable (signature, art. 91 c. 4) -/
  esecutivoDal : Option Giorno

def Ruolo.quotaDi (r : Ruolo) (cf : String) : Euro :=
  somma ((r.quote.filter fun q => q.codiceFiscale == cf).map Quota.importo)

/-! ## Art. 90 — Oggetto e specie -/

/-- What may be put on a roll. -/
inductive VoceRuolo | imposta | sanzione | interessi
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 90 1
«Nei ruoli sono iscritte le imposte, le sanzioni e gli interessi.» -/
def vociIscrivibili : List VoceRuolo := [.imposta, .sanzione, .interessi]

/-- @fonte tu_versamenti 90 2
«I ruoli si distinguono in ordinari e straordinari» (the `straordinario`
flag of `Ruolo`). -/
inductive SpecieRuolo | ordinario | straordinario
  deriving DecidableEq, Repr

def Ruolo.specie (r : Ruolo) : SpecieRuolo := if r.straordinario then .straordinario else .ordinario

/-- @fonte tu_versamenti 90 3
Extraordinary rolls are formed «quando vi e' fondato pericolo per la
riscossione». -/
def ruoloStraordinarioAmmesso (fondatoPericolo : Bool) : Bool := fondatoPericolo

/-! ## Art. 91 — Formazione e contenuto -/

/-- @fonte tu_versamenti 91 1
Separate rolls per territorial ambito; each includes all sums due by
taxpayers domiciled in municipalities of that ambito. -/
def ambitoCompetente (ambitoDelComune : String → Nat) (comuneDomicilioFiscale : String) : Nat :=
  ambitoDelComune comuneDomicilioFiscale

/-- Mandatory indications of art. 91 c. 3. -/
structure Iscrizione where
  codiceFiscale : Bool
  specie : Bool
  dataEsecutivita : Bool
  riferimentoAccertamento : Bool
  motivazione : Bool

/-- @fonte tu_versamenti 91 3
The roll must show tax code, kind, enforceability date and the prior
assessment or, failing that, a (even brief) reason; «in difetto di tali
indicazioni non puo' farsi luogo all'iscrizione». -/
def iscrizioneAmmessa (i : Iscrizione) : Bool :=
  i.codiceFiscale && i.specie && i.dataEsecutivita && (i.riferimentoAccertamento || i.motivazione)

/-- @fonte tu_versamenti 91 4
Signed (also electronically) by the head of office or delegate; «Con la
sottoscrizione il ruolo diviene esecutivo». -/
def esecutivita (sottoscrizione : Option Giorno) : Option Giorno := sottoscrizione

/-- Prejudices of art. 91 c. 5 a)–f). -/
inductive Pregiudizio
  | a_contrattiPubblici | b_pagamentiPA | c_perditaBeneficioPA | d_crisiImpresa
  | e_finanziamento | f_cessioneAzienda
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 91 5
«L'estratto di ruolo non e' impugnabile.» The roll and a cartella claimed
invalidly served can be challenged directly only if the debtor proves one of
the prejudices a)–f). -/
inductive AttoImpugnato | estrattoDiRuolo | ruoloOCartellaInvalidamenteNotificata
  deriving DecidableEq, Repr

def impugnabileDirettamente (a : AttoImpugnato) (pregiudizioProvato : Option Pregiudizio) : Bool :=
  a == .ruoloOCartellaInvalidamenteNotificata && pregiudizioProvato.isSome

/-! ## Art. 92 — Importo minimo -/

/-- @fonte tu_versamenti 92 1
From 1 July 2012 no assessment, roll or collection of State and regional tax
credits if the amount, with penalties and interest, «non superi, per
ciascun credito, l'importo di euro 30» per tax period. -/
def sottoSogliaMinima (importoConSanzioniEInteressi : Euro) : Bool := importoConSanzioniEInteressi ≤ euro 30

/-- @fonte tu_versamenti 92 2
Not when the credit arises from repeated failure to pay the same tax. -/
def siProcede (importo : Euro) (violazioneRipetutaStessoTributo : Bool) : Bool :=
  !sottoSogliaMinima importo || violazioneRipetutaStessoTributo

theorem art92 : siProcede (euro 30) false = false ∧ siProcede (euro 30) true = true := by decide

/-! ## Art. 93 — Iscrizioni definitive -/

/-- Titles of definitive entry (art. 93 c. 1 a–d). -/
inductive TitoloDefinitivo
  | a_liquidazione243_245 | b_accertamentoDefinitivo | c_redditiCatastali | d_interessiSanzioni
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 93 1
Entered definitively: a) taxes and withholdings assessed under TU
adempimenti artt. 243, 245 net of payments made; b) final assessments;
c) cadastral land income; d) related interest and penalties. Returns the
amount for a). -/
def iscrizioneDefinitivaLiquidazione (liquidato versato : Euro) : Euro := max 0 (liquidato - versato)

/-! ## Art. 94 — Iscrizioni provvisorie -/

/-- @fonte tu_versamenti 94 1
Taxes, contributions and premiums on assessments not yet final, with
interest, are entered provisionally after notice «per un terzo» of the
amounts. -/
def iscrizioneProvvisoria (impostaAccertata : Euro) (accertamentoNotificato : Bool) : Euro :=
  if accertamentoNotificato then impostaAccertata / 3 else 0

/-- @fonte tu_versamenti 94 2
If a MAP under directive 2017/1852 is pending and the trial is suspended
(TU giustizia tributaria art. 88 c. 3 b), collection of the c. 1 amounts is
suspended until the procedure ends. -/
def sospesaPerMAP (istanzaMAP processoSospeso proceduraConclusa : Bool) : Bool :=
  istanzaMAP && processoSospeso && !proceduraConclusa

/-- @fonte tu_versamenti 94 3
Also suspended if the art. 96 TU giustizia tributaria request is granted. -/
def riscossioneProvvisoriaSospesa (map istanzaArt96Accolta : Bool) : Bool := map || istanzaArt96Accolta

/-- @fonte tu_versamenti 94 4
cc. 1–3 also apply to withholdings owed by withholding agents on
non-final assessments. -/
def iscrizioneProvvisoriaRitenute (ritenuteAccertate : Euro) (notificato : Bool) : Euro :=
  iscrizioneProvvisoria ritenuteAccertate notificato

/-! ## Art. 95 — Ruoli straordinari -/

/-- @fonte tu_versamenti 95 1
In extraordinary rolls, taxes, interest and penalties go in «per l'intero
importo» of the notice, even if not final. -/
def importoIscrivibile (r : SpecieRuolo) (importoAvviso : Euro) (definitivo notificato : Bool) : Euro :=
  match r with
  | .straordinario => importoAvviso
  | .ordinario => if definitivo then importoAvviso else iscrizioneProvvisoria importoAvviso notificato

/-! ## Art. 96 — Inadempimenti nelle rateazioni -/

/-- A paid instalment. -/
structure Rata where
  dovuto : Euro
  versato : Euro
  scadenza : Giorno
  pagamento : Option Giorno

/-- @fonte tu_versamenti 96 3
No forfeiture for minor failures: a) shortfall not above 3% «e, in ogni
caso, a 10.000 euro»; b) first instalment late by not more than seven days. -/
def lieveInadempimento (r : Rata) (prima : Bool) : Bool :=
  let carenza := r.dovuto - r.versato
  let insuffLieve := carenza ≤ 0 || (100 * carenza ≤ 3 * r.dovuto && carenza ≤ euro 10000)
  let ritardoLieve := match r.pagamento with
    | some p => p ≤ r.scadenza || (prima && p ≤ r.scadenza + 7)
    | none => false
  insuffLieve && ritardoLieve

/-- @fonte tu_versamenti 96 1
Instalments under TU adempimenti art. 292 cc. 7–11: missing the first by its
deadline, or another by the next instalment's deadline, means forfeiture and
roll entry of the residual tax, interest and penalties in full. `scadenzaSuccessiva`
= deadline of the following instalment. -/
def decadenzaRateazione292 (r : Rata) (prima : Bool) (scadenzaSuccessiva : Giorno) : Bool :=
  !lieveInadempimento r prima &&
  (r.versato < r.dovuto || match r.pagamento with
    | none => true
    | some p => if prima then p > r.scadenza else p > scadenzaSuccessiva)

/-- @fonte tu_versamenti 96 2
Adesione instalments (art. 353): missing a non-first instalment by the next
deadline means forfeiture and roll entry, plus the art. 38 TU sanzioni penalty
«aumentata della meta'» on the residual tax. Returns the extra penalty given
the art. 38 rate (percent). -/
def sanzioneDecadenzaAdesione (residuoImposta : Euro) (aliquotaArt38 : Int) : Euro :=
  pct residuoImposta (aliquotaArt38 * 3) 200

/-- @fonte tu_versamenti 96 2
Forfeiture of adesione instalments: only a non-first instalment counts here
(«una delle rate diverse dalla prima»), missed by the deadline of the next
one; the first instalment is governed by c. 4 b). Minor failures (c. 3)
excluded as in c. 1. -/
def decadenzaRateazione353 (r : Rata) (scadenzaSuccessiva : Giorno) : Bool :=
  decadenzaRateazione292 r false scadenzaSuccessiva

/-- @fonte tu_versamenti 96 4
The minor-failure rule also covers a) single payments under art. 292 cc. 2,
6 and b) single payment or first instalment under art. 353 c. 1. -/
inductive VersamentoCoperto | rata | unicaSoluzione292 | unicaOPrimaRata353 | altroVersamento
  deriving DecidableEq, Repr

def lieveInadempimentoApplicabile (v : VersamentoCoperto) : Bool := v != .altroVersamento

/-- @fonte tu_versamenti 96 5
In c. 3 cases, and for a non-first instalment paid late but within the next
deadline, the unpaid fraction, the art. 38 penalty on the unpaid or late
amount, and interest are put on the roll. Returns the base of that penalty. -/
def baseSanzioneLieve (r : Rata) : Euro :=
  let carenza := max 0 (r.dovuto - r.versato)
  match r.pagamento with
  | some p => if p > r.scadenza then r.dovuto else carenza
  | none => r.dovuto

/-- @fonte tu_versamenti 96 6
No such entry if the taxpayer uses ravvedimento (TU sanzioni art. 14) by
the next instalment's deadline or, for the last or single payment, within
ninety days of the deadline. -/
def iscrizioneEvitata (ravvedimento : Option Giorno) (ultimaOUnica : Bool) (scadenza scadenzaSuccessiva : Giorno) : Bool :=
  match ravvedimento with
  | none => false
  | some g => if ultimaOUnica then g ≤ scadenza + 90 else g ≤ scadenzaSuccessiva

/-! ## Art. 97 — Interessi per ritardata iscrizione -/

/-- @fonte tu_versamenti 97 1
On taxes from assessment of returns or ex officio assessment, interest «al
tasso del 4 per cento annuo» from the day after the payment deadline to
delivery of the roll; for MAP agreements of general interpretation, from the
agreement date. -/
def interessiRitardataIscrizione (imposta : Euro) (scadenza consegnaRuolo : Giorno) (accordoMAP : Option Giorno) : Euro :=
  let dal := (accordoMAP.getD (scadenza + 1))
  let giorni := max 0 (consegnaRuolo - dal + 1)
  imposta * 4 * giorni / (100 * 365)

theorem art97_un_anno : interessiRitardataIscrizione 36500 0 365 none = 1460 := by decide

/-! ## Art. 98 — Interessi per dilazione -/

/-- @fonte tu_versamenti 98 1
Instalments under art. 105 c. 1 bear interest at the DM rate (l. 244/2007
art. 1 c. 150). Rate in basis points a year; simple interest. -/
def interessiDilazione (residuo : Euro) (tassoBp : Int) (giorni : Int) : Euro :=
  residuo * tassoBp * giorni / (10000 * 365)

/-- @fonte tu_versamenti 98 2
The interest is fixed in the decision granting the instalments and collected
with the tax at the set deadlines. Returns the schedule (capital, interest). -/
def pianoConInteressi (rate : List (Euro × Int)) (tassoBp : Int) : List (Euro × Euro) :=
  rate.map fun (q, giorni) => (q, interessiDilazione q tassoBp giorni)

/-- @fonte tu_versamenti 98 3
General and special liens on income taxes extend to the whole deferral and
cover art. 97 interest too. -/
def coperteDaPrivilegio (imposta interessi97 interessi98 : Euro) : Euro := imposta + interessi97 + interessi98

/-! ## Art. 99 — Attribuzione degli interessi -/

/-- @fonte tu_versamenti 99 1
Interest of artt. 97 and 98 goes to the body receiving the tax. -/
def enteBeneficiarioInteressi (enteGettito : String) : String := enteGettito

/-! ## Art. 100 — Consegna del ruolo -/

/-- @fonte tu_versamenti 100 1
The office delivers separate rolls per territorial ambito (DM sets how and
when only electronically). -/
def ruoliSeparati (ruoli : List Ruolo) : Bool :=
  let ambiti := ruoli.map Ruolo.ambito
  ambiti.eraseDups.length == ambiti.length

/-! ## Art. 101 — Cartella di pagamento -/

/-- Origin of the sums, for the art. 101 c. 1 deadlines. -/
inductive OrigineSomme
  /-- a) liquidazione art. 243: `annoUltimaRata` if the payment term falls
  after 31 December of the filing year -/
  | liquidazione243 (annoUltimaRata : Option Nat)
  /-- a) second part: withholding agent's return, TU redditi art. 21 sums -/
  | sostitutoArt21
  /-- b) controllo formale art. 245 -/
  | controlloFormale245
  /-- c) assessment that became final in `annoDefinitivo` -/
  | accertamento (annoDefinitivo : Nat)
  /-- d) instalment default of art. 96; year of the last instalment -/
  | inadempimento96 (annoUltimaRata : Nat)

/-- @fonte tu_versamenti 101 1
The cartella must be served, on pain of forfeiture, by 31 December of:
a) the third year after the return (or after the last instalment deadline
if beyond the filing year) for art. 243 sums; the fourth for withholding
agents' art. 21 sums; b) the fourth for art. 245 sums; c) the second after
the assessment became final; d) the third after the last instalment of the
plan. -/
def termineCartella (o : OrigineSomme) (annoPresentazione : Nat) : Data :=
  match o with
  | .liquidazione243 none => ⟨annoPresentazione + 3, 12, 31⟩
  | .liquidazione243 (some a) => ⟨a + 3, 12, 31⟩
  | .sostitutoArt21 => ⟨annoPresentazione + 4, 12, 31⟩
  | .controlloFormale245 => ⟨annoPresentazione + 4, 12, 31⟩
  | .accertamento a => ⟨a + 2, 12, 31⟩
  | .inadempimento96 a => ⟨a + 3, 12, 31⟩

def cartellaTempestiva (o : OrigineSomme) (annoPresentazione : Nat) (notifica : Data) : Bool :=
  Data.leq notifica (termineCartella o annoPresentazione)

theorem art101_esempio : termineCartella (.liquidazione243 none) 2027 = ⟨2030, 12, 31⟩ := by decide

/-- Insolvency events of art. 101 c. 2. -/
inductive EventoCrisi
  | a1_revocaMancataApprovazioneConcordato | a2_risoluzioneAnnullamentoConcordato
  | b_accordoRistrutturazione            -- end of CCII art. 63 c. 8 term or annulment
  | c1_revocaConcordatoMinore | c2_revocaPianoConsumatore
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 101 2
For pre-procedure credits not yet on the roll, by 31 December of the third
year after the event: a) revocation/non-approval or resolution/annulment of
the concordato preventivo; b) end of the art. 63 c. 8 term or annulment of
the restructuring agreement; c) revocation of the concordato minore or of
the consumer plan. -/
def termineCartellaCrisi (_ : EventoCrisi) (annoEvento : Nat) : Data := ⟨annoEvento + 3, 12, 31⟩

/-- @fonte tu_versamenti 101 3
If judicial liquidation follows the closure of c. 2 a) or b) procedures,
the agente files the claim (art. 188 c. 4) without serving a cartella. -/
def cartellaNecessaria (liquidazioneGiudizialeDopoChiusuraAoB : Bool) : Bool := !liquidazioneGiudizialeDopoChiusuraAoB

/-- @fonte tu_versamenti 101 4
The cartella orders payment «entro il termine di sessanta giorni dalla
notificazione», warning of enforcement. -/
def scadenzaPagamentoCartella (notifica : Giorno) : Giorno := notifica + 60

/-- @fonte tu_versamenti 101 5
The cartella also states the date the roll became enforceable. -/
def cartellaCompleta (intimazione avvertimento dataEsecutivita conformeModello : Bool) : Bool :=
  intimazione && avvertimento && dataEsecutivita && conformeModello

/-- @fonte tu_versamenti 101 6
For the payment deadline «il sabato e' considerato giorno festivo». Given a
holiday predicate and a weekday function (0 = Monday … 5 = Saturday, 6 =
Sunday), the working-day predicate. -/
def lavorativoCartella (festivo : Giorno → Bool) (giornoSettimana : Giorno → Nat) (g : Giorno) : Bool :=
  !festivo g && giornoSettimana g < 5

def pagamentoCartellaTempestivo (festivo : Giorno → Bool) (gs : Giorno → Nat) (notifica pagamento : Giorno) : Bool :=
  tempestivo (lavorativoCartella festivo gs) (scadenzaPagamentoCartella notifica) pagamento

/-- @fonte tu_versamenti 101 7
c. 2 and artt. 189, 191 still apply, within these limits, to procedures of
CCII art. 390 cc. 1–2 (pre-CCII insolvency procedures). -/
def applicaComma2 (proceduraCCII proceduraArt390 : Bool) : Bool := proceduraCCII || proceduraArt390

/-! ## Art. 102 — Notificazione -/

/-- Who may serve. -/
inductive Notificatore | ufficialeRiscossione | abilitatoAgente | messoComunale | poliziaMunicipale | raccomandata | pec
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 102 1
Service by collection officers or persons authorised by the agente, or under
convention by municipal messengers or police (several formalities within 30
days by different persons); or by registered mail with return receipt, in a
sealed envelope, effective on the date on the receipt signed by a c. 3
person or the porter. Returns the service date. -/
def dataNotifica (n : Notificatore) (dataAvvisoRicevimento ultimaFormalita primaFormalita : Giorno)
    (convenzioneComune : Bool) : Option Giorno :=
  match n with
  | .raccomandata => some dataAvvisoRicevimento
  | .messoComunale | .poliziaMunicipale =>
    if convenzioneComune && ultimaFormalita ≤ primaFormalita + 30 then some ultimaFormalita else none
  | _ => some ultimaFormalita

/-- @fonte tu_versamenti 102 2
Service may also be made to digital domiciles under TU adempimenti art. 268. -/
def notificaDigitaleAmmessa (domicilioDigitaleArt268 : Bool) : Bool := domicilioDigitaleArt268

/-- @fonte tu_versamenti 102 3
On hand delivery to the addressee, family members, household, office or
business staff, the recipient need not sign the original. -/
def firmaConsegnatarioRichiesta (consegnaAManiOFamiliari : Bool) : Bool := !consegnaAManiOFamiliari

/-- @fonte tu_versamenti 102 4
In c.p.c. art. 140 cases service follows TU adempimenti art. 266 and is
complete «nel giorno successivo a quello in cui l'avviso del deposito e'
affisso nell'albo del comune». -/
def notificaIrreperibilita (affissione : Giorno) : Giorno := affissione + 1

/-- @fonte tu_versamenti 102 5
The agente keeps the copy with the service report or receipt «per cinque
anni» and shows it on request. -/
def obbligoConservazioneCartella (anniDallaNotifica : Nat) : Bool := anniDallaNotifica < 5

/-- @fonte tu_versamenti 102 6
Otherwise TU adempimenti art. 266 applies; for non-residents its cc. 4–5. -/
def regolaResidua (residente : Bool) : String :=
  if residente then "TU adempimenti art. 266" else "TU adempimenti art. 266 cc. 4-5"

/-! ## Art. 103 — Domicilio digitale -/

/-- @fonte tu_versamenti 103 1
The agente's acts that need no formal service may be sent to digital
domiciles under TU adempimenti art. 268. -/
def comunicazioneDigitaleAmmessa (richiedeNotifica domicilioDigitale : Bool) : Bool :=
  !richiedeNotifica && domicilioDigitale

/-! ## Art. 104 — Pagamento delle somme iscritte a ruolo -/

inductive LuogoPagamento | sportelloAgente | ufficioPostale | banca | bonificoDallEstero
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 104 1
Payment at the agente's counters, post offices or banks; at post offices
and banks the costs, if any, are borne by the taxpayer. -/
def costiACaricoContribuente (l : LuogoPagamento) : Bool := l == .ufficioPostale || l == .banca

/-- @fonte tu_versamenti 104 2
From abroad, by bank transfer to the account shown in the cartella. -/
def luogoAmmesso (l : LuogoPagamento) (inItalia : Bool) : Bool :=
  if inItalia then l != .bonificoDallEstero else l == .bonificoDallEstero

/-- @fonte tu_versamenti 104 3
Payment means (also non-cash) set by provvedimento must show the tax code
and the tax paid. -/
def modalitaConforme (indicaCodiceFiscale indicaImposta : Bool) : Bool := indicaCodiceFiscale && indicaImposta

/-- Non-cash means of art. 104 c. 4. -/
inductive MezzoRuolo | contante | assegno | cartaCredito | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 104 4
Non-cash payment counts as omitted: a) if the cheque bounces or cannot be
paid; b) if the card issuer does not provide the funds. -/
def pagamentoOmesso (m : MezzoRuolo) (assegnoPagabile provvistaFornita : Bool) : Bool :=
  match m with
  | .assegno => !assegnoPagabile
  | .cartaCredito => !provvistaFornita
  | _ => false

end LeanLeggi.Codice.Versamenti
