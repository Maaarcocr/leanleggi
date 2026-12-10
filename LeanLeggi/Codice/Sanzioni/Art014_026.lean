import LeanLeggi.Codice.Sanzioni.VocabolarioA
/-!
# TU sanzioni tributarie (D.Lgs. 173/2024): artt. 14–26

Ravvedimento, transfer of business and corporate reorganizations, the
procedure for imposing sanctions, time limits, accessory sanctions,
suspension of refunds, collection.
-/
namespace LeanLeggi.Codice.Sanzioni
open LeanLeggi.Codice

/-! ## Art. 14 — Ravvedimento -/

/-- Facts about a regularization (art. 14). -/
structure FattiRavvedimento where
  /-- violation already ascertained (constatata) -/
  constatata : Bool
  /-- accessi, ispezioni, verifiche or other assessment activities started,
  formally known to the author or joint obligors -/
  accessiNoti : Bool
  /-- tax administered by the Agenzia delle entrate -/
  tributoEntrate : Bool
  /-- customs duty or excise administered by the Agenzia delle dogane -/
  tributoDoganeAccise : Bool
  /-- notified liquidation or assessment act (incl. communications under artt.
  243, 245, 276 TU adempimenti), or payment notice / assessment for customs -/
  notificaLiquidazioneOAccertamento : Bool
  /-- the violation is a mere failure to pay the tax or an advance -/
  soloMancatoPagamento : Bool
  /-- days from the violation (omission or error) to regularization -/
  giorniDallaViolazione : Nat
  /-- error/omission committed in a return: days from the filing deadline of
  that return to regularization -/
  giorniDalTermineDichiarazione : Option Nat
  /-- regularization within the filing deadline of the return for the year in
  which the violation was committed -/
  entroTermineDichiarazioneAnno : Bool
  /-- a periodic return is provided for the tax -/
  dichiarazionePeriodica : Bool
  /-- the schema di atto (art. 6-bis c. 3 L. 212/2000) has been communicated -/
  schemaAttoComunicato : Bool
  /-- a processo verbale of ascertainment (art. 24 L. 4/1929) exists -/
  verbaleConstatazione : Bool
  /-- the schema di atto relates to the violation in the verbale -/
  schemaRelativoAlVerbale : Bool
  /-- application for accertamento con adesione (art. 351 c. 3 TU adempimenti) -/
  istanzaAdesione : Bool
  /-- adhesion to the verbale (art. 350 TU adempimenti) communicated -/
  adesioneAlVerbale : Bool
  /-- violation of art. 31 c. 3 (memorization case) or c. 4, or art. 36 c. 9 -/
  esclusaLetteraF : Bool

/-- @fonte tu_sanzioni 14 2
For Agenzia delle entrate taxes and for customs duties and excises the
preclusion of c. 1 does not operate, «salva la notifica» of liquidation or
assessment acts (incl. communications of artt. 243, 245, 276 TU adempimenti)
or payment notices. -/
def preclusioneRavvedimento (f : FattiRavvedimento) : Bool :=
  if f.tributoEntrate || f.tributoDoganeAccise then f.notificaLiquidazioneOAccertamento
  else f.constatata || f.accessiNoti || f.notificaLiquidazioneOAccertamento

/-- @fonte tu_sanzioni 14 1
Alinea: the reduction is available «sempreche' la violazione non sia stata
gia' constatata e comunque non siano iniziati accessi, ispezioni, verifiche»
known to the author (subject to c. 2). -/
def ravvedimentoAmmesso (f : FattiRavvedimento) : Bool := !preclusioneRavvedimento f

/-- @fonte tu_sanzioni 14 1 a
«a un decimo del minimo, nei casi di mancato pagamento del tributo o di un
acconto, se esso viene eseguito nel termine di trenta giorni dalla data della
sua commissione». -/
def letteraA (f : FattiRavvedimento) : Option Frazione :=
  if f.soloMancatoPagamento && entroGiorni f.giorniDallaViolazione 30 then some (1, 10) else none

/-- @fonte tu_sanzioni 14 1 b
«a un nono del minimo» if regularized within ninety days of the omission or
error, or, for errors in a return, within ninety days of its filing
deadline. -/
def letteraB (f : FattiRavvedimento) : Option Frazione :=
  let dich := match f.giorniDalTermineDichiarazione with
    | some g => entroGiorni g 90
    | none => false
  if entroGiorni f.giorniDallaViolazione 90 || dich then some (1, 9) else none

/-- @fonte tu_sanzioni 14 1 c
«a un ottavo del minimo» if within the filing deadline of the return for the
year of the violation, or, with no periodic return, «entro un anno
dall'omissione o dall'errore» (365 days). -/
def letteraC (f : FattiRavvedimento) : Option Frazione :=
  let entro := if f.dichiarazionePeriodica then f.entroTermineDichiarazioneAnno
               else entroGiorni f.giorniDallaViolazione 365
  if entro then some (1, 8) else none

/-- @fonte tu_sanzioni 14 1 d
«a un settimo del minimo» if beyond that deadline (or beyond a year). -/
def letteraD (f : FattiRavvedimento) : Option Frazione :=
  if (letteraC f).isNone then some (1, 7) else none

/-- @fonte tu_sanzioni 14 1 e
«a un sesto del minimo» after communication of the schema di atto «non
preceduto da un verbale di constatazione», with no application for adesione. -/
def letteraE (f : FattiRavvedimento) : Option Frazione :=
  if f.schemaAttoComunicato && !f.verbaleConstatazione && !f.istanzaAdesione
  then some (1, 6) else none

/-- @fonte tu_sanzioni 14 1 f
«a un quinto del minimo» after the verbale di constatazione, with no adhesion
to it and before the schema di atto; not for art. 31 c. 3 (memorization) and
c. 4, nor art. 36 c. 9. -/
def letteraF (f : FattiRavvedimento) : Option Frazione :=
  if f.verbaleConstatazione && !f.adesioneAlVerbale && !f.schemaAttoComunicato &&
      !f.esclusaLetteraF
  then some (1, 5) else none

/-- @fonte tu_sanzioni 14 1 g
«a un quarto del minimo» after the schema di atto relating to the violation
in the verbale, with no application for adesione. -/
def letteraG (f : FattiRavvedimento) : Option Frazione :=
  if f.schemaAttoComunicato && f.verbaleConstatazione && f.schemaRelativoAlVerbale &&
      !f.istanzaAdesione
  then some (1, 4) else none

/-- @fonte tu_sanzioni 14 1 h
«a un decimo del minimo, di quella prevista per l'omissione della
presentazione della dichiarazione, se questa viene presentata con ritardo non
superiore a novanta giorni». Reduced sanction from the minimum for omitted
return. -/
def letteraH (minimoOmessaDichiarazione : Euro) (giorniRitardo : Nat) : Option Euro :=
  if entroGiorni giorniRitardo 90 then some (frazione minimoOmessaDichiarazione (1, 10)) else none

/-- @fonte tu_sanzioni 14 5
«Se la regolarizzazione avviene dopo il verificarsi degli eventi indicati al
comma 1, lettere e), f) e g), si applicano le percentuali di riduzione ivi
contemplate»; otherwise the time-based letters a)–d), the most favourable
applying. Returns the fraction of the minimum due. -/
def riduzioneRavvedimento (f : FattiRavvedimento) : Option Frazione :=
  if !ravvedimentoAmmesso f then none
  else if f.schemaAttoComunicato then
    if f.verbaleConstatazione then letteraG f else letteraE f
  else if f.verbaleConstatazione then letteraF f
  else (letteraA f).orElse fun _ => (letteraB f).orElse fun _ =>
        (letteraC f).orElse fun _ => letteraD f

/-- @fonte tu_sanzioni 14 5
«Se la sanzione e' calcolata ai sensi dell'articolo 13, la percentuale di
riduzione e' determinata in relazione alla prima violazione»: the facts of the
first violation decide the reduction applied to the single sanction. -/
def riduzioneSanzioneUnica (primaViolazione : FattiRavvedimento) (minimoUnico : Euro) : Option Euro :=
  (riduzioneRavvedimento primaViolazione).map (frazione minimoUnico)

/-- @fonte tu_sanzioni 14 3
Payment and regularization «non precludono l'inizio o la prosecuzione di
accessi, ispezioni, verifiche». Controls remain possible whatever happened. -/
def controlliPossibiliDopoRavvedimento (_ravveduto : Bool) : Bool := true

/-- Amount to pay at regularization (art. 14 c. 4). -/
structure VersamentoRavvedimento where
  tributo : Euro
  interessi : Euro
  sanzioneRidotta : Euro
  deriving Repr, DecidableEq

/-- @fonte tu_sanzioni 14 4
The reduced sanction is paid together with the tax or difference «nonche' al
pagamento degli interessi moratori calcolati al tasso legale con maturazione
giorno per giorno». -/
def versamentoRavvedimento (tributo minimo : Euro) (riduzione : Frazione)
    (tassoLegale : Frazione) (giorni : Nat) : VersamentoRavvedimento :=
  ⟨tributo, interessiGiornalieri tributo tassoLegale giorni, frazione minimo riduzione⟩

/-- @fonte tu_sanzioni 14 6
«La riduzione della sanzione e', in ogni caso, esclusa nel caso di
presentazione della dichiarazione con un ritardo superiore a novanta giorni.» -/
def riduzioneEsclusaRitardo (giorniRitardoDichiarazione : Nat) : Bool :=
  decide (giorniRitardoDichiarazione > 90)

/-- @fonte tu_sanzioni 14 7
When the office liquidates, the ravvedimento «si perfeziona con l'esecuzione
dei pagamenti nel termine di sessanta giorni dalla notificazione dell'avviso
di liquidazione». -/
def ravvedimentoPerfezionato (giorniDallaNotificaAvviso : Nat) : Bool :=
  entroGiorni giorniDallaNotificaAvviso 60

/-! ## Art. 14-bis -/

/-- @fonte tu_sanzioni 14-bis 1
Withholdings or substitute taxes on capital income and financial «redditi
diversi» not withheld or not paid: «si fa luogo in ogni caso esclusivamente
all'applicazione della sanzione nella misura ridotta» of art. 14 c. 1 a)
(one tenth of the minimum) if paid with legal interest before filing the
return showing them, the violation not yet ascertained or known accessi not
started, and the sanction paid together with the tax. -/
def sanzioneRidotta14bis (minimo : Euro) (versatoPrimaDichiarazione constatataOAccessi
    sanzioneContestuale : Bool) : Option Euro :=
  if versatoPrimaDichiarazione && !constatataOAccessi && sanzioneContestuale
  then some (frazione minimo (1, 10)) else none

/-! ## Art. 15 — Ravvedimento parziale -/

/-- A late instalment of a tax payment. -/
structure VersamentoTardivo where
  importo : Euro
  /-- days of delay of the tax payment -/
  giorniRitardo : Nat
  /-- sanction for the whole late payment of this instalment -/
  sanzionePiena : Euro
  /-- reduction (fraction of the sanction) available at the date of perfecting -/
  riduzioneAlPerfezionamento : Frazione

/-- @fonte tu_sanzioni 15 1
Fractioned payment is allowed «purche' nei tempi prescritti dalle lettere
a)–h)». For a tax paid late with sanction and interest paid later, the
sanction is that for the «integrale tardivo versamento», interest runs for
«l'intero periodo del ritardo», and the reduction is that at the date the
ravvedimento is perfected. Per-instalment amount of sanction. -/
def sanzioneRavvedimentoParziale (v : VersamentoTardivo) : Euro :=
  frazione v.sanzionePiena v.riduzioneAlPerfezionamento

/-- @fonte tu_sanzioni 15 1
Interest for the whole delay of an instalment. -/
def interessiRavvedimentoParziale (v : VersamentoTardivo) (tassoLegale : Frazione) : Euro :=
  interessiGiornalieri v.importo tassoLegale v.giorniRitardo

/-- @fonte tu_sanzioni 15 1
Late payment of a tax split over several due dates: the taxpayer may regularize
each instalment separately, or the overall payment with the reduction set by
the regularization date. Both totals; the taxpayer chooses. -/
def ravvedimentoFrazionato (rate : List VersamentoTardivo) (sanzioneComplessiva : Euro)
    (riduzioneAllaData : Frazione) : Euro × Euro :=
  (rate.foldl (fun s v => s + sanzioneRavvedimentoParziale v) 0,
   frazione sanzioneComplessiva riduzioneAllaData)

/-- @fonte tu_sanzioni 15 2
«Le disposizioni del presente articolo si applicano ai soli tributi
amministrati dall'Agenzia delle entrate.» -/
def ravvedimentoParzialeApplicabile (tributoEntrate : Bool) : Bool := tributoEntrate

/-! ## Art. 16 — Cessione di azienda -/

/-- Facts of a transfer of a business (art. 16). -/
structure FattiCessione where
  annoCessione : Nat
  valoreAzienda : Euro
  /-- debt resulting at the transfer date from the offices' records -/
  debitoDagliAtti : Euro
  /-- a certificate was requested -/
  certificatoRichiesto : Bool
  /-- the certificate was negative -/
  certificatoNegativo : Bool
  /-- days from request to release (none = not released) -/
  giorniRilascio : Option Nat
  /-- transfer carried out in fraud of tax credits (also by piecemeal sale) -/
  frodeAccertata : Bool
  /-- months from the ascertainment of a criminally relevant violation to the
  transfer -/
  mesiDaConstatazionePenale : Option Nat
  provaContrariaFrode : Bool
  /-- transfer within composizione negoziata or a crisis instrument (CCII) -/
  procedimentoCrisi : Bool
  /-- transfer by a controlled company (art. 2359 c.c.) of a group in crisis
  instrument, authorized or in an approved plan (a) and functional to the
  rescue or to creditors (b) -/
  controllataAutorizzata : Bool
  controllataFunzionale : Bool
  controllataDaImpresaInCrisi : Bool

/-- @fonte tu_sanzioni 16 1
Years whose violations engage the transferee: «nell'anno in cui e' avvenuta la
cessione e nei due precedenti» (plus sanctions imposed or contested in that
period for earlier violations). -/
def annoCoperto (f : FattiCessione) (annoViolazione : Nat) (irrogataNelPeriodo : Bool) : Bool :=
  (decide (annoViolazione + 2 ≥ f.annoCessione) && decide (annoViolazione ≤ f.annoCessione)) ||
    irrogataNelPeriodo

/-- @fonte tu_sanzioni 16 5
«La frode si presume, salvo prova contraria, quando il trasferimento sia
effettuato entro sei mesi dalla constatazione di una violazione penalmente
rilevante.» -/
def frode (f : FattiCessione) : Bool :=
  f.frodeAccertata ||
    presunzione (match f.mesiDaConstatazionePenale with | some m => decide (m ≤ 6) | none => false)
      f.provaContrariaFrode

/-- @fonte tu_sanzioni 16 3
Offices must issue on request a certificate of pending and unsatisfied
contestations; a negative certificate, or no certificate «entro quaranta
giorni dalla richiesta», fully frees the transferee. -/
def cessionarioLiberato (f : FattiCessione) : Bool :=
  f.certificatoRichiesto &&
    (f.certificatoNegativo ||
      match f.giorniRilascio with
      | some g => decide (g > 40)
      | none => true)

/-- @fonte tu_sanzioni 16 6
The transferee's liability does not apply to transfers within negotiated
crisis composition or crisis and insolvency instruments, nor (a)–(b) to
transfers to third parties by a controlled company of the group, unless c. 4
(fraud). -/
def esclusoCrisi (f : FattiCessione) : Bool :=
  !frode f && (f.procedimentoCrisi ||
    (f.controllataDaImpresaInCrisi && f.controllataAutorizzata && f.controllataFunzionale))

/-- @fonte tu_sanzioni 16 6 a
«la cessione sia autorizzata dall'autorita' giudiziaria ovvero sia prevista in
un piano omologato». -/
def condizioneCrisiA (autorizzata pianoOmologato : Bool) : Bool := autorizzata || pianoOmologato

/-- @fonte tu_sanzioni 16 6 b
«sia funzionale al risanamento dell'impresa o del soggetto controllante … o al
soddisfacimento dei creditori». -/
def condizioneCrisiB (risanamento soddisfacimentoCreditori : Bool) : Bool :=
  risanamento || soddisfacimentoCreditori

/-- @fonte tu_sanzioni 16 2
«L'obbligazione del cessionario e' limitata al debito risultante, alla data
del trasferimento, dagli atti degli uffici». -/
def limiteDaAtti (f : FattiCessione) : Euro := f.debitoDagliAtti

/-- @fonte tu_sanzioni 16 1
Joint liability of the transferee, with benefit of prior enforcement against
the transferor, «entro i limiti del valore dell'azienda»; with the c. 2 limit,
the c. 3 release, and the c. 4 lifting of limits on fraud.
`debitoAnniCoperti` = tax and sanctions of the years covered by c. 1 (see
`annoCoperto`); `debitoComplessivo` = all the transferor's tax and sanction
debt, which is owed in full in case of fraud, since c. 4 lifts «le
limitazioni previste nel presente articolo», the three-year window included. -/
def responsabilitaCessionario (f : FattiCessione) (debitoAnniCoperti debitoComplessivo : Euro) : Euro :=
  if esclusoCrisi f then 0
  else if frode f then debitoComplessivo
  else if cessionarioLiberato f then 0
  else min debitoAnniCoperti (min f.valoreAzienda (limiteDaAtti f))

/-- @fonte tu_sanzioni 16 4
In case of fraud the limits of this article (value of the business, records,
certificate, years covered) do not apply «ancorche' essa sia avvenuta con
trasferimento frazionato di singoli beni». -/
theorem frode_senza_limiti (f : FattiCessione) (d dTot : Euro) (h1 : esclusoCrisi f = false)
    (h2 : frode f = true) : responsabilitaCessionario f d dTot = dTot := by
  simp [responsabilitaCessionario, h1, h2]

/-- Kinds of transfer of a business. -/
inductive TipoTrasferimento
  | cessione | conferimento | altro
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 16 7
The article applies «in quanto compatibili, a tutte le ipotesi di
trasferimento di azienda, ivi compreso il conferimento». -/
def art16Applicabile (_t : TipoTrasferimento) : Bool := true

/-! ## Art. 17 — Trasformazione, fusione e scissione -/

/-- @fonte tu_sanzioni 17 1
The company resulting from transformation or merger «subentra negli obblighi
… relativi al pagamento delle sanzioni» (art. 2499 c.c. applies). The
successor's debt is the sum of the sanctions of the merged companies. -/
def debitoSuccessore (sanzioniDelleFuse : List Euro) : Euro := sanzioniDelleFuse.foldl (· + ·) 0

/-- @fonte tu_sanzioni 17 2
On demerger (also partial or by scorporo) each company «e' obbligato in solido»
for violations committed before the demerger takes effect. -/
def obbligatoSolidaleScissione (giornoViolazione giornoEfficacia : Giorno) : Bool :=
  decide (giornoViolazione < giornoEfficacia)

/-! ## Art. 18 — Procedimento di irrogazione delle sanzioni -/

/-- @fonte tu_sanzioni 18 1
Sanctions are imposed «dall'ufficio o dall'ente competenti all'accertamento
del tributo cui le violazioni si riferiscono». Identifies the competent body
by the tax (body ids are inputs). -/
def enteCompetente (enteAccertamentoTributo : Nat) : Nat := enteAccertamentoTributo

/-- Content of an atto di contestazione (art. 18 cc. 2 and 6). -/
structure AttoContestazione where
  fatti : Bool
  elementiProbatori : Bool
  normeApplicate : Bool
  criteriDeterminazione : Bool
  entita : Bool
  misureEdittali : Bool
  /-- motivation refers to another act unknown to the offender -/
  rinvioAdAttoNonConosciuto : Bool
  attoRichiamatoAllegato : Bool
  contenutoEssenzialeRiprodotto : Bool
  invitoAlPagamento : Bool
  indicazioneBeneficiC3 : Bool
  invitoDeduzioni : Bool
  organoImpugnazione : Bool

/-- @fonte tu_sanzioni 18 2
The contestation must state, «a pena di nullita'», the facts, evidence, rules
applied, criteria and amount of the sanctions and the statutory ranges; a
referenced act not known to the offender must be attached unless its
essential content is reproduced. -/
def attoContestazioneValido (a : AttoContestazione) : Bool :=
  a.fatti && a.elementiProbatori && a.normeApplicate && a.criteriDeterminazione &&
    a.entita && a.misureEdittali &&
    (!a.rinvioAdAttoNonConosciuto || a.attoRichiamatoAllegato || a.contenutoEssenzialeRiprodotto)

/-- @fonte tu_sanzioni 18 6
The act «deve contenere l'invito al pagamento … con l'indicazione dei benefici
di cui al comma 3 … l'invito a produrre … le deduzioni difensive e …
l'indicazione dell'organo al quale proporre l'impugnazione immediata». -/
def attoContestazioneCompleto (a : AttoContestazione) : Bool :=
  a.invitoAlPagamento && a.indicazioneBeneficiC3 && a.invitoDeduzioni && a.organoImpugnazione

/-- @fonte tu_sanzioni 18 3
Settlement within the appeal deadline: one third of the sanction indicated,
«comunque non inferiore a un terzo dei minimi edittali» for the most serious
violations of each tax. -/
def definizioneAgevolata (sanzioneIndicata sommaMinimiPiuGravi : Euro) : Euro :=
  max (frazione sanzioneIndicata (1, 3)) (frazione sommaMinimiPiuGravi (1, 3))

theorem definizione_un_terzo : definizioneAgevolata (euro 900) (euro 300) = euro 300 := by decide

/-- @fonte tu_sanzioni 18 3
Instalments: up to eight equal quarterly instalments, or up to sixteen
«se le somme dovute superano i 50.000 euro». -/
def rateMassimeDefinizione (dovuto : Euro) : Nat :=
  if dovuto > euro 50000 then 16 else 8

/-- @fonte tu_sanzioni 18 3
Interest is due on instalments after the first, from the day after the first
instalment's deadline (rate taken as input); the first instalment is due
within the appeal deadline, the others by the last day of each quarter. -/
def interessiRata (rata : Euro) (tasso : Frazione) (giorniDallaPrimaScadenza : Nat) : Euro :=
  interessiGiornalieri rata tasso giorniDallaPrimaScadenza

/-- @fonte tu_sanzioni 18 3
«La definizione agevolata impedisce l'irrogazione delle sanzioni accessorie.»
On default in instalments art. 96 TU versamenti applies (outside this act). -/
def accessorieIrrogabili (definizioneAgevolataPerfezionata : Bool) : Bool :=
  !definizioneAgevolataPerfezionata

/-- Status of the contestation after the appeal deadline. -/
inductive EsitoContestazione
  | definita
  | deduzioniPresentate
  /-- the act is deemed an imposing measure, appealable under art. 21 -/
  | provvedimentoIrrogazione
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 18 4
Without settlement the parties may file defensive deductions within the same
deadline; «In mancanza, l'atto di contestazione si considera provvedimento di
irrogazione». -/
def esitoContestazione (definita deduzioni : Bool) : EsitoContestazione :=
  if definita then .definita else if deduzioni then .deduzioniPresentate
  else .provvedimentoIrrogazione

/-- @fonte tu_sanzioni 18 5
«L'impugnazione immediata non e' ammessa e, se proposta, diviene
improcedibile qualora vengano presentate deduzioni difensive». Whether an
immediate appeal can proceed. -/
def impugnazioneImmediataProcedibile (deduzioniPresentate : Bool) : Bool := !deduzioniPresentate

/-- @fonte tu_sanzioni 18 7
After deductions, the office imposes sanctions by reasoned act «nel termine di
decadenza di un anno dalla loro presentazione» (365 days); if not notified
«entro centoventi giorni», precautionary measures (art. 74 TU giustizia
tributaria) lapse. Returns (imposition still timely, measures still
effective). -/
def irrogazioneDopoDeduzioni (giorniDalleDeduzioni : Nat) (termineGiorni : Nat := 365) : Bool × Bool :=
  (entroGiorni giorniDalleDeduzioni termineGiorni, entroGiorni giorniDalleDeduzioni 120)

/-- @fonte tu_sanzioni 18 8
Sanctions re-determined after accepted deductions «sono definibili entro il
termine previsto per la proposizione del ricorso» paying the c. 3 amount. -/
def definizioneDopoRideterminazione (sanzioneRideterminata sommaMinimiPiuGravi : Euro)
    (entroTermineRicorso : Bool) : Option Euro :=
  if entroTermineRicorso then some (definizioneAgevolata sanzioneRideterminata sommaMinimiPiuGravi)
  else none

/-! ## Art. 19 — Accelerazione dell'irrogazione -/

/-- Violations subject to accelerated imposition. -/
inductive ViolazioneAccelerata
  | art31c3 | art31c4 | art36c6 | art36c9 | art36c10
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 19 1
For violations of art. 31 cc. 3–4 and art. 36 cc. 6, 9, 10 the contestation
is notified «entro novanta giorni dalla contestazione della violazione, ovvero
entro centottanta giorni» for non-residents. -/
def termineNotificaAccelerata (_v : ViolazioneAccelerata) (nonResidente : Bool) : Nat :=
  if nonResidente then 180 else 90

/-- @fonte tu_sanzioni 19 2
For those violations the one-year limit of art. 18 c. 7 «e' ridotto alla
meta'». -/
def termineDecadenzaAccelerato : Nat := 365 / 2

/-! ## Art. 20 — Irrogazione immediata -/

/-- How a sanction is imposed. -/
inductive Procedura
  /-- art. 18: contestation then imposition -/
  | contestazione
  /-- art. 20 c. 1: together with the assessment notice -/
  | contestualeAccertamento
  /-- art. 20 c. 4: enrolment without contestation -/
  | iscrizioneARuolo
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 20 1
Sanctions linked to the tax are imposed «senza previa contestazione …
con atto contestuale all'avviso di accertamento o di rettifica, motivato a
pena di nullita'» (by derogation from art. 18). -/
def proceduraSanzione (collegataAlTributo omessoORitardatoPagamento : Bool)
    (accertamentoDoganaleSelettivoPreSvincolo : Bool) : Procedura :=
  if omessoORitardatoPagamento then .iscrizioneARuolo
  else if collegataAlTributo && !accertamentoDoganaleSelettivoPreSvincolo then .contestualeAccertamento
  else .contestazione

/-- @fonte tu_sanzioni 20 2
Customs assessment (art. 243 Reg. UE 2015/2447, art. 188 Reg. UE 952/2013)
by selectivity criteria before release: art. 18 still applies. -/
theorem doganale_art18 (c o : Bool) (h : o = false) :
    proceduraSanzione c o true = .contestazione := by
  subst h; cases c <;> rfl

/-- @fonte tu_sanzioni 20 3
Settlement «con il pagamento di un importo pari a un terzo della sanzione
irrogata e comunque non inferiore a un terzo dei minimi edittali» within the
appeal deadline. -/
def definizioneAgevolataArt20 (sanzioneIrrogata sommaMinimiPiuGravi : Euro) : Euro :=
  definizioneAgevolata sanzioneIrrogata sommaMinimiPiuGravi

/-- @fonte tu_sanzioni 20 4
Sanctions for omitted or late payment (also from liquidations under artt.
243, 245, 276 and 266 c. 6 TU adempimenti) may be imposed by enrolment
without contestation, and «in nessun caso si applica la definizione
agevolata» of c. 3 and art. 18 c. 3. -/
def definizioneAgevolataAmmessa (p : Procedura) : Bool := p != .iscrizioneARuolo

/-- @fonte tu_sanzioni 20 5
On partial annulment the taxpayer may use the settlements of art. 18 and of
art. 360 TU adempimenti «alle medesime condizioni esistenti alla data di
notifica dell'atto, purche' rinunci al ricorso e l'atto non risulti
definitivo»; costs stay with each party. -/
def definizioneDopoAnnullamentoParziale (rinunciaRicorso attoDefinitivo : Bool) : Bool :=
  rinunciaRicorso && !attoDefinitivo

/-- @fonte tu_sanzioni 20 5-bis
If the act became final for lack of appeal, the settlements are available
«solo quando l'istanza di autotutela e' presentata nei termini per proporre
ricorso». -/
def definizioneAttoDefinitivo (istanzaNeiTerminiRicorso : Bool) : Bool := istanzaNeiTerminiRicorso

/-- Combined test of cc. 5 and 5-bis. -/
def definizioneAutotutelaParziale (rinunciaRicorso attoDefinitivo istanzaNeiTermini : Bool) : Bool :=
  if attoDefinitivo then definizioneAttoDefinitivo istanzaNeiTermini
  else definizioneDopoAnnullamentoParziale rinunciaRicorso false

/-! ## Art. 21 — Tutela giurisdizionale -/

/-- @fonte tu_sanzioni 21 1
«Contro il provvedimento di irrogazione e' ammesso ricorso alle corti di
giustizia tributaria.» -/
def ricorribile (provvedimentoIrrogazione : Bool) : Bool := provvedimentoIrrogazione

/-- @fonte tu_sanzioni 21 2
Decisions of the tax courts «sono immediatamente esecutive nei limiti» of the
TU giustizia tributaria (capo IV titolo II parte II): the enforceable share is
an input from that act. -/
def esecutivaSentenza (importoDeciso quotaEseguibileTUGiustizia : Euro) : Euro :=
  min importoDeciso quotaEseguibileTUGiustizia

/-! ## Art. 22 — Decadenza e prescrizione -/

/-- @fonte tu_sanzioni 22 1
The contestation or imposition act is notified «entro il 31 dicembre del
quinto anno successivo a quello in cui e' avvenuta la violazione o nel diverso
termine previsto per l'accertamento dei singoli tributi»; the same for rolls
of art. 20 c. 4. -/
def termineDecadenza (annoViolazione : Nat) (termineSpeciale : Option Data) : Data :=
  termineSpeciale.getD (Data.fineAnno (annoViolazione + 5))

/-- @fonte tu_sanzioni 22 2
Notification in time to at least one author or joint obligor extends the
term «di un anno» for the others. -/
def termineProrogato (termine : Data) (notificatoAdAlmenoUno : Bool) : Data :=
  if notificatoAdAlmenoUno then { termine with anno := termine.anno + 1 } else termine

/-- @fonte tu_sanzioni 22 3
The right to collect the sanction «si prescrive nel termine di cinque anni»;
appeal interrupts it and it does not run until the proceeding ends.
`anniDecorsi` = years run outside any pending appeal. -/
def riscossionePrescritta (anniDecorsi : Nat) : Bool := decide (anniDecorsi ≥ 5)

/-! ## Art. 23 — Sanzioni accessorie -/

/-- @fonte tu_sanzioni 23 1
The accessory sanctions. -/
inductive SanzioneAccessoria
  /-- a) disqualification from director, auditor offices of companies and
  legal persons -/
  | interdizioneCariche
  /-- b) disqualification from public tenders -/
  | interdizioneGare
  /-- c) disqualification from licences, concessions, authorizations and
  their suspension -/
  | interdizioneLicenze
  /-- d) suspension of other self-employed or business activity -/
  | sospensioneAttivita
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 23 1 a
«l'interdizione dalle cariche di amministratore, sindaco o revisore di
societa' di capitali e di enti con personalita' giuridica». -/
def letteraA23 : SanzioneAccessoria := .interdizioneCariche
/-- @fonte tu_sanzioni 23 1 b
«l'interdizione dalla partecipazione a gare per l'affidamento di pubblici
appalti e forniture». -/
def letteraB23 : SanzioneAccessoria := .interdizioneGare
/-- @fonte tu_sanzioni 23 1 c
«l'interdizione dal conseguimento di licenze, concessioni o autorizzazioni
amministrative … e la loro sospensione». -/
def letteraC23 : SanzioneAccessoria := .interdizioneLicenze
/-- @fonte tu_sanzioni 23 1 d
«la sospensione dall'esercizio di attivita' di lavoro autonomo o di impresa
diverse da quelle indicate nella lettera c)». -/
def letteraD23 : SanzioneAccessoria := .sospensioneAttivita

/-- @fonte tu_sanzioni 23 2
Each tax law sets the duration limits of accessory sanctions «in relazione
alla gravita' dell'infrazione e alla misura della sanzione principale». A
duration is lawful if within the limits set by that law (input, in months). -/
def durataAccessoriaLegittima (durataMesi minMesi maxMesi : Nat) : Bool :=
  decide (minMesi ≤ durataMesi) && decide (durataMesi ≤ maxMesi)

/-! ## Art. 24 — Sospensione dei rimborsi e compensazione -/

/-- @fonte tu_sanzioni 24 1
If the author or joint obligors are owed a credit, payment «puo' essere
sospeso» once a contestation, imposition or assessment act is notified (even
non-final), within the limit of all sums due under the act or decision.
Returns the amount that may be withheld. -/
def rimborsoSospendibile (credito dovutoInBaseAllAtto : Euro) (attoNotificato : Bool) : Euro :=
  if attoNotificato then min credito dovutoInBaseAllAtto else 0

/-- @fonte tu_sanzioni 24 2
With a final measure the refunding office «pronuncia la compensazione del
debito». Returns (credit still to refund, debt still owed). -/
def compensazione (credito debito : Euro) (definitivo : Bool) : Euro × Euro :=
  if definitivo then (max 0 (credito - debito), max 0 (debito - credito)) else (credito, debito)

/-- @fonte tu_sanzioni 24 3
The measures must be notified to author and joint obligors and are
appealable to the tax court, which may suspend them (art. 96 TU giustizia
tributaria). Whether the measure has effect. -/
def provvedimentoEfficace (notificato sospesoDalGiudice : Bool) : Bool :=
  notificato && !sospesoDalGiudice

/-! ## Art. 25 — Riscossione della sanzione -/

/-- @fonte tu_sanzioni 25 1
Collection follows «le disposizioni sulla riscossione dei tributi cui la
violazione si riferisce»: the collection regime is that of the tax (an id). -/
def regimeRiscossione (regimeDelTributo : Nat) : Nat := regimeDelTributo

/-- @fonte tu_sanzioni 25 2
In economic hardship the office may exceptionally allow «rate mensili fino ad
un massimo di trenta»; the debt can be paid off at any time. -/
def rateammissibili (condizioniDisagiate : Bool) (rateRichieste : Nat) : Bool :=
  condizioniDisagiate && decide (1 ≤ rateRichieste) && decide (rateRichieste ≤ 30)

/-- @fonte tu_sanzioni 25 3
Missing even one instalment: the debtor «decade dal beneficio» and pays the
residue «entro trenta giorni dalla scadenza della rata non adempiuta».
Returns the days-from-due-date deadline when lapsed. -/
def decadenzaRateazione (rateNonPagate : Nat) : Option Nat :=
  if rateNonPagate ≥ 1 then some 30 else none

/-! ## Art. 26 — Abolizione della soprattassa e della pena pecuniaria -/

/-- Names of administrative sanctions in older laws. -/
inductive DenominazioneSanzione
  | soprattassa | penaPecuniaria | altra | sanzionePecuniaria
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 26 1
References to soprattassa, pena pecuniaria or any other administrative
sanction are replaced «con il riferimento alla sanzione pecuniaria, di uguale
importo». -/
def conversione (_d : DenominazioneSanzione) (importo : Euro) : DenominazioneSanzione × Euro :=
  (.sanzionePecuniaria, importo)

/-- @fonte tu_sanzioni 26 2
References to repealed provisions «si intendono effettuati agli istituti e
alle previsioni corrispondenti risultanti dal presente titolo»: the mapping
is an input table. -/
def rinvioMobile (corrispondenza : Nat → Option Nat) (disposizioneAbrogata : Nat) : Option Nat :=
  corrispondenza disposizioneAbrogata

/-- @fonte tu_sanzioni 26 3
«Salvo diversa espressa previsione», these procedures apply to all non-penal
tax sanctions. -/
def proceduraTitoloIApplicabile (sanzioneNonPenale diversaPrevisione : Bool) : Bool :=
  sanzioneNonPenale && !diversaPrevisione

end LeanLeggi.Codice.Sanzioni

/-!
Commi with no rule content of their own:

@nonnormativo tu_sanzioni 14 8 authorizes future laws to add further mitigating circumstances; no rule to encode
-/
