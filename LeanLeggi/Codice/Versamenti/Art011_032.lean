import LeanLeggi.Codice.Versamenti.Art001_010
/-!
# TU versamenti e riscossione (D.Lgs. 33/2025), artt. 11–32
Differimento agostano, intermediari, struttura di gestione, compensazioni
speciali, riscossione delle entrate indirette (Capo artt. 20–27), interessi
moratori sulle imposte indirette, termini dei versamenti diretti.

Non-normative commi in this file:

@nonnormativo tu_versamenti 12 4 pure delegation to a DM on implementing rules and checks on intermediaries
@nonnormativo tu_versamenti 13 3 the struttura di gestione and allocation rules are set by DM
@nonnormativo tu_versamenti 14 2 implementing rules by convention approved by DM
@nonnormativo tu_versamenti 15 2 spending authorization (10 million euro a year from 2016)
@nonnormativo tu_versamenti 15 3 pure delegation to a DM on criteria, priorities, spending cap
@nonnormativo tu_versamenti 16 2 pure delegation to a DM on terms and implementing rules
@nonnormativo tu_versamenti 22 4 pure renvoi to art. 13 of DM 567/1993 on transmission of data
@nonnormativo tu_versamenti 22 6 pure delegation to a provvedimento on transmission formats
-/
namespace LeanLeggi.Codice.Versamenti
open LeanLeggi.Codice

/-! ## Art. 11 — Differimento agostano -/

/-- @fonte tu_versamenti 11 1
Fulfilments and payments under artt. 3 and 10 c. 4 «che hanno scadenza dal 1°
al 20 agosto di ogni anno, possono essere effettuati entro il giorno 20 dello
stesso mese, senza alcuna maggiorazione». Returns the effective deadline. -/
def scadenzaDifferitaAgosto (d : Data) : Data :=
  if d.mese == 8 && 1 ≤ d.giorno && d.giorno ≤ 20 then { d with giorno := 20 } else d

theorem art11_16agosto : scadenzaDifferitaAgosto ⟨2027, 8, 16⟩ = ⟨2027, 8, 20⟩ := by decide

/-! ## Art. 12 — Intermediari della riscossione -/

/-- Working days: «Si considerano non lavorativi i giorni di sabato e quelli
festivi.» `lavorativo` is the calendar input. Returns the day that is the
`n`-th working day after `d` (bounded search). -/
def nEsimoLavorativoDopo (lavorativo : Giorno → Bool) (d : Giorno) (n : Nat) : Giorno :=
  let rec go : Nat → Nat → Giorno → Giorno
    | 0, _, g => g
    | fuel + 1, k, g =>
      let g' := g + 1
      if lavorativo g' then (if k + 1 == n then g' else go fuel (k + 1) g') else go fuel k g'
  if n == 0 then d else go (10 * n + 10) 0 d

/-- @fonte tu_versamenti 12 1
«Entro il quinto giorno lavorativo successivo a quello di ricevimento della
delega» intermediaries pay to the Treasury the sums collected «al netto del
compenso a essi spettante». Returns (deadline, amount). -/
def riversamentoIntermediario (lavorativo : Giorno → Bool) (ricevimento : Giorno) (riscosso compenso : Euro) :
    Giorno × Euro :=
  (nEsimoLavorativoDopo lavorativo ricevimento 5, riscosso - compenso)

/-- @fonte tu_versamenti 12 2
By the same term they send the struttura di gestione the summary data of
debits and credits, «distinte per ciascun ente destinatario». -/
def scadenzaDatiRiepilogativi (lavorativo : Giorno → Bool) (ricevimento : Giorno) : Giorno :=
  nEsimoLavorativoDopo lavorativo ricevimento 5

/-- @fonte tu_versamenti 12 3
The convention may require a) the presumed amount to be communicated by the
2nd working day and b) at least 80% paid by the 3rd working day. Returns
the minimum paid by the 3rd working day when the convention so provides. -/
def anticipoMinimoConvenzione (previstoDaConvenzione : Bool) (somme : Euro) : Euro :=
  if previstoDaConvenzione then (somme * 80 + 99) / 100 else 0

def scadenzeConvenzione (lavorativo : Giorno → Bool) (ricevimento : Giorno) : Giorno × Giorno :=
  (nEsimoLavorativoDopo lavorativo ricevimento 2, nEsimoLavorativoDopo lavorativo ricevimento 3)

/-! ## Art. 13 — Suddivisione tra gli enti -/

/-- @fonte tu_versamenti 13 1
By the first working day after receiving the money and the data, the
struttura di gestione allocates to each body its sums «tenendo conto
dell'eventuale compensazione». Net amount for one body. -/
def attribuzioneEnte (versatoPerEnte compensatoPerEnte : Euro) : Euro :=
  versatoPerEnte - compensatoPerEnte

def scadenzaAttribuzione (lavorativo : Giorno → Bool) (versamentoERicevimentoDati : Giorno) : Giorno :=
  nEsimoLavorativoDopo lavorativo versamentoERicevimentoDati 1

/-- @fonte tu_versamenti 13 2
The recipient bodies settle the accounts covering offset sums «con cadenza
trimestrale». Months between two settlements. -/
def cadenzaRegolazioniMesi : Nat := 3

/-! ## Art. 14 — Mezzi diversi dal contante -/

inductive MezzoPagamento
  | contante | cartaDebito | cartaCredito | prepagata | assegnoBancario | assegnoCircolare | altroSistema
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 14 1
Cards, cheques or other systems are admitted; «Se gli assegni risultano
scoperti o comunque non pagabili, il conferimento della delega si considera
non effettuato e il versamento omesso.» Returns whether the payment counts. -/
def versamentoEffettuato (m : MezzoPagamento) (assegnoPagabile : Bool) : Bool :=
  match m with
  | .assegnoBancario | .assegnoCircolare => assegnoPagabile
  | _ => true

/-! ## Art. 15 — Crediti per onorari di avvocato -/

/-- @fonte tu_versamenti 15 1
Lawyers' credits under DPR 115/2002 art. 82 ff., unpaid and not opposed
(art. 170), may be offset against any tax including IVA, or assigned to pay
contributions, up to the credit plus IVA and CPA; annual spending caps: 10
million euro for 2016–2022, 40 million from 2023. Assignments are exempt from
stamp and registration duty. Returns the maximum usable. -/
def limiteSpesaAvvocati (anno : Nat) : Euro :=
  if anno < 2016 then 0 else if anno ≤ 2022 then euro 10000000 else euro 40000000

def compensabileAvvocato (credito iva cpa : Euro) (opposizioneProposta saldato : Bool) : Euro :=
  if opposizioneProposta || saldato then 0 else credito + iva + cpa

/-! ## Art. 16 — Crediti verso la PA e istituti definitori -/

/-- Facts on a commercial credit against a public administration. -/
structure CreditoPA where
  importo : Euro
  nonPrescrittoCertoLiquidoEsigibile : Bool
  /-- supply, provision or works contract -/
  daSomministrazioniFornitureAppalti : Bool
  /-- certified under DL 185/2008 art. 9 c. 3-bis (or 3-ter b) for art. 16)
  with the expected payment date -/
  certificatoConData : Bool
  richiestaCreditore : Bool
  viaServiziTelematici : Bool

/-- Settlement procedures whose sums may be offset under art. 16. -/
inductive IstitutoDefinitorio
  | adesione353 | definizione350 | acquiescenza360 | definizioneSanzioni18_20 | conciliazione99_101
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 16 1
Certified commercial credits against PAs may be offset, «solo su specifica
richiesta del creditore» and only via the Agenzia's services, against sums due
from adesione, definizione, acquiescenza, sanctions settlement, conciliazione.
If the debtor body does not pay into account 1778 within 60 days of the date
in the certificate, the struttura di gestione withholds the amount from
sums due to the body; failing that, the State reduces transfers; any rest is
put on the roll.
Returns (amount offset, whether the withholding from the body is triggered
on day `oggi`). -/
def compensazioneCreditoPA (c : CreditoPA) (dovuto : Euro) (_ : IstitutoDefinitorio)
    (dataPagamentoCertificata oggi : Giorno) (enteHaVersato : Bool) : Euro × Bool :=
  if c.nonPrescrittoCertoLiquidoEsigibile && c.daSomministrazioniFornitureAppalti &&
      c.certificatoConData && c.richiestaCreditore && c.viaServiziTelematici then
    let comp := min c.importo dovuto
    (comp, comp > 0 && !enteHaVersato && oggi > dataPagamentoCertificata + 60)
  else (0, false)

/-- Order of recovery against a defaulting body (art. 16 c. 1, last periods). -/
inductive RecuperoEnte | trattenutaRipartizione | riduzioneTrasferimentiStato | ruolo
  deriving DecidableEq, Repr

def passoRecupero (trattenutaPossibile riduzionePossibileIntegralmente : Bool) : RecuperoEnte :=
  if trattenutaPossibile then .trattenutaRipartizione
  else if riduzionePossibileIntegralmente then .riduzioneTrasferimentiStato else .ruolo

/-! ## Art. 17 — Crediti verso lo Stato e sanzioni per omessi versamenti -/

/-- @fonte tu_versamenti 17 1
Certified credits against State administrations may be offset, on the
creditor's request and via the Agenzia, against penalties and interest for
unpaid income taxes regularly declared, following a notice of irregularity
(TU adempimenti art. 243), within the terms of art. 292 c. 2. -/
def compensazioneSanzioniAmmessa (c : CreditoPA) (daComunicazioneIrregolarita entroTerminiArt292 : Bool) : Bool :=
  c.nonPrescrittoCertoLiquidoEsigibile && c.daSomministrazioniFornitureAppalti && c.certificatoConData &&
    c.richiestaCreditore && c.viaServiziTelematici && daComunicazioneIrregolarita && entroTerminiArt292

/-- @fonte tu_versamenti 17 2
Offset allowed «sino a concorrenza dell'imposta a debito che risulta dalla
dichiarazione» to which the penalties and interest relate. -/
def compensabileArt17 (credito sanzioniEInteressi impostaDichiarata : Euro) : Euro :=
  min credito (min sanzioniEInteressi impostaDichiarata)

/-- @fonte tu_versamenti 17 3
cc. 1–2 apply to income-tax returns for periods after the one in progress
at 31 December 2022. `annoPeriodo` = calendar year of the period end.
@parziale the DM terms (within 180 days of 29 June 2024) are not encoded -/
def art17Applicabile (annoPeriodo : Nat) : Bool := annoPeriodo > 2022

/-! ## Art. 18 — Enti previdenziali -/

/-- @fonte tu_versamenti 18 1
Unified payment and offset apply also to INAIL and to the pension bodies
«individuati con decreto» (input). -/
def entePrevidenzialeAmmesso (inail individuatoConDM : Bool) : Bool := inail || individuatoConDM

/-! ## Art. 19 — Soppressione dei servizi autonomi di cassa -/

/-- @fonte tu_versamenti 19 1
The autonomous cash services of the Dipartimento delle entrate are
abolished «con effetto dal 1° gennaio 1998». -/
def servizioAutonomoCassaAttivo (d : Data) : Bool := !(Data.leq ⟨1998, 1, 1⟩ d)

/-- @fonte tu_versamenti 19 2
From that date, collection, accounting and payment formerly done by the
offices of the Dipartimenti delle entrate and del territorio are governed by
artt. 20–27. -/
def articoliDisciplina : List Nat := [20, 21, 22, 23, 24, 25, 26, 27]

/-! ## Art. 20 — Entrate (ambito del capo) -/

/-- @fonte tu_versamenti 20 1
Revenues of the chapter: a) indirect taxes, accessories and penalties;
b) fees from public domain and unavailable State property; c) sums for use
of State property, even without title; d) patrimonial revenues; e) revenues
of MEF and other administrations payable to a financial office; f) casual
domain revenues; g) penalties by judicial and administrative authorities;
h) mortgage and cadastral fees (TU registro, allegato 2); i) special taxes
(TU tributi minori, tab. A all. 5); l) any other sum collected by Agenzia
offices. -/
inductive Entrata
  | a_impostaIndiretta | b_canoneDemanio | c_utilizzazioneBeniStato | d_patrimoniale
  | e_entrataAmministrazioni | f_demanialeEventuale | g_sanzioneAutorita
  | h_tassaIpotecariaCatastale | i_tributoSpeciale | l_altraSommaAgenzia
  deriving DecidableEq, Repr

/-! ## Art. 21 — Determinazione delle entrate -/

/-- @fonte tu_versamenti 21 1
The revenue is determined «dall'ufficio dell'ente creditore ovvero,
limitatamente ai casi in cui disposizioni di legge prevedono
l'autoliquidazione, dal soggetto interessato». -/
inductive Determinante | ufficioEnteCreditore | soggettoInteressato
  deriving DecidableEq, Repr

def chiDetermina (autoliquidazionePrevista : Bool) : Determinante :=
  if autoliquidazionePrevista then .soggettoInteressato else .ufficioEnteCreditore

/-- @fonte tu_versamenti 21 2
When the law allows settling violations «in via breve», the processo verbale
«contiene il modello da utilizzare per la riscossione». -/
def verbaleContieneModello (definizioneBrevePrevista : Bool) : Bool := definizioneBrevePrevista

/-! ## Art. 22 — Soggetti incaricati -/

inductive Riscuotitore | agenteRiscossione | istitutoCredito | posteItaliane
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 22 1
Revenues are collected by the agente della riscossione and credit
institutions (DM 567/1993 artt. 6–8). -/
def riscuotitoreAmmesso (r : Riscuotitore) (posteAbilitataDM : Bool) : Bool :=
  match r with
  | .agenteRiscossione | .istitutoCredito => true
  | .posteItaliane => posteAbilitataDM

/-- @fonte tu_versamenti 22 2
Poste italiane may be entrusted by DM once automated counters with real-time
data are in operation. -/
def posteAbilitabile (sportelliAutomatizzati decretoMinisteriale : Bool) : Bool :=
  sportelliAutomatizzati && decretoMinisteriale

/-- @fonte tu_versamenti 22 3
From 1 January 2004 the collectors' fee is set by convention with the
Agenzia, «tenuto conto dei costi diretti e indiretti del servizio».
@parziale the amount is set by the convention -/
def compensoRiscuotitore (compensoConvenzione : Euro) : Euro := compensoConvenzione

/-- @fonte tu_versamenti 22 5
The agente sends the operation data «mensilmente, entro il giorno 20 del mese
successivo». -/
def scadenzaDatiAgente (anno mese : Nat) : Data :=
  if mese == 12 then ⟨anno + 1, 1, 20⟩ else ⟨anno, mese + 1, 20⟩

/-! ## Art. 23 — Particolari tipologie di entrate -/

/-- @fonte tu_versamenti 23 1
Ordinary concession taxes are paid on the Agenzia's postal account or with
the approved payment form. -/
inductive CanaleConcessioni | contoCorrentePostaleAgenzia | modelloApprovato | altro
  deriving DecidableEq, Repr

def canaleConcessioniAmmesso (c : CanaleConcessioni) : Bool := c != .altro

/-- @fonte tu_versamenti 23 2
RAI licence fees and their concession taxes, penalties, interest are
collected under titles VI and VIII of TU tributi erariali minori. Pure
renvoi: returns the governing titles. -/
def titoliCanoneRai : List Nat := [6, 8]

/-- Means of payment for mortgage/cadastral fees and special taxes. -/
inductive MezzoTasseIpotecarie
  | a_versamentoUnitario | b_contrassegni | c_carteDebitoPrepagate | d_telematico | e_altroElettronico
  | contante
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 23 3
From 1 July 2017 mortgage/cadastral fees and special taxes (art. 20 c. 1 h,
i) paid to Agenzia offices are collected by a)–e); cash is not among them. -/
def mezzoAmmessoTasseIpotecarie (d : Data) (m : MezzoTasseIpotecarie) : Bool :=
  !(Data.leq ⟨2017, 7, 1⟩ d) || m != .contante

/-- @fonte tu_versamenti 23 4
If paid together with mortgage or stamp duty, those fees «possono essere
riscosse e versate» in the art. 22 manner. -/
def ammessaModalitaArt22 (contestualeImpostaIpotecariaOBollo : Bool) : Bool :=
  contestualeImpostaIpotecariaOBollo

/-- @fonte tu_versamenti 23 5
Intermediaries pay to the Treasury «entro il terzo giorno lavorativo
successivo a quello di riscossione».
@parziale the procedure and fees are set by DM -/
def scadenzaTesoreriaIntermediari (lavorativo : Giorno → Bool) (riscossione : Giorno) : Giorno :=
  nEsimoLavorativoDopo lavorativo riscossione 3

/-! ## Art. 24 — Distinta dei versamenti diretti -/

/-- @fonte tu_versamenti 24 1
«Il versamento diretto e' ricevuto dall'agente della riscossione in base a
distinta di versamento.» -/
def versamentoDirettoRicevibile (conDistinta : Bool) : Bool := conDistinta

structure Distinta where
  personaFisica : Bool
  generalita : Bool
  denominazione : Bool
  domicilioFiscale : Bool
  imposta : Bool
  periodo : Bool
  /-- number of taxes covered -/
  numeroImposte : Nat
  /-- number of deadlines covered -/
  numeroScadenze : Nat
  conformeModello : Bool
  numeroQuietanza : Option Nat

/-- @fonte tu_versamenti 24 2
The slip shows the taxpayer's particulars (name or business name for
non-natural persons), tax domicile, tax and period. -/
def distintaCompleta (d : Distinta) : Bool :=
  (if d.personaFisica then d.generalita else d.denominazione) && d.domicilioFiscale && d.imposta && d.periodo

/-- @fonte tu_versamenti 24 3
«Per ogni imposta e per ogni scadenza deve essere compilata separata
distinta.» -/
def distintaSeparata (d : Distinta) : Bool := d.numeroImposte == 1 && d.numeroScadenze == 1

/-- @fonte tu_versamenti 24 4
The agente issues a receipt and writes its number on the slip. -/
def distintaQuietanzata (d : Distinta) : Bool := d.numeroQuietanza.isSome

/-- @fonte tu_versamenti 24 5
Slip and receipt «debbono essere conformi ai modelli approvati». -/
def distintaConforme (d : Distinta) : Bool := d.conformeModello

/-- @fonte tu_versamenti 24 6
The agente cannot refuse sums «sempreche' nella distinta non risultino
assolutamente incerti i dati di cui al comma 2». -/
def puoRifiutare (datiComma2AssolutamenteIncerti : Bool) : Bool := datiComma2AssolutamenteIncerti

/-! ## Art. 25 — Riscossione coattiva -/

/-- @fonte tu_versamenti 25 1
Enforced collection of all revenues of the chapter follows artt. 121 and 122. -/
def articoliRiscossioneCoattiva : List Nat := [121, 122]

/-- @fonte tu_versamenti 25 2
For penalties under l. 689/1981 the roll is formed by the administration
competent to issue the ordinanza-ingiunzione. -/
def formaRuoloSanzioni689 (amministrazioneCompetenteOrdinanza : String) : String :=
  amministrazioneCompetenteOrdinanza

/-! ## Art. 26 — Versamento delle somme riscosse -/

/-- @fonte tu_versamenti 26 1
Within the third working day the agente pays to the Treasury the sums
credited, net of 75% of its commission, of payments and advances, of their
fees and, for the rest, of sums deferred or relieved. -/
def riversamentoAccreditate (accreditate commissione pagamentiAnticipazioni compensi dilazioniSgravi : Euro) : Euro :=
  accreditate - pct commissione 75 100 - pagamentiAnticipazioni - compensi - dilazioniSgravi

/-- @fonte tu_versamenti 26 2
Sums collected directly are paid by revenue item within the third working
day «al netto della commissione di sua spettanza» (the full commission) and
of the other c. 1 sums. -/
def riversamentoDiretto (riscosse commissione altreComma1 : Euro) : Euro :=
  riscosse - commissione - altreComma1

def scadenzaRiversamento (lavorativo : Giorno → Bool) (giorno : Giorno) : Giorno :=
  nEsimoLavorativoDopo lavorativo giorno 3

/-- @fonte tu_versamenti 26 3
Sums credited by banks not attributable to any chapter go to the chapter of
MEF «entrate eventuali e diverse» and to the recipient bodies, within the
terms of this article and art. 219. -/
def capitoloImputazione (imputabile : Option Nat) (capitoloEntrateEventuali : Nat) : Nat :=
  imputabile.getD capitoloEntrateEventuali

/-! ## Art. 27 — Norma di rinvio -/

/-- @fonte tu_versamenti 27 1
For what is not provided, the rules on income-tax collection of part I,
titles IV and VI apply «in quanto compatibili». Pure gap-filling renvoi.
@parziale compatibility is a judgement -/
def regolaApplicabile (previstaDalCapo compatibile : Bool) : Option String :=
  if previstaDalCapo then some "capo artt. 20-27"
  else if compatibile then some "parte I, titoli IV e VI" else none

/-! ## Art. 28 — Interessi moratori (imposte indirette) -/

/-- @fonte tu_versamenti 28 1
Default interest on indirect taxes at the DM rate (l. 244/2007 art. 1 c. 150).
`tassoAnnuoDiecimillesimi` = annual rate ×10,000; simple interest by days. -/
def interessiMoratori (somma : Euro) (tassoAnnuoDiecimillesimi : Int) (giorni : Int) : Euro :=
  somma * tassoAnnuoDiecimillesimi * giorni / (10000 * 365)

/-! ## Artt. 29–30 — Computo degli interessi -/

/-- @fonte tu_versamenti 29 1
Interest runs «dal giorno in cui il tributo e' divenuto esigibile». -/
def decorrenzaInteressi (esigibilita : Giorno) : Giorno := esigibilita

/-- @fonte tu_versamenti 30 1
For omitted formalities, self-assessment or return (or incomplete return),
interest runs from the day the tax «sarebbe stata dovuta» had the formality
been complete and faithful. -/
def decorrenzaInteressiOmissione (omissione : Bool) (esigibilitaEffettiva esigibilitaIpotetica : Giorno) : Giorno :=
  if omissione then esigibilitaIpotetica else decorrenzaInteressi esigibilitaEffettiva

/-! ## Art. 31 — Ritenuta diretta -/

/-- @fonte tu_versamenti 31 1
Taxes are paid by direct withholding «nei casi indicati dalla legge»
following the State's general accounting rules. -/
def modoPerRitenutaDiretta (casoPrevistoDallaLegge : Bool) : Option ModoRiscossione :=
  if casoPrevistoDallaLegge then some .ritenutaDiretta else none

/-! ## Art. 32 — Termini per il versamento diretto -/

/-- Kinds of withholding for the art. 32 deadlines. -/
inductive TipoRitenuta32
  /-- a) artt. 33, 34, 43 cc. 1–2, 44 cc. 3 and 5, 48 cc. 3, 4, 6, banks
  under DL 546/1981, premi of art. 45 -/
  | ordinaria
  /-- a) artt. 38 and 39 (commissions), with the 100-euro roll-over -/
  | provvigioni
  /-- b) art. 48 c. 2, accrued in the period even if unpaid -/
  | interessi48c2
  /-- c) art. 48 c. 1, at coupon maturity -/
  | interessi48c1
  /-- d) art. 55 profits: quarterly -/
  | utiliArt55
  deriving DecidableEq, Repr

def meseSuccessivo (anno mese : Nat) : Nat × Nat :=
  if mese == 12 then (anno + 1, 1) else (anno, mese + 1)

/-- @fonte tu_versamenti 32 1 a
By the 16th of the month after the withholding. For artt. 38–39 withholdings
not over 100 euro, payment rolls over with the next month's and anyway by
16 December; December withholdings by 16 January. `accumulato` = sum due for
the month including rolled-over amounts. Returns `none` when it rolls over. -/
def scadenzaRitenutaMensile (t : TipoRitenuta32) (anno mese : Nat) (accumulato : Euro) : Option Data :=
  let (a, m) := meseSuccessivo anno mese
  if t == .provvigioni && accumulato ≤ euro 100 && mese < 11 then none
  else if t == .provvigioni && accumulato ≤ euro 100 && mese == 11 then some ⟨anno, 12, 16⟩
  else some ⟨a, m, 16⟩

theorem art32_rinvio : scadenzaRitenutaMensile .provvigioni 2027 3 (euro 80) = none := by decide
theorem art32_novembre : scadenzaRitenutaMensile .provvigioni 2027 11 (euro 80) = some ⟨2027, 12, 16⟩ := by decide
theorem art32_dicembre : scadenzaRitenutaMensile .provvigioni 2027 12 (euro 80) = some ⟨2028, 1, 16⟩ := by decide

/-- @fonte tu_versamenti 32 1 b
Art. 48 c. 2 withholdings: «entro il sedicesimo giorno del secondo mese
successivo alla chiusura del periodo d'imposta». -/
def scadenzaInteressi48c2 (annoChiusura meseChiusura : Nat) : Data :=
  let (a1, m1) := meseSuccessivo annoChiusura meseChiusura
  let (a2, m2) := meseSuccessivo a1 m1
  ⟨a2, m2, 16⟩

/-- @fonte tu_versamenti 32 1 c
Art. 48 c. 1 withholdings: by the 16th of the month after the coupon or
periodic interest maturity. -/
def scadenzaInteressi48c1 (annoCedola meseCedola : Nat) : Data :=
  let (a, m) := meseSuccessivo annoCedola meseCedola
  ⟨a, m, 16⟩

/-- @fonte tu_versamenti 32 1 d
Art. 55 profits: by 16 April, 16 July, 16 October, 16 January for the
previous calendar quarter. `trimestre` in 1..4. -/
def scadenzaUtiliTrimestrali (anno trimestre : Nat) : Data :=
  match trimestre with
  | 1 => ⟨anno, 4, 16⟩
  | 2 => ⟨anno, 7, 16⟩
  | 3 => ⟨anno, 10, 16⟩
  | _ => ⟨anno + 1, 1, 16⟩

end LeanLeggi.Codice.Versamenti
