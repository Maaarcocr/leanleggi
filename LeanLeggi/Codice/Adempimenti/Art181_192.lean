import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 181–192
Administrative cooperation between EU Member States (dir. 2011/16/UE)
and implementation of the FATCA agreement (art. 192).
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 181 — Organizzazione -/

/-- Offices taking part in administrative cooperation. -/
inductive UfficioCoop
  | direttoreGeneraleFinanze
  | ufficioCentraleCollegamento
  | servizioCollegamento (nome : String)
  | servizioCollegamentoDipFinanze      -- the one at the Dipartimento delle finanze (c. 7)
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 181 1
«L'Autorita' competente per il territorio nazionale e' il Direttore Generale
delle finanze.» -/
def autoritaCompetente : UfficioCoop := .direttoreGeneraleFinanze

/-- Designation made by the Director General's measure (c. 2): which
service is competent for which matter. -/
structure ProvvedimentoDesignazione where
  ufficioCentrale : UfficioCoop
  competenza : String → Option UfficioCoop

/-- @fonte tu_adempimenti 181 2
«Il Direttore Generale delle finanze, con apposito provvedimento, designa
l'ufficio centrale di collegamento e i servizi di collegamento». The
designating authority must be the Director General. -/
def designazioneValida (autore : UfficioCoop) (_ : ProvvedimentoDesignazione) : Bool :=
  autore == autoritaCompetente

/-- Sources the liaison services may use (c. 3). -/
inductive FonteDati
  | datiTitoloICapoI          -- data acquired under titolo I, capo I
  | titolaritaEffettivaRegistroImprese   -- art. 21 D.Lgs. 231/2007 section
  | poteriParteIITitoliI_III  -- investigative powers
  | adeguataVerificaAntiriciclaggio      -- c. 4
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 181 3
The liaison services «forniscono all'Autorita' richiedente dell'altro Stato
membro tutti gli elementi utili»; they use the data of titolo I capo I,
access the beneficial-ownership section of the Registro delle imprese and use
the powers of parte II titoli I–III. Returns whether a source is usable by a
liaison service when acting on cooperation. -/
def fonteUtilizzabileServizio : FonteDati → Bool
  | .datiTitoloICapoI | .titolaritaEffettivaRegistroImprese | .poteriParteIITitoliI_III => true
  | .adeguataVerificaAntiriciclaggio => true   -- via c. 4
  | .altro => false

/-- Who seeks access to anti-money-laundering CDD data (cc. 4–6). -/
structure AccessoAdeguataVerifica where
  /-- requesting body is an office of the Agenzia delle entrate or of the Guardia di finanza -/
  agenziaOGdF : Bool
  /-- for an administrative inquiry of c. 3, exercising powers of parte II titoli I–III -/
  indagineComma3 : Bool
  /-- for controls on fiscal due diligence (parte II titolo II capo I sez. III) -/
  controlloAdeguataVerificaFiscale : Bool

/-- @fonte tu_adempimenti 181 4
Offices of the Agenzia and the Guardia di finanza may access documents and
data acquired for customer due diligence (art. 18 D.Lgs. 231/2007) when
conducting the inquiries of c. 3.
@fonte tu_adempimenti 181 6
«L'accesso … e' altresi' consentito nello svolgimento dei controlli
finalizzati alla verifica del corretto adempimento delle procedure di
adeguata verifica ai fini fiscali». The c. 6 extension («altresi'») widens
the purposes, not the bodies: access stays reserved to the offices of the
Agenzia and of the Guardia di finanza named in c. 4. -/
def accessoConsentito (a : AccessoAdeguataVerifica) : Bool :=
  a.agenziaOGdF && (a.indagineComma3 || a.controlloAdeguataVerificaFiscale)

/-- @fonte tu_adempimenti 181 5
If the CDD data are held by obliged entities of art. 3 D.Lgs. 231/2007
other than those of art. 193 (financial institutions), «l'Agenzia delle
entrate si avvale della Guardia di finanza» (under a convention). Returns
true when the Agenzia must act through the Guardia di finanza. -/
def tramiteGuardiaFinanza (detentoreArt3_231 detentoreArt193 : Bool) : Bool :=
  detentoreArt3_231 && !detentoreArt193

/-- @fonte tu_adempimenti 181 7
The liaison service at the Dipartimento delle finanze «e' competente allo
scambio di informazioni in materia di tributi locali». -/
def competenteTributiLocali : UfficioCoop := .servizioCollegamentoDipFinanze

/-- @fonte tu_adempimenti 181 8
The central liaison office keeps the list of liaison services up to date and
makes it accessible to the other States' central offices and the Commission. -/
structure ElencoServizi where
  aggiornato : Bool
  accessibileAltriUffici : Bool
  accessibileCommissione : Bool

def obbligoElencoAdempiuto (e : ElencoServizi) : Bool :=
  e.aggiornato && e.accessibileAltriUffici && e.accessibileCommissione

/-- @fonte tu_adempimenti 181 9
A request outside the service's competence is passed to the central office
(and the requesting authority informed); the art. 173 c. 3 time limits then
run «il giorno successivo a quello in cui la richiesta … e' trasmessa
all'ufficio centrale». Returns the start of the time limits. -/
def decorrenzaTerminiArt173 (ricezione : Data) (trasmissioneUfficioCentrale : Option Data) : Data :=
  match trasmissioneUfficioCentrale with
  | some t => t.addGiorni 1
  | none => ricezione

/-- @fonte tu_adempimenti 181 10
The central office and services «sono ricompresi nell'ambito degli uffici
gia' esistenti» at the Dipartimento, the Agenzie fiscali and the GdF:
no new office may be created for them. -/
inductive StrutturaEsistente | dipartimentoFinanze | agenzieFiscali | guardiaFinanza
  deriving DecidableEq, Repr

def collocazioneAmmessa (s : Option StrutturaEsistente) : Bool := s.isSome

/-! ## Art. 182 — Scambio di informazioni su richiesta -/

/-- @fonte tu_adempimenti 182 1
Liaison services provide the requesting authority «tutte le informazioni
utili di cui sono in possesso o che ottengono a seguito di un'indagine
amministrativa». -/
def informazioneDaFornire (utile inPossesso ottenutaDaIndagine : Bool) : Bool :=
  utile && (inPossesso || ottenutaDaIndagine)

/-- @fonte tu_adempimenti 182 2
Outgoing requests are presented by the liaison services according to their
competence under art. 181 c. 2. -/
def richiestaUscenteRegolare (prov : ProvvedimentoDesignazione) (materia : String)
    (presentatore : UfficioCoop) : Bool :=
  prov.competenza materia == some presentatore

/-- @fonte tu_adempimenti 182 3
The requested authority proceeds «come se agisse per proprio conto»: the
powers available are those it would have internally. -/
def poteriAutoritaInterpellata (poteriInterni : List FonteDati) : List FonteDati := poteriInterni

/-- @fonte tu_adempimenti 182 4
Foreseeably relevant information: reasonably relevant, under the requesting
State's law, to the tax position of one or more taxpayers identified by name
or otherwise, and whose acquisition is justified for the inquiry. -/
def prevedibilmentePertinente (ragionevolmentePertinente contribuentiIdentificati
    acquisizioneGiustificata : Bool) : Bool :=
  ragionevolmentePertinente && contribuentiIdentificati && acquisizioneGiustificata

/-- Contents of a request (cc. 5–6). -/
structure Richiesta where
  motiviFiscali : Bool                 -- c. 5 a)
  specificazioneInformazioni : Bool    -- c. 5 b)
  gruppoNonIdentificabile : Bool       -- c. 6
  descrizioneGruppo : Bool             -- c. 6 a)
  normeEFatti : Bool                   -- c. 6 b)
  chiarimentiContributo : Bool         -- c. 6 c)
  terzaParte : Bool                    -- c. 6 d) (where a third party is involved)
  coinvolgimentoTerzo : Bool

/-- @fonte tu_adempimenti 182 5 a
@fonte tu_adempimenti 182 5 b
The request states «a) i motivi di carattere fiscale … b) la specificazione
delle informazioni richieste». -/
def richiestaCompletaC5 (r : Richiesta) : Bool := r.motiviFiscali && r.specificazioneInformazioni

/-- @fonte tu_adempimenti 182 6
For a group of taxpayers not individually identifiable, at least a)–d);
d) is relevant only where a third party contributed. -/
def richiestaGruppoCompleta (r : Richiesta) : Bool :=
  !r.gruppoNonIdentificabile ||
    (r.descrizioneGruppo && r.normeEFatti && r.chiarimentiContributo &&
      (!r.coinvolgimentoTerzo || r.terzaParte))

/-! ## Art. 183 — Scambio automatico obbligatorio -/

/-- @fonte tu_adempimenti 183 1
Automatic exchange of all available information on residents of other
Member States for the categories of art. 8(1) dir. 2011/16; from 1 January
2024 the NIF of the State of residence is included «ove disponibile». -/
def nifDaIndicare (dataComunicazione : Data) (nifDisponibile : Bool) : Bool :=
  Data.le ⟨2024, 1, 1⟩ dataComunicazione && nifDisponibile

/-- @fonte tu_adempimenti 183 2
@fonte tu_adempimenti 183 3
Minimum number of art. 8(1) categories to communicate to the Commission:
at least two each year; before 1 Jan 2024 at least four (periods from
2025); before 1 Jan 2026 at least five (periods from 2026). Returns the
minimum for exchanges concerning periods starting in `anno`. -/
def minimoCategorie (annoPeriodo : Int) : Nat :=
  if annoPeriodo ≥ 2026 then 5 else if annoPeriodo ≥ 2025 then 4 else 2

theorem minimoCategorie_2026 : minimoCategorie 2026 = 5 := by decide

/-- A cross-border ruling or APA. -/
structure Ruling where
  /-- APA (art. 180 c. 1 l)) rather than ruling (lett. i)) -/
  accordoPrezzi : Bool
  soloPersoneFisiche : Bool
  dataEmanazioneOModifica : Data
  /-- amount stated in the ruling, in euro cents (none if not stated) -/
  importo : Option Euro
  /-- ruling on withholding on employment income, directors' fees, pensions of non-residents -/
  ritenutaLavoroPensioni : Bool
  /-- bilateral/multilateral APA with third countries -/
  conPaesiTerzi : Bool
  /-- treaty allows disclosure and the third-country authority authorises -/
  divulgazioneConsentita : Bool
  autorizzazioneTerzo : Bool

/-- @fonte tu_adempimenti 183 6
Amount of a ruling for a series of operations: different goods/services
are summed; the same goods/services in several operations are not summed.
Input: (identifier of the good, value) for each operation. -/
def importoSerie (ops : List (String × Euro)) : Euro :=
  let distinti := ops.foldl (fun acc (k, v) => if acc.any (·.1 == k) then acc else acc ++ [(k, v)]) []
  distinti.foldl (fun s (_, v) => s + v) 0

/-- @fonte tu_adempimenti 183 4
Liaison services exchange cross-border rulings and APAs (art. 180 c. 1
i) and l)) under art. 8-bis dir. 2011/16.
@fonte tu_adempimenti 183 6
Not for rulings solely on natural persons, unless issued, amended or renewed
after 1 Jan 2026 with an amount above 1,500,000 euro; never rulings on
withholding on employment income, directors' fees, pensions of non-residents.
@fonte tu_adempimenti 183 7
APAs with third countries are excluded where the treaty does not allow
disclosure. -/
def rulingScambioAutomatico (r : Ruling) : Bool :=
  let pfOk := !r.soloPersoneFisiche ||
    (!r.ritenutaLavoroPensioni && Data.lt ⟨2026, 1, 1⟩ r.dataEmanazioneOModifica &&
      (match r.importo with | some i => i > 150000000 | none => false))
  let paesiTerziOk := !(r.accordoPrezzi && r.conPaesiTerzi && !r.divulgazioneConsentita)
  pfOk && paesiTerziOk

/-- @fonte tu_adempimenti 183 7
Third-country APAs excluded from automatic exchange are exchanged under
art. 9 (spontaneous) if the treaty allows disclosure and the third-country
authority authorises it; when excluded under the first period, the art.
8-bis(6) information referred to in the request is still exchanged. -/
def apaPaesiTerziScambioArt9 (r : Ruling) : Bool :=
  r.accordoPrezzi && r.conPaesiTerzi && r.divulgazioneConsentita && r.autorizzazioneTerzo

def apaEsclusoScambioInfoRichiesta (r : Ruling) : Bool :=
  r.accordoPrezzi && r.conPaesiTerzi && !r.divulgazioneConsentita

/-- @fonte tu_adempimenti 183 5
Under art. 182 the liaison service «puo' inviare e richiedere informazioni
supplementari, compreso il testo integrale» of the ruling/APA. -/
def puoRichiedereTestoIntegrale (r : Ruling) : Bool := rulingScambioAutomatico r

/-- Destinations of the information. -/
inductive Destinazione | registroCentraleArt180n | statoMembro | commissione
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 183 8
Information under c. 4 «sono trasmesse al registro centrale di cui
all'articolo 180, comma 1, lettera n)». -/
def destinazioneRuling : Destinazione := .registroCentraleArt180n

/-! ## Art. 184 — NIF -/

/-- @fonte tu_adempimenti 184 1
From the period starting 1 Jan 2030 withholding agents paying employment
income or pensions to residents of another Member State record the NIF
«ove possibile» in the annual return and the certificazione unica. -/
def obbligoNifSostituto (annoPeriodo : Int) (sostitutoTUVersamenti residenteUE
    lavoroDipOPensione possibile : Bool) : Bool :=
  annoPeriodo ≥ 2030 && sostitutoTUVersamenti && residenteUE && lavoroDipOPensione && possibile

/-- @fonte tu_adempimenti 184 2
From the period starting 1 Jan 2028, ruling applications state, where
possible, the NIF of the applicant and of the other persons concerned. -/
def obbligoNifRuling (annoPeriodo : Int) (possibile : Bool) : Bool :=
  annoPeriodo ≥ 2028 && possibile

/-- Role in the country-by-country reporting (DM 23 Feb 2017 art. 2). -/
inductive RuoloCbC | controllanteCapogruppo | supplente | entitaDesignata | altro
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 184 3
From the period starting 1 Jan 2028 the resident entity filing CbC report
as ultimate parent, surrogate or designated entity records and reports,
where possible, the NIF of the group entities. -/
def obbligoNifCbC (annoPeriodo : Int) (residente : Bool) (r : RuoloCbC) (possibile : Bool) : Bool :=
  annoPeriodo ≥ 2028 && residente && r != .altro && possibile

/-- @fonte tu_adempimenti 184 4
In the art. 183 exchange and the CbC exchange the Agenzia also communicates
the NIF received under cc. 1–3. -/
def nifDaScambiare (ricevutoCc1_3 : Bool) : Bool := ricevutoCc1_3

/-! ## Art. 185 — Scambio spontaneo -/

/-- @fonte tu_adempimenti 185 1
Liaison services communicate art. 179 c. 1 information to other Member
States «nei casi di cui all'articolo 9 della direttiva 2011/16/UE». -/
def scambioSpontaneo (casoArt9Direttiva infoArt179 : Bool) : Bool := casoArt9Direttiva && infoArt179

/-! ## Art. 186 — Notifica amministrativa -/

/-- @fonte tu_adempimenti 186 1
On request of the other State, where art. 13(4) dir. 2011/16 conditions are
met, liaison services notify the addressee of acts of that State's
administrative authorities concerning taxes of art. 179 c. 3. -/
def obbligoNotificaPerConto (presuppostiArt13_4 domanda impostaArt179c3 : Bool) : Bool :=
  presuppostiArt13_4 && domanda && impostaArt179c3

/-- @fonte tu_adempimenti 186 2
Services inform the requesting authority «tempestivamente» of the follow-up
and communicate the date of notification. -/
structure EsitoNotifica where
  seguitoComunicato : Bool
  dataNotificaComunicata : Option Data

def informativaCompleta (e : EsitoNotifica) : Bool := e.seguitoComunicato && e.dataNotificaComunicata.isSome

/-- @fonte tu_adempimenti 186 3
For notifications received by the Dipartimento service (art. 181 c. 7) the
service uses the agents of Agenzia delle entrate-Riscossione (art. 102 TU
versamenti). -/
def notificatoreTributiLocali : String := "agenti Agenzia delle entrate - Riscossione"

/-- @fonte tu_adempimenti 186 4
Fee of 12.81 euro per notification charged to the Treasury (updatable by
DM; given as a parameter override), paid by January of the following year;
notification expenses as in art. 198 c. 6 TU versamenti.
Returns (total fee in cents, payment deadline). -/
def compensoNotifiche (n : Nat) (annoEspletamento : Int) (aggiornamentoDM : Option Euro := none) : Euro × Data :=
  (n * (aggiornamentoDM.getD 1281), ⟨annoEspletamento + 1, 1, 31⟩)

theorem compenso_dieci : (compensoNotifiche 10 2026).1 = 12810 := by decide

/-! ## Art. 187 — Riscontro -/

/-- @fonte tu_adempimenti 187 1
When feedback is requested, the receiving authority sends it as soon as
possible and «comunque, entro tre mesi dal momento in cui sono noti i
risultati». Returns the deadline. -/
def termineRiscontro (risultatiNoti : Data) : Data := risultatiNoti.addMesi 3

/-- @fonte tu_adempimenti 187 2
Feedback on automatic exchange «una volta all'anno». -/
def riscontriAnnuiAutomatico : Nat := 1

/-! ## Art. 188 — Disposizioni varie -/

/-- @fonte tu_adempimenti 188 1
@fonte tu_adempimenti 188 2
Requests and communications are electronic, as far as possible, on the
Commission's standard forms, except information obtained through the
presence of other States' officials in Italian offices. -/
def formaElettronicaRichiesta (possibile tramitePresenzaFunzionari : Bool) : Bool :=
  possibile && !tramitePresenzaFunzionari

/-- @fonte tu_adempimenti 188 3
Foreign officials present in offices or inquiries must be able to produce
«in qualsiasi momento, un mandato scritto» stating identity and capacity. -/
def presenzaFunzionarioRegolare (mandatoScritto indicaIdentita indicaQualifica : Bool) : Bool :=
  mandatoScritto && indicaIdentita && indicaQualifica

/-- @fonte tu_adempimenti 188 4
The Dipartimento delle finanze communicates annually to the Commission the
information needed to assess cooperation. -/
def comunicazioniAnnueCommissione : Nat := 1

/-! ## Art. 189 — Utilizzo delle informazioni -/

/-- @fonte tu_adempimenti 189 1
Exchanged information may be passed on to another Member State or a third
country within the limits of chapters IV and VI of dir. 2011/16.
@parziale the directive's conditions are an input -/
def ritrasmissioneAmmessa (condizioniCapiIV_VI : Bool) : Bool := condizioniCapiIV_VI

/-! ## Art. 190 — Violazione dei dati -/

/-- Data breach facts. -/
structure Violazione where
  pressoAgenzia : Bool
  effettiLimitabiliSubito : Bool
  pressoAltroStato : Bool

/-- @fonte tu_adempimenti 190 1
Every breach and remedy is communicated to the Commission without delay and
in writing. -/
def comunicaCommissione (_ : Violazione) : Bool := true

/-- @fonte tu_adempimenti 190 2
If the effects cannot be limited immediately, the Agenzia requests in
writing the suspension of access to the CCN. -/
def chiedeSospensioneCCN (v : Violazione) : Bool := v.pressoAgenzia && !v.effettiLimitabiliSubito

/-- @fonte tu_adempimenti 190 3
If the breach occurred in another State, the Agenzia «puo' sospendere con
effetto immediato lo scambio» (a power, not a duty) and notifies the
Commission and the States in writing. -/
def puoSospendereScambio (v : Violazione) : Bool := v.pressoAltroStato

/-! ## Art. 191 -/

/-- @fonte tu_adempimenti 191 1
No duty to inquire or communicate where doing so for own purposes «non sia
consentito dall'ordinamento». -/
def obbligoIndagine (consentitoPerFiniPropri : Bool) : Bool := consentitoPerFiniPropri

/-! ## Art. 192 -/

/-- @fonte tu_adempimenti 192 1
Automatic exchange under the agreement of art. 1 l. 95/2015 (FATCA) and
other agreements with foreign States is governed by artt. 193–197. -/
def regimeScambioAccordi (accordoL95_2015OAltroStato : Bool) : Option (Nat × Nat) :=
  if accordoL95_2015OAltroStato then some (193, 197) else none

end LeanLeggi.Codice.Adempimenti.ParteB
