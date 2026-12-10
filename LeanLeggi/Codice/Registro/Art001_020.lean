import LeanLeggi.Codice.Registro.VocabolarioA
/-!
# TU imposta di registro, Parte I (imposta di registro): artt. 1–20
-/
namespace LeanLeggi.Codice.Registro
open LeanLeggi.Codice

/-! ## Art. 1 — Oggetto dell'imposta -/

/-- @fonte tu_registro 1 1
«L'imposta di registro si applica, nella misura indicata nella tariffa … agli
atti soggetti a registrazione e a quelli volontariamente presentati per la
registrazione.» The measure comes from the tariff (an input). -/
def impostaRegistro (soggettoARegistrazione presentatoVolontariamente : Bool)
    (misuraTariffa : Misura) (base : Euro) : Euro :=
  if soggettoARegistrazione || presentatoVolontariamente then importoMisura base misuraTariffa else 0

/-! ## Art. 2 — Atti soggetti a registrazione -/

/-- Facts about an act for art. 2. -/
structure FattiAtto2 where
  forma : FormaAtto
  indicatoInTariffa : Bool
  formatoInItalia : Bool
  /-- a contratto verbale listed in art. 3 c. 1 -/
  verbaleArt3 : Bool := false
  /-- an operation listed in art. 4 -/
  operazioneArt4 : Bool := false
  /-- made abroad (incl. by Italian consuls) and transfers ownership or
  creates/transfers other real rights, including security, on immovables or
  businesses in Italy, or leases them -/
  esteroSuImmobiliAziendeItalia : Bool := false

/-- @fonte tu_registro 2 1
«Sono soggetti a registrazione»: a) acts in the tariff written in Italy;
b) the verbal contracts of art. 3 c. 1; c) the operations of art. 4; d) acts
made abroad transferring or creating real rights on, or leasing, immovables
or businesses in Italy. -/
def soggettoARegistrazione (f : FattiAtto2) : Bool :=
  (f.indicatoInTariffa && f.formatoInItalia && f.forma != .contrattoVerbale
    && f.forma != .operazioneSocietaEstera)                       -- a)
  || (f.forma == .contrattoVerbale && f.verbaleArt3)               -- b)
  || (f.forma == .operazioneSocietaEstera && f.operazioneArt4)     -- c)
  || (!f.formatoInItalia && f.esteroSuImmobiliAziendeItalia)       -- d)

/-! ## Art. 3 — Contratti verbali -/

/-- Kinds of verbal contract relevant to art. 3. -/
inductive ContrattoVerbale
  /-- lease of immovables in Italy (and assignments, terminations, extensions) -/
  | locazioneImmobileItalia
  /-- transfer or lease of a business in Italy, or real rights of enjoyment on it
  (and assignments, terminations, extensions) -/
  | aziendaItalia
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_registro 3 1
«Sono soggetti a registrazione i contratti verbali: a) di locazione o affitto
di beni immobili esistenti nel territorio dello Stato …; b) di trasferimento e
di affitto di aziende esistenti nel territorio dello Stato …». -/
def verbaleSoggetto : ContrattoVerbale → Bool
  | .locazioneImmobileItalia => true
  | .aziendaItalia => true
  | .altro => false

/-- @fonte tu_registro 3 2
«Per gli altri contratti verbali si applicano le disposizioni dell'articolo
26»: they are taxed only when enunciated (art. 26). Returns whether the
verbal contract is taxed: either listed in c. 1 or enunciated under art. 26. -/
def verbaleTassato (c : ContrattoVerbale) (enunciatoArt26 : Bool) : Bool :=
  verbaleSoggetto c || (c == .altro && enunciatoArt26)

/-! ## Art. 4 — Operazioni di società ed enti esteri -/

/-- A foreign company or entity of art. 4 a): a company of any kind set up
abroad, or another entity whose exclusive or main object is commercial or
agricultural activity, set up abroad. -/
structure EnteEstero where
  societa : Bool
  oggettoCommercialeOAgricolo : Bool
  costituitoAllEstero : Bool
  sedeAmministrazioneUE : Bool
  sedeLegaleUE : Bool
  /-- in its EU state it is subject to the directive 2008/7/CE tax -/
  soggettoImpostaDirettivaUE : Bool := true

def EnteEstero.ammesso (e : EnteEstero) : Bool :=
  e.costituitoAllEstero && (e.societa || e.oggettoCommercialeOAgricolo)

/-- Operations of art. 4. -/
inductive OperazioneEstera
  | a_istituzioneSedeAmministrazione
  | b_istituzioneSedeLegale
  /-- transfer from a non-EU state; `sedeAmministrazione` = it is the seat of
  administration that moves (otherwise the legal seat) -/
  | c_trasferimentoDaExtraUE (sedeAmministrazione : Bool)
  /-- transfer of the seat of administration from another EU state -/
  | d_trasferimentoAmministrazioneDaUE (impostaAssoltaProvenienza : Bool)
  /-- transfer of the legal seat from another EU state -/
  | e_trasferimentoLegaleDaUE (impostaAssoltaProvenienza : Bool)
  /-- establishment or transfer of a branch -/
  | f_sedeSecondaria (trasferimento impostaAssoltaAltroStatoUE : Bool)
  | g_capitaliSediSecondarie
  | h_oggettoPrincipale
  deriving DecidableEq, Repr

/-- @fonte tu_registro 4 1
«Sono soggetti a registrazione» the operations a)–h) of foreign companies and
entities, each with its EU-seat condition. -/
def operazioneEsteraSoggetta (e : EnteEstero) : OperazioneEstera → Bool
  | .a_istituzioneSedeAmministrazione => e.ammesso
  | .b_istituzioneSedeLegale => e.ammesso && !e.sedeAmministrazioneUE
  | .c_trasferimentoDaExtraUE amm =>
      e.ammesso && (if amm then !e.sedeLegaleUE else !e.sedeAmministrazioneUE)
  | .d_trasferimentoAmministrazioneDaUE assolta => e.ammesso && !assolta
  | .e_trasferimentoLegaleDaUE assolta => e.ammesso && !e.sedeAmministrazioneUE && !assolta
  | .f_sedeSecondaria trasf assolta =>
      e.ammesso && !e.sedeAmministrazioneUE && !e.sedeLegaleUE && !(trasf && assolta)
  | .g_capitaliSediSecondarie => e.ammesso && !e.sedeAmministrazioneUE && !e.sedeLegaleUE
  | .h_oggettoPrincipale =>
      e.ammesso && (!(e.sedeLegaleUE || e.sedeAmministrazioneUE) || !e.soggettoImpostaDirettivaUE)

/-! ## Art. 5 — Termine fisso e caso d'uso -/

/-- @fonte tu_registro 5 1
«Sono soggetti a registrazione in termine fisso gli atti indicati nella parte
I della tariffa … e in caso d'uso quelli indicati nella parte II.» -/
def obbligoDaTariffa : ParteTariffa → Obbligo
  | .parteI => .termineFisso
  | .parteII => .casoDUso
  | .tabella => .nessuno
  | .nessuna => .nessuno

/-- An IVA-related disposition in a private deed, for art. 5 c. 2. -/
structure DisposizioneIva where
  soggettaIva : Bool
  /-- between members of a gruppo IVA -/
  infragruppoIva : Bool := false
  /-- IVA not due under TU IVA artt. 2, 15, 17, 18, 19, 20, 22 or art. 72 c. 6 -/
  nonDovutaArtt2_22_72 : Bool := false
  /-- exempt and taxable under TU IVA art. 37 c. 1 h), i), l), gg), or exempt
  lease of immovables under art. 37 c. 2 (or, intra-group, would be if done
  with a non-member) -/
  art37 : Bool := false

/-- @fonte tu_registro 5 2
Second and third periods: «Si considerano soggette all'imposta sul valore
aggiunto anche» intra-group supplies and those for which IVA is not due under
the listed articles, except the art. 37 cases. -/
def consideraSoggettaIva (d : DisposizioneIva) : Bool :=
  d.soggettaIva || ((d.infragruppoIva || d.nonDovutaArtt2_22_72) && !d.art37)

/-- @fonte tu_registro 5 2
«Le scritture private non autenticate sono soggette a registrazione in caso
d'uso se tutte le disposizioni in esse contemplate sono relative a operazioni
soggette all'imposta sul valore aggiunto.» -/
def scritturaPrivataInCasoDUso (forma : FormaAtto) (ds : List DisposizioneIva) : Bool :=
  forma == .scritturaPrivataNonAutenticata && ds.all consideraSoggettaIva

/-! ## Art. 6 — Caso d'uso -/

/-- Facts about a deposit, for art. 6. -/
structure Deposito where
  /-- deposited «per essere acquisito agli atti» -/
  acquisitoAgliAtti : Bool
  /-- with court registries in their administrative activity, or with State or
  local-government administrations or their control bodies -/
  pressoCancelleriaOAmministrazione : Bool
  /-- to fulfil an obligation of those administrations -/
  perObbligazioneAmministrazione : Bool
  /-- deposit mandatory by law or regulation -/
  obbligatorioPerLegge : Bool

/-- @fonte tu_registro 6 1
«Si ha caso d'uso quando un atto si deposita, per essere acquisito agli atti,
presso le cancellerie giudiziarie … o presso le amministrazioni dello Stato o
degli enti pubblici territoriali … salvo che il deposito avvenga ai fini
dell'adempimento di un'obbligazione … ovvero sia obbligatorio per legge o
regolamento.» -/
def casoDUso (d : Deposito) : Bool :=
  d.acquisitoAgliAtti && d.pressoCancelleriaOAmministrazione
    && !d.perObbligazioneAmministrazione && !d.obbligatorioPerLegge

/-! ## Art. 7 — Atti non soggetti a registrazione -/

/-- @fonte tu_registro 7 1
Acts in the tabella: no obligation to register even in case of use; «se
presentati per la registrazione, l'imposta e' dovuta in misura fissa». Second
period: the rule «si applica agli atti indicati nella medesima tabella, agli
articoli 4, 5, 11 e 12, anche se autenticati o redatti in forma pubblica»; so
for the other tabella articles an authenticated or public act falls outside
art. 7 (`none`: the general rules apply). Returns (obligation, measure if
presented) when art. 7 governs the act. -/
def attoInTabella (articoloTabella : Nat) (forma : FormaAtto) (misuraFissa : Euro) :
    Option (Obbligo × Misura) :=
  let formaQualificata := forma == .attoPubblico || forma == .scritturaPrivataAutenticata
  if formaQualificata && !([4, 5, 11, 12].contains articoloTabella) then none
  else some (.nessuno, .fissa misuraFissa)

/-! ## Art. 8 — Registrazione volontaria -/

/-- @fonte tu_registro 8 1
«Chiunque vi abbia interesse puo' richiedere in qualsiasi momento, pagando la
relativa imposta, la registrazione di un atto.» -/
def puoRichiedereRegistrazione (interessato impostaPagata : Bool) : Bool :=
  interessato && impostaPagata

/-! ## Art. 9 — Ufficio competente -/

/-- Competent office. -/
inductive Ufficio
  /-- the office where the public official obliged under art. 10 c. 1 b)/c) resides -/
  | residenzaPubblicoUfficiale
  | qualsiasi
  deriving DecidableEq, Repr

/-- @fonte tu_registro 9 1
Public acts, authenticated private deeds and acts of judicial bodies: the
office «nella cui circoscrizione risiede il pubblico ufficiale obbligato». -/
def ufficioCompetente : FormaAtto → Ufficio
  | .attoPubblico | .scritturaPrivataAutenticata | .attoGiurisdizionale => .residenzaPubblicoUfficiale
  | _ => .qualsiasi

/-- @fonte tu_registro 9 2
«La registrazione di tutti gli altri atti puo' essere eseguita da qualsiasi
ufficio dell'Agenzia delle entrate.» -/
theorem altriAttiQualsiasiUfficio : ufficioCompetente .scritturaPrivataNonAutenticata = .qualsiasi := rfl

/-! ## Art. 10 — Soggetti obbligati -/

/-- Persons obliged to ask for registration. -/
inductive Obbligato
  /-- a) the contracting parties; for art. 4 operations the representatives or
  a person liable for the entity's obligations -/
  | a_parti
  /-- b) notaries, bailiffs, PA secretaries and other public officials -/
  | b_pubbliciUfficiali
  /-- c) court clerks and secretaries -/
  | c_cancellieri
  /-- d) tax officials and Guardia di finanza for registration d'ufficio (art. 19) -/
  | d_funzionariFinanziari
  /-- e) real-estate agents registered in the companies register or REA -/
  | e_mediatoriImmobiliari
  deriving DecidableEq, Repr

/-- @fonte tu_registro 10 1
«Sono obbligati a richiedere la registrazione» a)–e). Given the act's form and
whether it is a negotial private deed concluded through a registered estate
agent, or an act to be registered d'ufficio, returns the obliged persons. -/
def obbligati (forma : FormaAtto) (formatoAllEstero : Bool) (tramiteMediatoreIscritto : Bool)
    (registrazioneDUfficio : Bool) : List Obbligato :=
  let base := match forma with
    | .scritturaPrivataNonAutenticata | .contrattoVerbale | .operazioneSocietaEstera | .denuncia => [.a_parti]
    | .attoPubblico | .scritturaPrivataAutenticata => if formatoAllEstero then [.a_parti] else [.b_pubbliciUfficiali]
    | .attoGiurisdizionale => [.c_cancellieri]
  let base := if formatoAllEstero && !base.contains .a_parti then .a_parti :: base else base
  let base := if registrazioneDUfficio then base ++ [.d_funzionariFinanziari] else base
  if tramiteMediatoreIscritto && forma == .scritturaPrivataNonAutenticata
  then base ++ [.e_mediatoriImmobiliari] else base

/-! ## Art. 11 — Richiesta di registrazione degli atti scritti -/

/-- @fonte tu_registro 11 1
«La richiesta di registrazione degli atti scritti e' presentata mediante
modello approvato con provvedimento del direttore dell'Agenzia delle
entrate.» -/
def richiestaValida (suModelloApprovato : Bool) : Bool := suModelloApprovato

/-- What must be filed with the request. -/
inductive DaPresentare
  | proceduraTelematicaArt12
  | originaleECopiaConforme
  | soloOriginale
  | modalitaProvvedimento
  deriving DecidableEq, Repr

/-- @fonte tu_registro 11 2
Public acts and authenticated deeds: art. 12 where applicable; otherwise the
art. 10 c. 1 b) officials file the act «e una copia certificata conforme»;
the c) clerks file «unicamente l'originale dell'atto». -/
def daPresentare (o : Obbligato) (forma : FormaAtto) (telematicaAttiva : Bool) : DaPresentare :=
  if (forma == .attoPubblico || forma == .scritturaPrivataAutenticata) && telematicaAttiva then
    .proceduraTelematicaArt12
  else match o with
    | .b_pubbliciUfficiali => .originaleECopiaConforme
    | .c_cancellieri => .soloOriginale
    | _ => .modalitaProvvedimento

/-- @fonte tu_registro 11 3
«Nei casi diversi da quelli previsti al comma 2, l'atto da registrare e'
presentato … secondo le modalita', anche telematiche, definite con
provvedimento del direttore». -/
theorem altriCasiModalitaProvvedimento :
    daPresentare .a_parti .scritturaPrivataNonAutenticata false = .modalitaProvvedimento := rfl

/-- @fonte tu_registro 11 4
The art. 10 c. 1 d) officials «devono presentare gli atti rinvenuti ai sensi
dell'articolo 19, comma 1, lettera a)» and those lawfully obtained under
art. 19 c. 1 b). -/
def obbligoPresentazioneFunzionari (rinvenutoArt19a ottenutoArt19b : Bool) : Bool :=
  rinvenutoArt19a || ottenutoArt19b

/-- Translation of a foreign-language act. -/
inductive Traduttore
  | peritoIscrittoTribunale
  | incaricatoPresidenteTribunale
  | nessuno
  deriving DecidableEq, Repr

/-- @fonte tu_registro 11 5
Foreign-language acts need a sworn translation by an expert registered with
the court; failing such experts in the district of the competent office, by a
person appointed by the court president. -/
def traduttoreRichiesto (linguaStraniera periti : Bool) : Traduttore :=
  if !linguaStraniera then .nessuno
  else if periti then .peritoIscrittoTribunale else .incaricatoPresidenteTribunale

/-- @fonte tu_registro 11 6
C. 5 does not apply where the act is filed, respecting competence, in parts of
the State where the law admits the language used. -/
def traduzioneNecessaria (linguaStraniera linguaAmmessaNelTerritorio : Bool) : Bool :=
  linguaStraniera && !linguaAmmessaNelTerritorio

/-- Kinds of attachment, for art. 11 c. 7. -/
inductive Allegato
  | parteIntegrante | frazionamentoPlanimetriaDisegnoFoto | nonSoggettoARegistrazione | altro
  deriving DecidableEq, Repr

/-- @fonte tu_registro 11 7
The request covers the attachments too, «ma non importa applicazione
dell'imposta» for integral parts, plans, drawings, photos and similar, or acts
not subject to registration. Returns whether the attachment is taxed. -/
def allegatoTassato : Allegato → Bool
  | .altro => true
  | _ => false

/-! ## Art. 12 — Procedure telematiche e modello unico -/

/-- Formalities covered by art. 12. -/
inductive Formalita
  | registrazione | trascrizione | iscrizione | annotazione | volturaCatastale
  deriving DecidableEq, Repr

/-- @fonte tu_registro 12 1
Registration of acts on rights over immovables, transcriptions,
inscriptions, annotations and cadastral transfers are done «con procedure
telematiche». -/
def proceduraTelematica (f : Formalita) (dirittiSuImmobili : Bool) : Bool :=
  match f with
  | .registrazione => dirittiSuImmobili
  | _ => true

/-- @fonte tu_registro 12 2
The MEF decree (with Giustizia) fixes the progressive activation, also by
subject, area and act type. Activation is an input predicate.
@parziale the activation schedule is set by decree -/
def servizioAttivato (attivazioneDM : (soggetto area tipo : Nat) → Bool) (s a t : Nat) : Bool :=
  attivazioneDM s a t

/-- @fonte tu_registro 12 3
For acts under the telematic procedure, requests, notes and applications «sono
presentate su un modello unico informatico da trasmettere per via telematica»
with all documentation; the decree may allow filing on a digital medium.
@parziale the decree options are inputs -/
def modelloUnicoObbligatorio (attivata : Bool) : Bool := attivata

/-- @fonte tu_registro 12 4
Telematic filing: formalities are done «previo pagamento dei tributi dovuti in
base ad autoliquidazione»; if the link fails, filing on a digital medium
replaces it, payment still required. -/
def eseguibile (pagatoAutoliquidazione : Bool) : Bool := pagatoAutoliquidazione

def canalePresentazione (collegamentoRegolare : Bool) : String :=
  if collegamentoRegolare then "telematico" else "supporto informatico"

/-- @fonte tu_registro 12 5
In libro fondiario municipalities (R.D. 499/1929) the modello unico matters
only for registration and cadastral transfer. -/
def modelloUnicoRileva (libroFondiario : Bool) (f : Formalita) : Bool :=
  !libroFondiario || f == .registrazione || f == .volturaCatastale

/-! ## Art. 13 — Controllo delle autoliquidazioni -/

/-- @fonte tu_registro 13 1
If a higher tax is due on the act's elements, the office notifies an avviso
di liquidazione «entro il termine di sessanta giorni dalla presentazione del
modello unico informatico». -/
def avvisoTempestivo (presentazione notifica : Giorno) : Bool := entro presentazione 60 notifica

/-- @fonte tu_registro 13 1
Art. 10 c. 1 b) officials pay «entro quindici giorni» of the notice; after
that, besides the sanction of TU sanzioni art. 41-bis, late-payment interest
runs from the last day for requesting registration. Returns the days of
interest due (0 if paid in time). -/
def giorniInteressiMora (notifica pagamento ultimoGiornoRichiesta : Giorno) : Int :=
  if entro notifica 15 pagamento then 0 else pagamento - ultimoGiornoRichiesta

/-- @fonte tu_registro 13 1
Fourth period: notaries may offset all overpayments in self-assessment against
the tax on later acts, «con conseguente esclusione della possibilita' di
richiedere il rimborso». Returns (offset now, residual credit, refund). Third
period (reporting wilful or grossly negligent errors to the disciplinary
bodies) is `segnalazioneDisciplinare`. -/
def compensazioneNotaio (eccedenza impostaAttiPosteriori : Euro) : Euro × Euro × Euro :=
  let c := min eccedenza impostaAttiPosteriori
  (c, eccedenza - c, 0)

def segnalazioneDisciplinare (dolo colpaGrave : Bool) : Bool := dolo || colpaGrave

/-- @fonte tu_registro 13 1-bis
Property-publicity formalities asked by others than art. 10 b) officials: the
office notifies within the decadence terms of art. 17 c. 2 of D.Lgs. 347/1990
an avviso inviting payment «entro il termine di sessanta giorni» of the
tax, the TU sanzioni art. 38 sanction and interest; paid in time, the
sanction «e' ridotto a un terzo». Returns the sanction payable. -/
def sanzioneAvvisoPubblicita (sanzione : Euro) (notifica pagamento : Giorno) : Euro :=
  if entro notifica 60 pagamento then sanzione / 3 else sanzione

/-! ## Art. 14 — Disposizioni di attuazione
@nonnormativo tu_registro 14 1 delegation to a regulation (L. 662/1996 art. 3 c. 136) to adapt the rules and set a single rounding criterion
@nonnormativo tu_registro 14 2 the MEF/Giustizia decree approves the modello unico and its technical rules
@nonnormativo tu_registro 14 3 the Agenzia director may define simplified filing and payment arrangements
-/

/-! ## Art. 15 — Intermediari abilitati -/

/-- @fonte tu_registro 15 1
Authorized intermediaries (L. 340/2000 art. 31 c. 2-quater) must request
telematic registration of share-transfer deeds (D.L. 112/2008 art. 36 c. 1-bis)
and pay the tax they compute, and are liable under art. 58 cc. 1 and 5; for
bollo, tariff allegato 3 parte I art. 1 c. 3 c) applies. Returns (must file
telematically, liable for the tax). -/
def obblighiIntermediario (intermediarioAbilitato trasferimentoQuote : Bool) : Bool × Bool :=
  let b := intermediarioAbilitato && trasferimentoQuote
  (b, b)

/-! @nonnormativo tu_registro 15 2 the Agenzia director sets terms and arrangements for c. 1 -/

/-! ## Art. 16 — Contratti verbali e operazioni estere -/

/-- Contents of a denuncia (art. 16 c. 1; also art. 21 c. 4). -/
structure Denuncia where
  doppioOriginale : Bool
  suModelloUfficio : Bool
  sottoscrittaDaParte : Bool
  generalitaEDomicilio : Bool
  luogoEData : Bool
  oggetto : Bool
  corrispettivo : Bool
  durata : Bool

/-- @fonte tu_registro 16 1
Verbal contracts subject to fixed-term registration (except lease
assignments, terminations and extensions of art. 21) are registered by a
denuncia «in doppio originale» on the office's forms, signed by at least one
party, stating parties, place and date, object, price and duration. -/
def denunciaRegolare (d : Denuncia) : Bool :=
  d.doppioOriginale && d.suModelloUfficio && d.sottoscrittaDaParte && d.generalitaEDomicilio
    && d.luogoEData && d.oggetto && d.corrispettivo && d.durata

/-- @fonte tu_registro 16 2
For art. 4 operations not resulting from a written act, the denuncia is signed
by the representative or by a person liable for the entity's obligations. -/
def firmatarioDenunciaEstera (rappresentante responsabileObbligazioni : Bool) : Bool :=
  rappresentante || responsabileObbligazioni

/-- @fonte tu_registro 16 3
«Ai fini del presente testo unico la denuncia assume qualita' di atto.» -/
def formaDenuncia : FormaAtto := .denuncia

/-! ## Art. 17 — Termini per la richiesta di registrazione -/

/-- @fonte tu_registro 17 1
Fixed-term registration: «entro trenta giorni dalla data dell'atto se formato
in Italia, entro sessanta giorni se formato all'estero» (save art. 21 c. 4). -/
def termineGiorni (formatoInItalia : Bool) : Nat := if formatoInItalia then 30 else 60

/-- @fonte tu_registro 17 2
Transfer decrees and acts received with them: the clerks register «entro
sessanta giorni da quello in cui il provvedimento e' stato pubblicato». -/
def termineDecretoTrasferimento (pubblicazione : Giorno) : Giorno := pubblicazione + 60

/-- Kind of act, for the start of the period (art. 17 c. 3). -/
inductive Decorrenza
  | unGiorno (data : Giorno)
  /-- inventories, surveys and acts made over several days -/
  | piuGiorni (chiusura : Giorno)
  | scritturaAutenticata (ultimaAutenticazione : Giorno)
  | contrattoVerbale (inizioEsecuzione : Giorno)

/-- @fonte tu_registro 17 3
The period runs from the closing date for acts made over several days, from
the last authentication for authenticated deeds and from the start of
performance for verbal contracts. -/
def dataDecorrenza : Decorrenza → Giorno
  | .unGiorno d | .piuGiorni d | .scritturaAutenticata d | .contrattoVerbale d => d

def scadenzaRegistrazione (dec : Decorrenza) (formatoInItalia : Bool) : Giorno :=
  dataDecorrenza dec + termineGiorni formatoInItalia

/-- @fonte tu_registro 17 4
Other judicial acts: clerks register «decorsi dieci giorni ed entro trenta
giorni» from publication when the art. 68 c. 5 elements appear from the file;
otherwise within thirty days of acquiring them. Returns the window
(first day, last day). -/
def finestraAttiGiudiziari (pubblicazione : Giorno) (acquisizioneElementi : Option Giorno) : Giorno × Giorno :=
  match acquisizioneElementi with
  | none => (pubblicazione + 10, pubblicazione + 30)
  | some a => (a, a + 30)

/-- @fonte tu_registro 17 5
Art. 16 c. 2 cases: «entro trenta giorni dalla iscrizione nel registro delle
imprese … e in ogni caso non oltre sessanta giorni dalla istituzione o dal
trasferimento della sede». -/
def scadenzaOperazioneEstera (iscrizione : Option Giorno) (operazione : Giorno) : Giorno :=
  match iscrizione with
  | some i => min (i + 30) (operazione + 60)
  | none => operazione + 60

/-! ## Art. 18 — Atti soggetti ad approvazione od omologazione -/

/-- @fonte tu_registro 18 1
For acts needing approval or homologation the art. 17 period runs from the day
the obliged persons were notified under c. 2; for acts executable only after a
statutory interval, from the day they became executable. -/
def decorrenzaArt18 (notiziaApprovazione : Option Giorno) (eseguibile : Giorno) : Giorno :=
  notiziaApprovazione.getD eseguibile

/-- @fonte tu_registro 18 2
The approving officials must notify the parties or the notaries «entro cinque
giorni dall'emanazione del provvedimento» by registered letter with receipt. -/
def notiziaTempestiva (emanazione invio : Giorno) (raccomandataAR : Bool) : Bool :=
  raccomandataAR && entro emanazione 5 invio

/-- @fonte tu_registro 18 3
The approval measure and the c. 2 letter must be attached, in original or
certified copy, to the act. -/
def allegatiArt18Completi (provvedimento lettera : Bool) : Bool := provvedimento && lettera

/-! ## Art. 19 — Registrazione d'ufficio -/

/-- Cases of art. 19 c. 1. -/
inductive CasoUfficio
  /-- a) acts kept by the public official or court registry (or from repertory entries) -/
  | a_attiConservati
  /-- b) unauthenticated fixed-term deeds deposited with public offices, seized,
  or seen during audits for other taxes -/
  | b_scrittureAcquisite
  /-- c) verbal contracts of art. 3 c. 1 a) and art. 4 operations proved by
  grave, precise and concordant presumptions -/
  | c_presunzioniLocazioniOperazioniEstere
  /-- d) verbal business contracts of art. 3 c. 1 b) inferred from changes of
  firm, sign or ownership of the same business or other presumptions -/
  | d_presunzioniAzienda
  /-- e) fixed-term acts after the decadenza of TU adempimenti art. 303 c. 1,
  and case-of-use acts when deposited under art. 6 -/
  | e_decadenzaOCasoDUso
  deriving DecidableEq, Repr

/-- Facts deciding whether a case of art. 19 c. 1 applies. -/
structure FattiUfficio where
  forma : FormaAtto
  /-- a) public act or private deed kept by the official who drew up or
  authenticated it, or judicial act kept by the court registry (or, if not
  found, entered in the repertories) -/
  conservatoOInRepertorio : Bool := false
  /-- b) the deed is subject to fixed-term registration -/
  termineFisso : Bool := false
  /-- b) deposited with public offices -/
  depositataPressoPubbliciUffici : Bool := false
  /-- b) lawfully obtained under a law authorizing seizure -/
  sequestroAutorizzato : Bool := false
  /-- b) seen during accesses, inspections or audits for other taxes -/
  visioneInVerifica : Bool := false
  /-- c) verbal lease of art. 3 c. 1 a) or art. 4 operation -/
  verbaleArt3aOOperazioneArt4 : Bool := false
  /-- d) verbal business contract of art. 3 c. 1 b) -/
  verbaleArt3b : Bool := false
  provaDiretta : Bool := false
  presunzioniGravi : Bool := false
  /-- d) same business continued in the same premises (or part of them) -/
  stessaAttivitaStessoLocale : Bool := false
  /-- d) change of firm, sign or ownership of the business -/
  cambioDittaInsegnaTitolarita : Bool := false
  /-- e) fixed-term act after the decadenza of TU adempimenti art. 303 c. 1 -/
  decadenzaArt303 : Bool := false
  /-- e) case-of-use act deposited under art. 6 -/
  depositoCasoDUsoArt6 : Bool := false

/-- The case of art. 19 c. 1 that applies, if any (first matching letter). -/
def casoUfficio (f : FattiUfficio) : Option CasoUfficio :=
  let scritta := f.forma == .attoPubblico || f.forma == .scritturaPrivataAutenticata
    || f.forma == .scritturaPrivataNonAutenticata || f.forma == .attoGiurisdizionale
  if scritta && f.conservatoOInRepertorio then some .a_attiConservati
  else if f.forma == .scritturaPrivataNonAutenticata && f.termineFisso
      && (f.depositataPressoPubbliciUffici || f.sequestroAutorizzato || f.visioneInVerifica) then
    some .b_scrittureAcquisite
  else if f.verbaleArt3aOOperazioneArt4 && !f.provaDiretta && f.presunzioniGravi then
    some .c_presunzioniLocazioniOperazioniEstere
  else if f.verbaleArt3b && !f.provaDiretta
      && ((f.stessaAttivitaStessoLocale && f.cambioDittaInsegnaTitolarita) || f.presunzioniGravi) then
    some .d_presunzioniAzienda
  else if (f.termineFisso && f.decadenzaArt303) || f.depositoCasoDUsoArt6 then
    some .e_decadenzaOCasoDUso
  else none

/-- @fonte tu_registro 19 1
«In mancanza di richiesta da parte dei soggetti indicati all'articolo 10,
comma 1, lettere a), b) e c), la registrazione e' eseguita d'ufficio, previa
riscossione dell'imposta dovuta» in the cases a)–e) (`casoUfficio`). -/
def registrazioneDUfficio (richiestaPresentata : Bool) (caso : Option CasoUfficio) (impostaRiscossa : Bool) : Bool :=
  !richiestaPresentata && caso.isSome && impostaRiscossa

/-- `registrazioneDUfficio` driven by the facts of art. 19 c. 1 a)–e).
@fonte tu_registro 19 1 -/
def registrazioneDUfficioDaFatti (richiestaPresentata : Bool) (f : FattiUfficio) (impostaRiscossa : Bool) : Bool :=
  registrazioneDUfficio richiestaPresentata (casoUfficio f) impostaRiscossa

/-- @fonte tu_registro 19 2
In cases c) and d) contrary proof is allowed, «a esclusione di quella
testimoniale». -/
def provaContrariaAmmessa (caso : CasoUfficio) (testimoniale : Bool) : Bool :=
  (caso == .c_presunzioniLocazioniOperazioniEstere || caso == .d_presunzioniAzienda) && !testimoniale

/-! ## Art. 20 — Esecuzione della registrazione -/

/-- @fonte tu_registro 20 1
Save art. 21, registration is done after payment of the tax computed by the
obliged persons, «con la data del giorno in cui e' stata richiesta». -/
def dataRegistrazione (richiesta : Giorno) (pagato : Bool) : Option Giorno :=
  if pagato then some richiesta else none

/-- @fonte tu_registro 20 2
The register entry: annual progressive number, date, applicant, nature of the
act, parties and sums collected. -/
structure AnnotazioneRegistro where
  numeroProgressivoAnnuale : Nat
  data : Giorno
  richiedente : String
  natura : String
  parti : List String
  sommeRiscosse : Euro

/-- @fonte tu_registro 20 3
The office notes on the act date and number and the receipt, or that it was
registered on credit; also on attachments. -/
inductive Quietanza
  | pagata (importo : Euro)
  | aDebito
  deriving DecidableEq, Repr

structure AnnotazioneSullAtto where
  data : Giorno
  numero : Nat
  quietanza : Quietanza
  ancheSuAllegati : Bool := true

/-- @fonte tu_registro 20 4
When fixed tax was paid under art. 31, «deve esserne fatta espressa
menzione». -/
def menzioneArt31Richiesta (fissaArt31 : Bool) : Bool := fissaArt31

/-- @fonte tu_registro 20 5
After registration the office returns the act or denuncia; if registration was
on the request alone, the photocopy of the request with the c. 3 notes. -/
inductive Restituzione | atto | fotocopiaRichiesta
  deriving DecidableEq, Repr

def cosaRestituire (soloRichiesta : Bool) : Restituzione :=
  if soloRichiesta then .fotocopiaRichiesta else .atto

/-! @nonnormativo tu_registro 20 6 the Agenzia director may set (also telematic) arrangements for registration -/

/-- @fonte tu_registro 20 7
«Le richieste di registrazione sono conservate, previa apposizione del numero
e della data di registrazione.» -/
def conservabile (numeroApposto dataApposta : Bool) : Bool := numeroApposto && dataApposta

end LeanLeggi.Codice.Registro
