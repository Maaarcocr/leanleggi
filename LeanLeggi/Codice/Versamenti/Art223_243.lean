import LeanLeggi.Codice.Versamenti.Art209_222
/-!
# TU versamenti e riscossione: artt. 223–243
(dati personali, accesso ai dati, adempimenti dell'agente, ufficiali della
riscossione, disposizioni finali)

@nonnormativo tu_versamenti 224 3 pure delegation to a MEF non-regulatory decree (Garante heard) of the cases, limits and methods of cc. 1–2
@nonnormativo tu_versamenti 226 2 financial invariance clause
@nonnormativo tu_versamenti 227 2 pure delegation to a measure of the Agenzia's director of special methods of keeping the rolls
@nonnormativo tu_versamenti 234 4 directive to the drafter of the c. 1 measure (account for technological progress), no rule for taxpayers or agent
@nonnormativo tu_versamenti 239 1 list of repealed interpretive provisions
@nonnormativo tu_versamenti 240 1 list of provisions that remain repealed
@nonnormativo tu_versamenti 241 1 list of repealed provisions
-/
namespace LeanLeggi.Codice.Versamenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 223 — Trattamento di dati personali -/

inductive BaseGiuridica223
  /-- task in the public interest or exercise of official authority (art. 2-ter c. 1-bis privacy code) -/
  | compitoPubblicoInteresse
  /-- «motivo di interesse pubblico rilevante» (art. 9 par. 2 g) GDPR, art. 2-sexies c. 2 i)) -/
  | interessePubblicoRilevante
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 223 1
The national agent's activity for its institutional functions «costituisce
adempimento di un compito svolto nel pubblico interesse o per l'esercizio di
pubblici poteri». -/
def compitoPubblico223 (attivitaIstituzionaleAgente : Bool) : Option BaseGiuridica223 :=
  if attivitaIstituzionaleAgente then some .compitoPubblicoInteresse else none

/-- @fonte tu_versamenti 223 2
It also «costituisce … «motivo di interesse pubblico rilevante»». -/
def interesseRilevante223 (attivitaIstituzionaleAgente : Bool) : Option BaseGiuridica223 :=
  if attivitaIstituzionaleAgente then some .interessePubblicoRilevante else none

/-- @fonte tu_versamenti 223 3
Processing is allowed «nei limiti di quanto stabilito dall'articolo 2-ter»
of d.lgs. 196/2003. @fonte tu_versamenti 223 4 For special categories (art.
9 par. 1 GDPR) or criminal data (art. 10) within artt. 2-sexies and 2-octies. -/
def trattamentoLecito223 (entroLimiti2ter categoriaParticolareOGiudiziaria entroLimiti2sexies2octies : Bool) : Bool :=
  entroLimiti2ter && (!categoriaParticolareOGiudiziaria || entroLimiti2sexies2octies)

/-! ## Art. 224 — Accesso ai dati -/

/-- @fonte tu_versamenti 224 1
«Ai soli fini della riscossione mediante ruolo», the agent may access «gratuitamente
e anche in via telematica» all relevant data, also held by public offices,
view and copy acts on the assets of debtors and co-obliged, and obtain
certificates in carta libera. Returns (allowed, fee). -/
def accessoDati224 (finiRiscossioneRuolo datoRilevante : Bool) : Bool × Euro :=
  (finiRiscossioneRuolo && datoRilevante, 0)

/-- @fonte tu_versamenti 224 2
It may also access and use the information in the MEF information system and
in other creditors' systems, «salve le esigenze di riservatezza e segreto
opponibili in base a disposizioni di legge o di regolamento». -/
def accessoSistemiInformativi224 (finiRiscossioneRuolo segretoOpponibile : Bool) : Bool :=
  finiRiscossioneRuolo && !segretoOpponibile

/-- @fonte tu_versamenti 224 4
The agent may process the data «nel rispetto delle indicazioni fornite agli
interessati nell'informativa» published on its website. -/
def trattamento224 (conformeInformativaPubblicata : Bool) : Bool := conformeInformativaPubblicata

/-- @fonte tu_versamenti 224 5
For the same purposes, agent employees «previa autorizzazione rilasciata dai
rispettivi direttori regionali» may process the data held by the Agenzia
under art. 7 c. 6 TU adempimenti. -/
def trattamentoArchivioRapporti224 (autorizzazioneDirettoreRegionale selezionatoDaAgenzia : Bool) : Bool :=
  autorizzazioneDirettoreRegionale && selezionatoDaAgenzia

/-- @fonte tu_versamenti 224 6
«In caso di morosita' nel pagamento di importi da riscuotere mediante ruolo
complessivamente superiori a 25.000 euro», with the regional directors'
authorization, the agent may use the powers of art. 161 TU adempimenti to
obtain documents on the debtor's credits towards third parties. -/
def poteriArt161Esercitabili224 (morosita : Euro) (autorizzazione : Bool) : Bool :=
  morosita > euroInteri 25000 && autorizzazione

/-- @fonte tu_versamenti 224 7
For the purposes of c. 5 the agent may also access all other relevant data
on request, also online, to the public or private holders, view and copy
acts and obtain certificates in carta libera. -/
def accessoAltriDati224 (richiestaPresentata datoRilevante : Bool) : Bool := richiestaPresentata && datoRilevante

/-- @fonte tu_versamenti 224 8
For cc. 5 and 7 the Agenzia «individua in modo selettivo i dipendenti» who
may use and access the data. -/
def dipendenteAbilitato224 (selezionatoDaAgenzia : Bool) : Bool := selezionatoDaAgenzia

/-- @fonte tu_versamenti 224 9
«A decorrere dal 1° gennaio 2017», AdER may access and use the data of this
article for its institutional tasks. -/
def accessoAder224 (oggi : DataCivile) : Bool := oggi.num ≥ (DataCivile.mk 2017 1 1).num

/-! ## Art. 225 — Segreto d'ufficio -/

/-- @fonte tu_versamenti 225 1
All information held by the agent because of the national collection
service «sono coperti da segreto d'ufficio». -/
def segretoUfficio225 (acquisitaPerServizioRiscossione : Bool) : Bool := acquisitaPerServizioRiscossione

/-- @fonte tu_versamenti 225 2
Third parties used by the agent are bound to official secrecy and are data
processors. Returns (bound to secrecy, data processor). -/
def obblighiTerzi225 (terzoDiCuiSiAvvaleAgente : Bool) : Bool × Bool :=
  (terzoDiCuiSiAvvaleAgente, terzoDiCuiSiAvvaleAgente)

/-! ## Art. 226 — Adempimenti dell'agente -/

/-- @fonte tu_versamenti 226 1 a
From 1 January 2025 AdER attempts to serve the cartella (art. 102 or art. 26
d.l. 76/2020) «non oltre il nono mese successivo a quello di affidamento del
carico», or the longer term from rules on exceptional events. -/
def termineNotificaCartella226 (affidamento : DataCivile) (proroga : Option Giorno) : Giorno :=
  max (fineMeseSuccessivo affidamento 9) (proroga.getD (fineMeseSuccessivo affidamento 9))

/-- @fonte tu_versamenti 226 1 a -/
def tentativoTempestivo226 (affidamento : DataCivile) (proroga : Option Giorno) (tentativo : Giorno) : Bool :=
  tentativo ≤ termineNotificaCartella226 affidamento proroga

/-- @fonte tu_versamenti 226 1 b
Attempt to serve acts interrupting limitation, by the methods of a) —
i.e. before the limitation period runs out. -/
def interruzionePrescrizione226 (scadenzaPrescrizione tentativo : Giorno) : Bool := tentativo ≤ scadenzaPrescrizione

/-- @fonte tu_versamenti 226 1 c
Coercive recovery managed «conformemente a quanto pianificato annualmente ai
sensi dell'articolo 210». -/
def recuperoConforme226 (conformePianificazione : Bool) : Bool := conformePianificazione

/-- @fonte tu_versamenti 226 1 d
Telematic transmission to the creditor, «entro la fine di ogni mese», of the
status of procedures per quota and of the previous month's collections. -/
def termineFlussi226 (mese : DataCivile) : Giorno := fineMeseSuccessivo mese 0

/-! ## Art. 227 — Conservazione degli atti -/

/-- @fonte tu_versamenti 227 1
«L'agente della riscossione deve conservare i ruoli e gli altri atti della
gestione fino alla data del discarico.» -/
def obbligoConservazione227 (discarico oggi : Giorno) : Bool := oggi ≤ discarico

/-! ## Art. 228 — Chiamata in causa -/

/-- @fonte tu_versamenti 228 1
In suits against it not exclusively about the regularity or validity of
enforcement acts, the agent «deve chiamare in causa l'ente creditore
interessato; in mancanza, risponde delle conseguenze della lite». Returns who
bears the consequences. -/
def responsabileLite228 (soloRegolaritaAttiEsecutivi chiamatoEnte : Bool) : Option Attore :=
  if !soloRegolaritaAttiEsecutivi && !chiamatoEnte then some .agenteRiscossione else none

/-! ## Art. 229 — Spese di giudizio -/

/-- @fonte tu_versamenti 229 1
The agent (and the regions and autonomous provinces) pay costs and fees
awarded «esclusivamente mediante l'accredito … sul conto corrente della
controparte ovvero del suo difensore distrattario»; the request goes by
registered mail or PEC with the bank details; no enforcement «se non decorsi
centoventi giorni dalla data di ricezione». -/
def esecuzioneSpeseAmmessa229 (ricezioneRichiesta oggi : Giorno) (estremiContoForniti : Bool) : Bool :=
  estremiContoForniti && decorso ricezioneRichiesta 120 oggi

/-- @fonte tu_versamenti 229 2
Comma 1 applies to judgments «emesse a decorrere dal 21 dicembre 2021». -/
def ambito229 (pronuncia : DataCivile) : Bool := pronuncia.num ≥ (DataCivile.mk 2021 12 21).num

/-! ## Art. 230 — Sabato festivo -/

/-- @fonte tu_versamenti 230 1
«Ai fini dello svolgimento del servizio nazionale della riscossione, la
giornata di sabato e' considerata festiva a tutti gli effetti di legge.»
`festivoCivile` = Sundays and public holidays. -/
def festivoRiscossione (festivoCivile : Giorno → Bool) (g : Giorno) : Bool :=
  giornoSettimana g == 5 || festivoCivile g

theorem sabato12dicembre2026 : festivoRiscossione (fun _ => false) (DataCivile.mk 2026 12 12).num = true := by decide

/-! ## Art. 231 — Rappresentanza -/

/-- @fonte tu_versamenti 231 1
The legal representative «puo' delegare uno o piu' dipendenti» to represent
it before the giudice dell'esecuzione. -/
def delegaAmmessa231 (dipendente : Bool) : Bool := dipendente

inductive Procedimento231
  /-- a) late claim under art. 208 CCII -/
  | dichiarazioneTardiva
  /-- b) art. 499 c.p.c. -/
  | ricorso499
  /-- c) art. 543 c. 2 n. 4 c.p.c. summons -/
  | citazione543
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 231 2
Delegated employees may stand in court personally, «salvo che non debba
procedersi all'istruzione della causa», in proceedings a)–c). -/
def difesaPersonale231 (p : Procedimento231) (delegato istruzione : Bool) : Bool :=
  delegato && !istruzione && p != .altro

/-! ## Artt. 232–235 — Ufficiali della riscossione e messi -/

/-- @fonte tu_versamenti 232 1
Ufficiali are appointed by the agent's legal representative, on the actual
needs of the service, among its employees with the requisites of the MEF
decree; qualifications obtained by 31 December 2024 remain. -/
def nominaValida232 (dipendente requisitiDecreto : Bool) (abilitazione : Option DataCivile) : Bool :=
  (match abilitazione with
   | some d => d.num ≤ (DataCivile.mk 2024 12 31).num
   | none => false)
  || (dipendente && requisitiDecreto)

/-- @fonte tu_versamenti 232 2
They are authorized by the prefect of the agent's seat, who stamps the
appointment «sempreche' non vi siano le condizioni ostative di cui
all'articolo 11» TULPS; revocable at any time. -/
def autorizzato232 (vistoPrefetto condizioniOstative revocato : Bool) : Bool :=
  vistoPrefetto && !condizioniOstative && !revocato

/-- @fonte tu_versamenti 233 1
The ufficiale works nationwide, as an employee under the agent's
supervision, and «non puo' farsi rappresentare ne' sostituire». -/
def attoUfficialeValido233 (compiutoPersonalmente : Bool) : Bool := compiutoPersonalmente

/-- @fonte tu_versamenti 234 1
The ufficiale records all acts and reports chronologically, numbered, in a
register on the Agenzia's model, kept as the ufficiale giudiziario's. -/
def registroConforme234 (numerazioneProgressiva modelloAgenzia : Bool) : Bool :=
  numerazioneProgressiva && modelloAgenzia

/-- @fonte tu_versamenti 234 2
Pages are numbered before use; the register «e' vidimato non oltre il 15
gennaio di ogni anno»; exhausted registers and those of ceased officers are
delivered to the Agenzia «entro dieci giorni». -/
def vidimazioneTempestiva234 (anno : Int) (vidimazione : Giorno) : Bool :=
  vidimazione ≤ (DataCivile.mk anno 1 15).num

/-- @fonte tu_versamenti 234 2 -/
def obbligoConsegnaRegistri234 : Obbligo :=
  { obbligato := .agenteRiscossione, destinatario := some .agenziaEntrate, termineGiorni := some 10 }

/-- @fonte tu_versamenti 234 3
For every payment received the ufficiale issues a receipt from a counterfoil
book and tells the agent. -/
def quietanzaDovuta234 (pagamentoRicevuto : Bool) : Bool := pagamentoRicevuto

/-- @fonte tu_versamenti 235 1
The agent «puo' nominare uno o piu' messi notificatori» for serving cartelle
and avvisi with intimation. -/
def attoNotificabileDaMesso235 (cartellaOAvvisoIntimazione : Bool) : Bool := cartellaOAvvisoIntimazione

/-- @fonte tu_versamenti 235 2
The messo acts in the comuni named in the appointment and «non puo' farsi
rappresentare ne' sostituire». -/
def notificaMessoValida235 (comuneIndicato personalmente : Bool) : Bool := comuneIndicato && personalmente

/-! ## Artt. 236–237 -/

/-- @fonte tu_versamenti 236 1
The general principles of l. 337/1998 and of «presente titolo» are
fundamental economic-social reform rules limiting the primary legislative
power of special-statute regions and autonomous provinces. Returns whether a
regional law is within limits. @parziale the content of the «principi
generali» is not stated and is taken as an input. -/
def leggeRegionaleConforme236 (rispettaPrincipi : Bool) : Bool := rispettaPrincipi

/-- @fonte tu_versamenti 236 2
They apply to Sicily too, which regulates by its own law the collection
service of revenue by roll. -/
def leggeSicilianaConforme236 (rispettaPrincipi : Bool) : Bool := leggeRegionaleConforme236 rispettaPrincipi

/-- @fonte tu_versamenti 237 1
A committee for guidance, control and evaluation of art. 3 c. 134 l.
662/1996 is set up at the MEF. @fonte tu_versamenti 237 2 Appointed by the
MEF with the Labour Minister; the MEF Minister chairs it. Returns the chair. -/
def presidenteComitato237 : Attore := .mef

/-- @fonte tu_versamenti 237 3
The committee proposes simplifications of income-tax and VAT return duties
and modernization of return processing. @parziale advisory function only. -/
def ambitoProposte237 (dichiarazioneRedditiOIva : Bool) : Bool := dichiarazioneRedditiOIva

/-! ## Art. 238 — Interpretazione autentica -/

/-- @fonte tu_versamenti 238 1 a
Art. 3 c. 1 first period: compensation may also take place «tra debiti e
crediti, compresi quelli di cui all'articolo 121 del decreto-legge 19 maggio
2020, n. 34, … nei confronti di enti impositori diversi». -/
def compensazioneAmmessa238a (rispettaDisposizioniVigenti _entiImpositoriDiversi : Bool) : Bool :=
  rispettaDisposizioniVigenti

/-- @fonte tu_versamenti 238 1 b
Default interest of art. 28 on complementary indirect taxes runs from the
day the principal tax is due; if the missing data were not the taxpayer's
fault, from the day of its liquidation. -/
def decorrenzaInteressi238b (dovutoPrincipale liquidazioneComplementare : Giorno) (imputabileContribuente : Bool) : Giorno :=
  if imputabileContribuente then dovutoPrincipale else liquidazioneComplementare

/-- @fonte tu_versamenti 238 1 c
For the withholding of art. 43 c. 2, sums paid by AGEA, the other paying
agencies (d.lgs. 165/1999) and the casse di conguaglio for agriculture «non
si considerano contributi». -/
def contributoPerRitenuta238c (erogatoreAgeaOrganismoPagatoreOCassa : Bool) : Bool := !erogatoreAgeaOrganismoPagatoreOCassa

/-- @fonte tu_versamenti 238 1 d
Art. 48 c. 3: Italian banks and Italian branches of foreign banks «non devono
operare alcuna ritenuta» on interest they earn on deposits with foreign banks
or foreign branches of Italian banks. -/
def ritenuta238d (percettoreBancaItaliana depositoPressoBancaEstera : Bool) : Bool :=
  !(percettoreBancaItaliana && depositoPressoBancaEstera)

/-- @fonte tu_versamenti 238 1 e
Art. 48 c. 5 third period: the final withholding on bond interest and
current accounts «si applica anche nei confronti dei soggetti esclusi
dall'imposta sul reddito delle persone giuridiche». -/
def ritenuta238e (interessiObbligazioniOContiCorrenti _esclusoIres : Bool) : Bool :=
  interessiObbligazioniOContiCorrenti

/-- @fonte tu_versamenti 238 1 f
Art. 91 cc. 1 and 4: rolls, even non-tax, are formed and made enforceable
«anche mediante la validazione dei dati in essi contenuti, eseguita, anche in
via centralizzata, dal sistema informativo dell'amministrazione creditrice». -/
def ruoloEsecutivo238f (sottoscrizione validazioneSistemaInformativo : Bool) : Bool :=
  sottoscrizione || validazioneSistemaInformativo

/-- @fonte tu_versamenti 238 1 g
Art. 187: until the c. 6 decree, the fermo may be executed «dal
concessionario sui veicoli a motore» under d.m. 503/1998. -/
def regimeFermo238g (decretoArt187c6Adottato veicoloAMotore : Bool) : Bool :=
  decretoArt187c6Adottato || veicoloAMotore

/-! ## Art. 242 — Coordinamento -/

/-- Acts that stand for the roll under art. 242. -/
inductive AttoEquiparato242
  /-- art. 30 d.l. 78/2010 (INPS enforceable notices) -/
  | avvisoInps
  /-- art. 9 cc. 3-bis–3-sexies d.l. 16/2012 (customs) -/
  | attoDogane
  /-- art. 1 c. 792 l. 160/2019 (local entities) -/
  | accertamentoEsecutivoEntiLocali
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 242 1
For those provisions, references in this TU to the roll and the cartella
«si intendono effettuati agli atti indicati dalle predette disposizioni» and
to sums entered in the roll, to the sums entrusted to the agent. -/
def rinvioRuolo242 (_a : AttoEquiparato242) (sommeAffidate : Euro) : Euro := sommeAffidate

/-! ## Art. 241 c. 2 — Rinvio alle disposizioni abrogate -/

/-- @fonte tu_versamenti 241 2
«Salvo che sia diversamente previsto dal presente testo unico e fuori dei
casi di abrogazione per incompatibilita', quando leggi, regolamenti, decreti,
o altre norme o provvedimenti, fanno riferimento a disposizioni espressamente
abrogate dal comma 1, il riferimento si intende alle corrispondenti
disposizioni del presente testo unico, come riportate da ciascun articolo.»
`corrispondente` = the TU provision that, per its article, reproduces the
repealed one (`none` if no article reports it). Returns the TU provision the
reference is read as, or `none` if the rule does not redirect it. -/
def rinvioDisposizioneAbrogata241 (abrogataEspressamenteDalComma1 diversamentePrevisto
    abrogazionePerIncompatibilita : Bool) (corrispondente : Option Rif) : Option Rif :=
  if abrogataEspressamenteDalComma1 && !diversamentePrevisto && !abrogazionePerIncompatibilita
  then corrispondente else none

/-! ## Art. 243 — Decorrenza -/

/-- @fonte tu_versamenti 243 1
«Le disposizioni del presente testo unico si applicano a decorrere dal 1°
gennaio 2027.» -/
def decorrenzaTU243 : DataCivile := ⟨2027, 1, 1⟩

/-- @fonte tu_versamenti 243 1 -/
def tuApplicabile243 (oggi : Giorno) : Bool := oggi ≥ decorrenzaTU243.num

end LeanLeggi.Codice.Versamenti.ParteB
