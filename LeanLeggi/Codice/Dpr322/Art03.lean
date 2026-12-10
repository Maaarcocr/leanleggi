import LeanLeggi.Codice.Dpr322.Art01_02
/-!
# D.P.R. 322/1998, art. 3: channels, intermediaries, transmission terms,
proof and keeping of returns

@nonnormativo dpr_322_1998 3 11 delegation: technical modalities by provvedimento of the Agency director; bank and Poste reception service by conventions approved by provvedimento
-/
namespace LeanLeggi.Codice.Dpr322
open LeanLeggi.Codice

/-! ## Art. 3 — Modalità di presentazione -/

/-- @fonte dpr_322_1998 3 1
«Le dichiarazioni sono presentate all'Agenzia delle entrate in via
telematica ovvero per il tramite di una banca convenzionata o di un ufficio
della Poste italiane S.p.a. secondo le disposizioni di cui ai commi
successivi.» (Mailing from abroad is the c. 5 exception.) -/
def canaleOrdinario : Canale → Bool
  | .raccomandataEstero => false
  | _ => true

/-- Facts that decide the telematic obligation of c. 2. -/
structure FattiSoggetto where
  /-- required to file the VAT return for the period -/
  tenutoDichiarazioneIva : Bool := false
  /-- required to file the withholding agents' return (art. 4) -/
  tenutoDichiarazioneSostituti : Bool := false
  /-- «soggetti di cui all'articolo 87, comma 1, lettere a) e b)» TUIR, i.e.
  companies and commercial entities subject to IRES (see `Anomalie`) -/
  societaOEnteCommercialeIres : Bool := false
  /-- required to file the IRAP return -/
  tenutoIrap : Bool := false
  /-- required to file the studi di settore / parameters (now ISA) data -/
  tenutoComunicazioneStudi : Bool := false
  deriving Repr

/-- @fonte dpr_322_1998 3 2
The returns of this decree, «compresa quella unificata», are filed
telematically, directly or through intermediaries, by those required to file
the VAT return, the withholding return, the companies and entities of art. 87
c. 1 a)–b) TUIR, IRAP filers and those who communicate the studi di settore
data. -/
def obbligatoTelematico (f : FattiSoggetto) : Bool :=
  f.tenutoDichiarazioneIva || f.tenutoDichiarazioneSostituti || f.societaOEnteCommercialeIres ||
    f.tenutoIrap || f.tenutoComunicazioneStudi

/-- Telematic services. -/
inductive Servizio
  | entratel
  | internet
  /-- through an intermediary of c. 3 (or a group member, c. 2-bis) -/
  | incaricato
  deriving DecidableEq, Repr

/-- @fonte dpr_322_1998 3 2
Obliged filers transmit «avvalendosi del servizio telematico Entratel»
(directly) or through an intermediary; withholding agents with «un numero di
soggetti non superiore a venti» use «il servizio telematico Internet ovvero
… un incaricato». Services available for a given return. -/
def serviziObbligati (t : TipoDichiarazione) (percipienti : Nat) : List Servizio :=
  if t == .sostituti && percipienti ≤ 20 then [.internet, .incaricato] else [.entratel, .incaricato]

/-- @fonte dpr_322_1998 3 2
«il collegamento telematico con l'Agenzia delle entrate e' gratuito per gli
utenti»: the cost of the connection. -/
def costoCollegamento : Euro := 0

/-- @fonte dpr_322_1998 3 2-bis
In groups where at least one company or entity is an obliged filer, the
returns of group members «puo' essere effettuata da uno o piu' soggetti dello
stesso gruppo avvalendosi del servizio telematico Entratel»; the group is the
parent and the companies it controls as defined by art. 43-ter c. 4 DPR
602/1973 (now TU versamenti art. 86 c. 4: membership is an input here). -/
def trasmissioneInGruppoAmmessa (trasmittenteNelGruppo dichiaranteNelGruppo gruppoConObbligato : Bool)
    (s : Servizio) : Bool :=
  trasmittenteNelGruppo && dichiaranteNelGruppo && gruppoConObbligato && s == .entratel

/-- @fonte dpr_322_1998 3 2-ter
Subjects not obliged under cc. 2 and 2-bis «possono presentare le
dichiarazioni in via telematica direttamente avvalendosi del servizio
telematico Internet ovvero tramite un incaricato». Services open to them. -/
def serviziFacoltativi (f : FattiSoggetto) : List Servizio :=
  if obbligatoTelematico f then [] else [.internet, .incaricato]

/-- Professional registers of c. 3 a). -/
inductive Albo
  | dottoriCommercialisti | ragionieri | peritiCommerciali | consulentiLavoro | altro
  deriving DecidableEq, Repr

/-- Qualifications of c. 3 b). -/
inductive Titolo
  | laureaGiurisprudenza | laureaEconomiaCommercio | laureaEquipollente | diplomaRagioneria | altro
  deriving DecidableEq, Repr

/-- Facts about a would-be intermediary. -/
structure FattiIncaricato where
  albo : Option Albo := none
  /-- registered at 30 Sep 1993 in the CCIAA rolls of periti ed esperti,
  sub-category tributi -/
  ruoloPeritiAl30Settembre1993 : Bool := false
  titolo : Titolo := .altro
  /-- trade association of employers of art. 32 c. 1 a)–c) D.Lgs. 241/1997 -/
  associazioneArt32 : Bool := false
  /-- association of members of ethnic-linguistic minorities -/
  associazioneMinoranze : Bool := false
  /-- centro di assistenza fiscale (for businesses or for employees and pensioners) -/
  caf : Bool := false
  /-- identified by decree of the Minister of economy and finance -/
  individuatoDM : Bool := false
  deriving Repr

/-- @fonte dpr_322_1998 3 3 a
«gli iscritti negli albi dei dottori commercialisti, dei ragionieri e dei
periti commerciali e dei consulenti del lavoro». -/
def incaricatoA (f : FattiIncaricato) : Bool :=
  match f.albo with
  | some .altro | none => false
  | some _ => true

/-- @fonte dpr_322_1998 3 3 b
«i soggetti iscritti alla data del 30 settembre 1993 nei ruoli di periti ed
esperti … per la sub-categoria tributi, in possesso di diploma di laurea in
giurisprudenza o in economia e commercio o equipollenti o diploma di
ragioneria». -/
def incaricatoB (f : FattiIncaricato) : Bool :=
  f.ruoloPeritiAl30Settembre1993 && f.titolo != .altro

/-- @fonte dpr_322_1998 3 3 c
The employers' associations «indicate nell'articolo 32, comma 1, lettere a),
b) e c), del decreto legislativo 9 luglio 1997, n. 241, nonche' quelle che
associano soggetti appartenenti a minoranze etnico-linguistiche». -/
def incaricatoC (f : FattiIncaricato) : Bool := f.associazioneArt32 || f.associazioneMinoranze

/-- @fonte dpr_322_1998 3 3 d
«i centri di assistenza fiscale per le imprese e per i lavoratori dipendenti
e pensionati». -/
def incaricatoD (f : FattiIncaricato) : Bool := f.caf

/-- @fonte dpr_322_1998 3 3 e
«gli altri incaricati individuati con decreto del Ministro dell'economia e
delle finanze». -/
def incaricatoE (f : FattiIncaricato) : Bool := f.individuatoDM

/-- The lettere of c. 3. -/
inductive LetteraIncaricato | a | b | c | d | e
  deriving DecidableEq, Repr

/-- @fonte dpr_322_1998 3 3
«Ai soli fini della presentazione delle dichiarazioni in via telematica
mediante il servizio telematico Entratel si considerano soggetti incaricati
della trasmissione»: the lettere the subject falls under. -/
def lettereIncaricato (f : FattiIncaricato) : List LetteraIncaricato :=
  [(incaricatoA f, LetteraIncaricato.a), (incaricatoB f, .b), (incaricatoC f, .c), (incaricatoD f, .d),
    (incaricatoE f, .e)].filterMap fun (p, l) => if p then some l else none

/-- @fonte dpr_322_1998 3 3
A subject is an intermediary of c. 3 when it falls under some lettera. -/
def incaricato (f : FattiIncaricato) : Bool := !(lettereIncaricato f).isEmpty

/-- @fonte dpr_322_1998 3 3-bis
Intermediaries of c. 3 «incaricati della predisposizione delle dichiarazioni
… sono obbligati alla trasmissione in via telematica delle stesse». -/
def obbligoTrasmissioneIncaricato (f : FattiIncaricato) (haPredisposto : Bool) : Bool :=
  incaricato f && haPredisposto

/-- Facts on an intermediary's authorisation. -/
structure FattiAbilitazione where
  irregolaritaGravi : Bool := false
  irregolaritaRipetute : Bool := false
  /-- suspension imposed by the professional order -/
  sospensioneOrdine : Bool := false
  /-- revocation of the CAF authorisation -/
  revocaAutorizzazioneCaf : Bool := false
  /-- returns or communications covered by a cumulative commitment (c.
  6-bis) whose transmission was omitted -/
  omissioniConImpegnoCumulativo : Nat := 0
  deriving Repr

/-- @fonte dpr_322_1998 3 4
«Si considera grave irregolarita' l'omissione ripetuta della trasmissione di
dichiarazioni o di comunicazioni per le quali i soggetti … hanno rilasciato
l'impegno cumulativo»: more than one omission. -/
def graveIrregolarita (f : FattiAbilitazione) : Bool :=
  f.irregolaritaGravi || f.omissioniConImpegnoCumulativo ≥ 2

/-- @fonte dpr_322_1998 3 4
The subjects of cc. 2, 2-bis and 3 are authorised by the Agency;
«L'abilitazione e' revocata quando … vengono commesse gravi o ripetute
irregolarita', ovvero in presenza di provvedimenti di sospensione irrogati
dall'ordine di appartenenza del professionista o in caso di revoca
dell'autorizzazione all'esercizio dell'attivita' da parte dei centri di
assistenza fiscale». -/
def abilitazioneRevocata (f : FattiAbilitazione) : Bool :=
  graveIrregolarita f || f.irregolaritaRipetute || f.sospensioneOrdine || f.revocaAutorizzazioneCaf

/-- @fonte dpr_322_1998 3 5
Except for the subjects obliged to telematic filing (c. 2), the return may be
filed «anche mediante spedizione effettuata dall'estero, utilizzando il mezzo
della raccomandata o altro equivalente dal quale risulti con certezza la data
di spedizione ovvero avvalendosi del servizio telematico Internet». -/
def spedizioneDallEsteroAmmessa (obbligato : Bool) (dataSpedizioneCerta viaInternet : Bool) : Bool :=
  !obbligato && (dataSpedizioneCerta || viaInternet)

/-- @fonte dpr_322_1998 3 6
«Le banche e gli uffici postali rilasciano, anche se non richiesta, ricevuta
di presentazione della dichiarazione.» -/
def ricevutaDovuta (c : Canale) : Bool := c == .bancaConvenzionata || c == .ufficioPostale

/-- @fonte dpr_322_1998 3 6
Intermediaries give the commitment to transmit «contestualmente alla
ricezione della stessa o dell'assunzione dell'incarico», and «entro trenta
giorni dal termine previsto per la presentazione in via telematica, la
dichiarazione trasmessa … e copia della comunicazione dell'Agenzia delle
entrate di ricezione». Deadlines (commitment, copy of the return sent). -/
def terminiIncaricato (ricezioneOIncarico termineTelematico : Data) : Data × Data :=
  (ricezioneOIncarico, termineTelematico.piuGiorni 30)

theorem copia_entro_30_novembre : (terminiIncaricato ⟨2027, 5, 10⟩ ⟨2027, 10, 31⟩).2 = ⟨2027, 11, 30⟩ := by
  decide

/-- @fonte dpr_322_1998 3 6-bis
A cumulative commitment for several returns «si intende conferito per la
durata indicata nell'impegno stesso o nel mandato professionale e, comunque,
fino al 31 dicembre del terzo anno successivo a quello in cui e' stato
rilasciato, salva revoca espressa». Read here as: the indicated duration,
capped at 31 December of the third year after issue. -/
def scadenzaImpegnoCumulativo (rilascio : Data) (durataIndicata : Option Data) : Data :=
  let limite := fineAnno (rilascio.anno + 3)
  match durataIndicata with
  | some d => if d.leB limite then d else limite
  | none => limite

/-- @fonte dpr_322_1998 3 6-bis
The commitment covers a return on `oggi` unless revoked or expired. -/
def impegnoCumulativoVigente (rilascio oggi : Data) (durataIndicata : Option Data) (revocato : Bool) : Bool :=
  !revocato && rilascio.leB oggi && entro oggi (scadenzaImpegnoCumulativo rilascio durataIndicata)

/-- @fonte dpr_322_1998 3 6-bis
The cumulative commitment may sit in the signed professional engagement «se
sono ivi indicate le dichiarazioni e le comunicazioni» to transmit. -/
def impegnoNelMandatoValido (dichiarazioniIndicate : List TipoDichiarazione) : Bool :=
  !dichiarazioniIndicate.isEmpty

theorem impegno_tre_anni :
    scadenzaImpegnoCumulativo ⟨2027, 3, 1⟩ none = ⟨2030, 12, 31⟩ ∧
    scadenzaImpegnoCumulativo ⟨2027, 3, 1⟩ (some ⟨2028, 12, 31⟩) = ⟨2028, 12, 31⟩ := by decide

/-- @fonte dpr_322_1998 3 7
Banks and Poste transmit «entro quattro mesi dalla data di scadenza del
termine di presentazione ovvero, per le dichiarazioni presentate oltre tale
termine, entro quattro mesi dalla data di presentazione», unless the
conventions of c. 11 provide otherwise (input). -/
def termineTrasmissioneBanchePoste (scadenza consegna : Data) (termineConvenzione : Option Data) : Data :=
  termineConvenzione.getD (if consegna.leB scadenza then scadenza.piuMesi 4 else consegna.piuMesi 4)

/-- @fonte dpr_322_1998 3 7-bis
The subjects of cc. 2, 2-bis, 2-ter and 3 file telematically the returns «per
le quali non e' previsto un apposito termine entro un mese dalla scadenza del
termine previsto per la presentazione alle banche e agli uffici postali». -/
def termineTelematicoResiduale (termineBanchePoste : Data) : Data := termineBanchePoste.piuMesi 1

/-- @fonte dpr_322_1998 3 7-ter
Returns handed to intermediaries after the telematic deadline «sono
trasmesse entro un mese dalla data contenuta nell'impegno alla trasmissione». -/
def termineTrasmissioneTardiva (dataImpegno : Data) : Data := dataImpegno.piuMesi 1

/-- What happened to a return. -/
inductive Evento
  | consegnaBancaPosta (d : Data)
  | trasmissioneTelematica (d : Data)
  /-- handed to an intermediary (not yet transmitted) -/
  | consegnaIncaricato (d : Data)
  deriving DecidableEq, Repr

/-- @fonte dpr_322_1998 3 8
«La dichiarazione si considera presentata nel giorno in cui e' consegnata dal
contribuente alla banca o all'ufficio postale ovvero e' trasmessa all'Agenzia
delle entrate mediante procedure telematiche direttamente o tramite uno dei
soggetti di cui ai commi 2-bis e 3.» Handing it to an intermediary is not
filing. -/
def dataPresentazione : Evento → Option Data
  | .consegnaBancaPosta d => some d
  | .trasmissioneTelematica d => some d
  | .consegnaIncaricato _ => none

/-- @fonte dpr_322_1998 3 9
Telematic filers keep, «per il periodo previsto dall'articolo 43 del decreto
del Presidente della Repubblica 29 settembre 1973, n. 600» (now TU
adempimenti art. 293; the end of that period is an input), the signed return
on the approved model and the intermediary's documents; the administration
may ask to see them. -/
def obbligoConservazioneDichiarante (telematica : Bool) (oggi fineTermineAccertamento : Data) : Bool :=
  telematica && entro oggi fineTermineAccertamento

/-- @fonte dpr_322_1998 3 9-bis
Intermediaries keep copies of the transmitted returns, «anche su supporti
informatici», for the same period. -/
def obbligoConservazioneIncaricato (oggi fineTermineAccertamento : Data) : Bool :=
  entro oggi fineTermineAccertamento

/-- Proof of filing (c. 10). -/
inductive Prova
  | comunicazioneAgenzia | ricevutaBanca | ricevutaPosta | ricevutaRaccomandata
  deriving DecidableEq, Repr

/-- @fonte dpr_322_1998 3 10
«La prova della presentazione della dichiarazione e' data dalla
comunicazione dell'Agenzia delle entrate attestante l'avvenuto ricevimento
… ovvero dalla ricevuta della banca, dell'ufficio postale o dalla ricevuta di
invio della raccomandata di cui al comma 5.» -/
def provaPresentazione : Canale → Prova
  | .telematicoDiretto | .telematicoIncaricato => .comunicazioneAgenzia
  | .bancaConvenzionata => .ricevutaBanca
  | .ufficioPostale => .ricevutaPosta
  | .raccomandataEstero => .ricevutaRaccomandata

/-- @fonte dpr_322_1998 3 12
«Le disposizioni del presente articolo si applicano anche alla presentazione
delle dichiarazioni riguardanti imposte sostitutive delle imposte sui
redditi.» Returns governed by art. 3. -/
def ambitoArt3 : TipoDichiarazione → Bool
  | .redditi | .irap | .sostituti | .iva | .sostitutive => true

/-- @fonte dpr_322_1998 3 13
Art. 12-bis c. 1 DPR 600/1973 (now TU adempimenti art. 61 c. 1) applies to
intermediaries: they may process return data «per le sole finalita' di
prestazione del servizio e per il tempo a cio' necessario», with the
measures of the conventions and provvedimenti of c. 11. -/
def trattamentoDatiIncaricato (finalitaServizio entroTempoNecessario misureConvenzioniC11 : Bool) : Bool :=
  finalitaServizio && entroTempoNecessario && misureConvenzioniC11

end LeanLeggi.Codice.Dpr322
