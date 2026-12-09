import LeanLeggi.Codice.GiustiziaTributaria.Art001_012
/-!
# TU giustizia tributaria (D.Lgs. 175/2024), artt. 45–59
Processo: giurisdizione, competenza, poteri del giudice, parti, difesa,
litisconsorzio, spese.
-/
namespace LeanLeggi.Codice.GiustiziaTributaria
open LeanLeggi.Codice

/-! ## Art. 45 — Organi -/

/-- @fonte tu_giustizia_trib 45 1
Tax jurisdiction is exercised by the first and second degree tax courts. -/
def organoGiurisdizione : Grado → Organo := .corte

/-- @fonte tu_giustizia_trib 45 2
The TU applies; the c.p.c. fills gaps «per quanto da esse non disposto e con
esse compatibili». -/
def applicaCPC (dispostoDalTU compatibile : Bool) : Bool := !dispostoDalTU && compatibile

/-! ## Art. 46 — Oggetto della giurisdizione -/

/-- Subject matter of a dispute. -/
inductive Materia
  | tributo                     -- any tax, also regional/provincial/municipal, surtaxes, additionals
  | sanzioniTributarie | interessiEAccessori
  | esecuzioneForzataDopoCartella  -- acts after the cartella / avviso art. 146 TU versamenti
  | catastoTerreni               -- intestazione, delimitazione, figura, estensione, classamento, riparto estimo
  | catastoUrbano                -- consistenza, classamento, rendita
  | pubblicitaEAffissioni
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 46 1
All disputes on taxes of any kind, surtaxes, sanctions, interest and
accessories; excluded only enforcement acts after service of the cartella
(or the art. 146 TU versamenti notice).
@fonte tu_giustizia_trib 46 2
Also cadastral disputes by individual holders and disputes on the municipal
advertising tax/charge and billposting fee. -/
def giurisdizioneTributaria : Materia → Bool
  | .tributo | .sanzioniTributarie | .interessiEAccessori => true
  | .catastoTerreni | .catastoUrbano | .pubblicitaEAffissioni => true
  | .esecuzioneForzataDopoCartella | .altro => false

/-- Incidental questions. -/
inductive Questione
  | querelaDiFalso | statoOCapacitaPersone | capacitaStareInGiudizio | altra
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 46 3
The tax judge decides incidentally every preliminary question, except forgery
complaints and status or capacity of persons other than capacity to sue. -/
def decideIncidenter : Questione → Bool
  | .querelaDiFalso | .statoOCapacitaPersone => false
  | .capacitaStareInGiudizio | .altra => true

/-! ## Art. 47 — Difetto di giurisdizione -/

/-- @fonte tu_giustizia_trib 47 1
Lack of jurisdiction is raised, also ex officio, at every stage and degree. -/
def difettoGiurisdizioneRilevabile (stato : Nat) : Bool := match stato with | _ => true

/-- @fonte tu_giustizia_trib 47 2
Preventive ruling on jurisdiction (art. 41 c. 1 c.p.c.) is admitted. -/
def regolamentoPreventivoGiurisdizioneAmmesso : Bool := true

/-! ## Art. 48 — Competenza per territorio -/

/-- The respondent party. -/
inductive Resistente
  | enteImpositore (sede : String)
  | agenteRiscossione (sede : String)
  | iscrittoAlboArt53 (sedeEnteLocale : String)
  | articolazioneAgenzia (sedeUfficioCompetente : String)
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 48 1
First degree: the court of the seat of the taxing body or collection agent;
for albo art. 53 concessionaires, the seat of the local taxing body; for
national Agency structures, the seat of the office competent on the matter.
Returns the place whose circoscrizione decides. -/
def luogoCompetenza : Resistente → String
  | .enteImpositore s | .agenteRiscossione s => s
  | .iscrittoAlboArt53 s => s
  | .articolazioneAgenzia s => s

/-- @fonte tu_giustizia_trib 48 2
Second degree courts hear appeals against first degree courts seated in
their circoscrizione. -/
def corteAppelloCompetente (regioneCortePrimo regioneCorteSecondo : String) : Bool :=
  regioneCortePrimo == regioneCorteSecondo

/-! ## Art. 49 / 57 c. 2 — Valore della lite e giudice monocratico -/

/-- Contents of a contested act for the value of the dispute. -/
structure AttoImpugnato where
  tributo : Euro
  interessi : Euro := 0
  sanzioni : Euro := 0
  /-- virtual tax from loss adjustments -/
  impostaVirtuale : Euro := 0
  soloSanzioni : Bool := false
  indeterminabile : Bool := false

/-- @fonte tu_giustizia_trib 57 2
«Per valore della lite si intende l'importo del tributo al netto degli
interessi e delle eventuali sanzioni …; in caso di controversie relative
esclusivamente alle irrogazioni di sanzioni, il valore e' costituito dalla
somma di queste.» -/
def valoreLite (a : AttoImpugnato) : Euro :=
  if a.soloSanzioni then a.sanzioni else a.tributo

/-- @fonte tu_giustizia_trib 57 2
«Per le controversie di valore fino a 3.000 euro le parti possono stare in
giudizio senza assistenza tecnica.» -/
def difesaPersonaleAmmessa (a : AttoImpugnato) : Bool :=
  !a.indeterminabile && decide (valoreLite a ≤ 300000)

/-- @fonte tu_giustizia_trib 49 2
Value as in art. 57 c. 2, «anche dell'imposta virtuale calcolata a seguito
delle rettifiche di perdita». -/
def valoreLiteMonocratico (a : AttoImpugnato) : Euro := valoreLite a + a.impostaVirtuale

/-- @fonte tu_giustizia_trib 49 1
First degree decides as a single judge disputes «di valore fino a 10.000
euro»; indeterminable value excluded. -/
def monocratico (a : AttoImpugnato) : Bool :=
  !a.indeterminabile && decide (valoreLiteMonocratico a ≤ 1000000)

theorem mono_esempio : monocratico { tributo := 900000, sanzioni := 500000 } = true := by decide
theorem mono_virtuale : monocratico { tributo := 900000, impostaVirtuale := 200000 } = false := by decide
theorem senza_difensore : difesaPersonaleAmmessa { tributo := 300000, interessi := 50000 } = true := by decide

/-- @fonte tu_giustizia_trib 49 3
Before the single judge the collegial rules apply «in quanto applicabili e
ove non derogate». -/
def regolaCollegialeApplicabile (applicabile derogata : Bool) : Bool := applicabile && !derogata

/-! ## Art. 50 — Incompetenza -/

/-- @fonte tu_giustizia_trib 50 1
Competence «e' inderogabile»: party agreement cannot change the court. -/
def corteCompetenteEffettiva (perLegge : String) (_accordoParti : Option String) : String := perLegge

/-- @fonte tu_giustizia_trib 50 2
Incompetence is raised, also ex officio, «soltanto nel grado al quale il vizio
si riferisce». -/
def incompetenzaRilevabile (gradoVizio gradoAttuale : Grado) : Bool := gradoVizio == gradoAttuale

/-- @fonte tu_giustizia_trib 50 4
The c.p.c. «regolamenti di competenza» do not apply. -/
def regolamentoCompetenzaAmmesso : Bool := false

/-- Outcome of a declaration of incompetence. -/
inductive EsitoIncompetenza
  | prosegueDavantiNuovaCorte | estinto
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 50 5
Resumption by a party within the term in the judgment or, failing it, six
months from communication; otherwise extinction. Months as indices. -/
def esitoRiassunzione (termineSentenzaMesi : Option Nat) (mesiDallaComunicazione : Option Nat) : EsitoIncompetenza :=
  match mesiDallaComunicazione with
  | none => .estinto
  | some m => if m ≤ termineSentenzaMesi.getD 6 then .prosegueDavantiNuovaCorte else .estinto

/-- @fonte tu_giustizia_trib 50 3
The judgment of incompetence makes both incompetence and the competence of
the indicated court uncontestable «se il processo viene riassunto a norma del
comma 5». -/
def competenzaIncontestabile (termineSentenzaMesi mesi : Option Nat) : Bool :=
  esitoRiassunzione termineSentenzaMesi mesi == .prosegueDavantiNuovaCorte

/-! ## Art. 51 — Astensione e ricusazione -/

/-- @fonte tu_giustizia_trib 51 2
Duty to abstain (and recusable) also in the case of art. 139 c. 2 D.P.R.
115/2002 and whenever the judge has or had self-employment or collaboration
relations with a party; plus the c.p.c. grounds (c. 1). -/
def obbligoAstensione (motiviCPC casoArt139DPR115 rapportiLavoroConParte : Bool) : Bool :=
  motiviCPC || casoArt139DPR115 || rapportiLavoroConParte

/-- @fonte tu_giustizia_trib 51 1
Abstention and recusal follow the c.p.c. «in quanto applicabili»; the c.p.c.
grounds are an input of `obbligoAstensione`. -/
def ricusabile (motiviCPC casoArt139DPR115 rapportiLavoroConParte : Bool) : Bool :=
  obbligoAstensione motiviCPC casoArt139DPR115 rapportiLavoroConParte

/-- @fonte tu_giustizia_trib 51 3
The recused judge's panel decides without him, completed by another member
of the court designated by its president. -/
def collegioRicusazione (collegio : List String) (ricusato sostituto : String) : List String :=
  (collegio.filter (· != ricusato)) ++ [sostituto]

/-! ## Art. 52 — Poteri istruttori -/

/-- @fonte tu_giustizia_trib 52 1
Access, data requests, information and clarifications as granted to tax
offices, «nei limiti dei fatti dedotti dalle parti». -/
def poteriIstruttoriAmmessi (fattoDedotto poterePrevistoLeggeImposta : Bool) : Bool :=
  fattoDedotto && poterePrevistoLeggeImposta

/-- @fonte tu_giustizia_trib 52 2
For particularly complex knowledge, reports from State technical bodies (incl.
Guardia di finanza) or expert advice; experts' fees capped by L. 319/1980 and
D.P.R. 115/2002 (input cap). -/
def compensoConsulente (richiesto massimoLegale : Euro) : Euro := min richiesto massimoLegale

/-- @fonte tu_giustizia_trib 52 2 -/
def relazioneTecnicaAmmessa (particolareComplessita : Bool) : Bool := particolareComplessita

/-- Means of proof. -/
inductive MezzoProva
  | giuramento | testimonianza | documento | altro
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 52 3
«Non e' ammesso il giuramento.» Witness evidence may be admitted ex officio
if necessary, in the written form of art. 257-bis c.p.c.; when the claim rests
on records proving until forgery complaint, only on facts other than those
attested by the official. -/
def provaAmmessa (m : MezzoProva) (necessaria attoFidefacente fattoAttestatoDalPU : Bool) : Bool :=
  match m with
  | .giuramento => false
  | .testimonianza => necessaria && !(attoFidefacente && fattoAttestatoDalPU)
  | _ => true

/-- @fonte tu_giustizia_trib 52 3
Witness form deposited online by counsel when the witness signs digitally
with a qualified, unexpired, unrevoked, unsuspended certificate. -/
def depositoModuloTestimoneValido (firmaDigitale certificatoValido : Bool) : Bool :=
  firmaDigitale && certificatoValido

/-- @fonte tu_giustizia_trib 52 4
An illegitimate regulation or general act relevant to the decision is not
applied, as to the object of the case. -/
def applicaAttoGenerale (illegittimo rilevante : Bool) : Bool := !(illegittimo && rilevante)

/-- State of the evidence of the claim. -/
inductive StatoProva
  | mancante | contraddittoria | insufficiente | sufficiente
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 52 5
The administration proves the contested violations; the judge annuls the act
if the proof «manca o e' contraddittoria o se e' comunque insufficiente». The
taxpayer must give the reasons for a refund request not following payment of
contested assessments. -/
def annullaAtto (p : StatoProva) : Bool := p != .sufficiente

/-- @fonte tu_giustizia_trib 52 5 -/
def oneriProvaRimborsoContribuente (conseguenteAPagamentoAccertamentoImpugnato : Bool) : Bool :=
  !conseguenteAPagamentoAccertamentoImpugnato

/-! ## Art. 53 — Errore sulla norma tributaria -/

/-- @fonte tu_giustizia_trib 53 1
Non-criminal sanctions are not applicable when the violation is justified by
«obiettive condizioni di incertezza sulla portata e sull'ambito di
applicazione» of the rule. -/
def sanzioneApplicabile (sanzionePenale incertezzaObiettiva : Bool) : Bool :=
  sanzionePenale || !incertezzaObiettiva

/-! ## Art. 54 — Organi di assistenza -/

/-- @fonte tu_giustizia_trib 54 1
Secretariat staff assist the court as the cancelliere under the c.p.c. -/
def ruoloSegreteria : String := "cancelliere"

/-- @fonte tu_giustizia_trib 54 2
Ufficiale giudiziario duties at hearings by auxiliary secretariat staff. -/
def ruoloAusiliari : String := "ufficiale giudiziario in udienza"

/-! ## Art. 55 — Le parti -/

/-- Kinds of parties. -/
inductive Parte
  | ricorrente
  | ufficioAgenzia (sedeAttribuzioni : String)  -- Entrate, Dogane e Monopoli
  | altroEnteImpositore
  | agenteRiscossione
  | iscrittoAlboArt53
  | enteLocale | regione
  deriving DecidableEq, Repr

/-- A public body is a respondent only if it issued the contested act or
failed to issue the requested one (see `parteNelProcesso`). -/
def parteResistenteLegittimata (haEmessoONonEmessoAtto : Bool) : Bool := haEmessoONonEmessoAtto

/-- @fonte tu_giustizia_trib 55 1
Parties: «oltre al ricorrente», the Agency office (Entrate, Dogane e
Monopoli), other taxing bodies, the collection agent and albo art. 53 subjects
«che hanno emesso l'atto impugnato o non hanno emesso l'atto richiesto»; when
the office is an Entrate structure with national or multi-regional
competence, the party is «l'ufficio al quale spettano le attribuzioni sul
rapporto controverso». `ufficioAttribuzioni` names that office when the act
comes from such a structure. -/
def parteNelProcesso (p : Parte) (haEmessoONonEmessoAtto : Bool)
    (ufficioAttribuzioni : Option String) : Bool :=
  match p with
  | .ricorrente => true
  | .ufficioAgenzia s =>
      match ufficioAttribuzioni with
      | some u => s == u
      | none => haEmessoONonEmessoAtto
  | .altroEnteImpositore | .agenteRiscossione | .iscrittoAlboArt53 | .enteLocale | .regione =>
      haEmessoONonEmessoAtto

/-! ## Art. 56 — Capacità di stare in giudizio -/

/-- Forms of a power of attorney. -/
inductive FormaProcura
  | attoPubblico | scritturaAutenticata | scritturaPrivataNonAutenticata | calceOMargine | orale
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 56 1
Private parties may act through a general or special attorney; a special
power to a spouse or relative/affine within the fourth degree, only for the
public hearing, may be a non-authenticated private writing. -/
def procuraValidaPrivato (f : FormaProcura) (r : Rapporto) (soloUdienzaPubblica : Bool) : Bool :=
  match f with
  | .scritturaPrivataNonAutenticata =>
      soloUdienzaPubblica && match r with
        | .coniuge => true
        | .parente g | .affine g => decide (g ≤ 4)
        | _ => false
  | .orale => false
  | _ => true

/-- How a public party stands in court. -/
inductive Rappresentante
  | direttamente | strutturaSovraordinata | dirigenteTributi | titolarePosizioneOrganizzativa
  | dirigentiUfficiFinanziari | funzionarioIndividuato | altro
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 56 2
Agency offices and the collection agent stand directly or through the
higher territorial structure; court registries directly for the contributo
unificato.
@fonte tu_giustizia_trib 56 3
Local bodies may stand directly and «anche» via the head of the tax office
or, without managers, the holder of the organisational position.
@fonte tu_giustizia_trib 56 4
Regions may stand directly and «anche» via managers of the financial and tax
offices or officials identified by the region. -/
def rappresentanzaValida (p : Parte) (r : Rappresentante) (enteSenzaDirigenti : Bool) : Bool :=
  match p, r with
  | .ufficioAgenzia _, .direttamente | .ufficioAgenzia _, .strutturaSovraordinata => true
  | .agenteRiscossione, .direttamente | .agenteRiscossione, .strutturaSovraordinata => true
  | .enteLocale, .direttamente | .regione, .direttamente => true
  | .enteLocale, .dirigenteTributi => !enteSenzaDirigenti
  | .enteLocale, .titolarePosizioneOrganizzativa => enteSenzaDirigenti
  | .regione, .dirigentiUfficiFinanziari | .regione, .funzionarioIndividuato => true
  | _, _ => false

/-! ## Art. 57 — Assistenza tecnica -/

/-- @fonte tu_giustizia_trib 57 1
Parties other than taxing bodies, collection agents and albo art. 53 subjects
«devono essere assistite in giudizio da un difensore abilitato» (save c. 2,
c. 10). -/
def obbligoDifensore (p : Parte) (a : AttoImpugnato) (abilitatoEssoStesso : Bool) : Bool :=
  match p with
  | .ricorrente => !difesaPersonaleAmmessa a && !abilitatoEssoStesso
  | _ => false

/-- Professional categories authorised to assist. -/
inductive Difensore
  | avvocato | commercialistaSezA | consulenteLavoro
  | exDipendenteAutorizzato           -- d) c. 12
  | peritoCCIAA1993 (laureaODiplomaRagioniere : Bool)  -- e)
  | funzionarioAssociazione1993       -- f)
  | dipendenteAssociazioneOImpresa (titolo : Bool) (controversiaPropriAssociatiOImpresa : Bool) -- g)
  | dipendenteCAF (titolo : Bool) (adempimentoAssistitoDalCAF : Bool) -- h)
  | ingegnere | architetto | geometra | peritoIndustriale | agronomo | agrotecnico | peritoAgrario
  | spedizioniereDoganale
  deriving DecidableEq, Repr

/-- Taxes on which e) may assist. -/
inductive TributoSpecifico
  | registro | successione | tributiLocali | iva | irpef | irap | ires | doganale | altro
  deriving DecidableEq, Repr

/-- What kind of dispute (for cc. 3 e), 5, 6). -/
structure Controversia where
  tributo : TributoSpecifico
  catastaleArt46c2 : Bool := false

/-- @fonte tu_giustizia_trib 57 3
Authorised, if enrolled in their registers or the c. 4 list: a) lawyers;
b) commercialisti sez. A; c) labour consultants; d) c. 12 persons;
e) 1993 CCIAA tax experts with a degree/diploma, only for registro,
successione, local taxes, IVA, IRPEF, IRAP, IRES; f) 1993 association
officials; g) employees of CNEL associations or companies, only for disputes
of members/the company, with title; h) CAF employees with title, only for
their clients' disputes on CAF-assisted compliance.
@fonte tu_giustizia_trib 57 5
For cadastral disputes (art. 46 c. 2 first period) also engineers,
architects, surveyors, industrial experts, agronomists, agrotechnicians,
agrarian experts.
@fonte tu_giustizia_trib 57 6
For customs duties also customs forwarders. -/
def abilitato (d : Difensore) (iscritto : Bool) (c : Controversia) : Bool :=
  iscritto && match d with
  | .avvocato | .commercialistaSezA | .consulenteLavoro | .exDipendenteAutorizzato
  | .funzionarioAssociazione1993 => true
  | .peritoCCIAA1993 t => t && [TributoSpecifico.registro, .successione, .tributiLocali, .iva, .irpef, .irap, .ires].contains c.tributo
  | .dipendenteAssociazioneOImpresa t p => t && p
  | .dipendenteCAF t p => t && p
  | .ingegnere | .architetto | .geometra | .peritoIndustriale | .agronomo | .agrotecnico | .peritoAgrario =>
      c.catastaleArt46c2
  | .spedizioniereDoganale => c.tributo == .doganale

/-- @fonte tu_giustizia_trib 57 4
The list for c. 3 d)–h) is kept by the Dipartimento della giustizia
tributaria and published on the MEF site; modalities by MEF decree.
@parziale incompatibility, refusal, suspension and revocation grounds are left to the decree -/
def inElencoDipartimento : Difensore → Bool
  | .exDipendenteAutorizzato | .peritoCCIAA1993 _ | .funzionarioAssociazione1993
  | .dipendenteAssociazioneOImpresa _ _ | .dipendenteCAF _ _ => true
  | _ => false

/-- @fonte tu_giustizia_trib 57 7
Mandate by public deed, authenticated private writing, or at the foot/margin
of a procedural act (signature certified by the counsel unless the principal
signs digitally); orally at the public hearing, recorded. -/
def incaricoValido (f : FormaProcura) (sottoscrizioneCertificataOFirmaDigitale inUdienzaPubblicaAVerbale : Bool) : Bool :=
  match f with
  | .attoPubblico | .scritturaAutenticata => true
  | .calceOMargine => sottoscrizioneCertificataOFirmaDigitale
  | .orale => inUdienzaPubblicaAVerbale
  | .scritturaPrivataNonAutenticata => false

/-- @fonte tu_giustizia_trib 57 7
A paper mandate is filed online as an image copy with a conformity
declaration. -/
def depositoProcuraCartacea (copiaImmagine attestazioneConformita : Bool) : Bool :=
  copiaImmagine && attestazioneConformita

/-- @fonte tu_giustizia_trib 57 8
A mandate on a separate digital document, or a scanned separate sheet, filed
online together with the act, counts as at its foot. -/
def procuraInCalce (documentoSeparato depositatoConLAtto : Bool) : Bool :=
  !documentoSeparato || depositatoConLAtto

/-- @fonte tu_giustizia_trib 57 9
The Agencies «possono essere assistite dall'Avvocatura dello Stato». -/
def assistenzaAvvocaturaAmmessa (p : Parte) : Bool :=
  match p with | .ufficioAgenzia _ => true | _ => false

/-- @fonte tu_giustizia_trib 57 10
Those meeting cc. 3, 5, 6 may act personally within their limits. -/
def difesaPersonaleQualificato (d : Difensore) (iscritto : Bool) (c : Controversia) : Bool :=
  abilitato d iscritto c

/-- @fonte tu_giustizia_trib 57 11
Art. 182 c.p.c. (curing defects of representation) applies; measures by the
court or section president or the judge. -/
def sanatoriaDifettoRappresentanza (difetto : Bool) (sanatoNelTermine : Bool) : Bool :=
  !difetto || sanatoNelTermine

/-- A former public employee. -/
structure ExDipendente where
  anniServizio : Nat
  anniUltimiTributi : Nat
  categoriaAmmessa : Bool  -- managers/funzionari/operatori of taxing bodies or MEF, GdF officers/inspectors
  autorizzazioneRevocataOSospesa : Bool

/-- @fonte tu_giustizia_trib 57 12
The MEF may authorise those who left after ≥ 20 years of service, of which
at least the last 10 on tax activities; revocable or suspendable. -/
def autorizzabile (e : ExDipendente) : Bool :=
  e.categoriaAmmessa && decide (e.anniServizio ≥ 20) && decide (e.anniUltimiTributi ≥ 10) &&
  !e.autorizzazioneRevocataOSospesa

/-- @fonte tu_giustizia_trib 57 13
Two-year ban from cessation on assistance before taxing bodies and tax
courts, even if enrolled in a register. -/
def divietoBiennale (cessazione oggi : Giorno) : Bool := decide (oggi < cessazione + 2 * 365)

/-- @fonte tu_giustizia_trib 57 14
Breach of cc. 12–13: administrative fine «da euro 1.000 a euro 5.000». -/
def sanzioneAssistenzaAbusivaValida (importo : Euro) : Bool := decide (100000 ≤ importo) && decide (importo ≤ 500000)

/-! ## Art. 58 — Litisconsorzio e intervento -/

/-- @fonte tu_giustizia_trib 58 1
If the object inseparably concerns several subjects, all must be parties and
the dispute cannot be decided for some only. -/
def contraddittorioIntegro (litisconsorti parti : List String) : Bool :=
  litisconsorti.all parti.contains

/-- @fonte tu_giustizia_trib 58 2
Otherwise integration is ordered, by a deadline on pain of forfeiture.
Returns the subjects to be called. -/
def daChiamare (litisconsorti parti : List String) : List String :=
  litisconsorti.filter (!parti.contains ·)

/-- @fonte tu_giustizia_trib 58 3
May intervene or be called: co-addressees of the act or parties of the tax
relationship. -/
def legittimatoIntervento (destinatarioAtto parteRapporto : Bool) : Bool := destinatarioAtto || parteRapporto

/-- @fonte tu_giustizia_trib 58 4
Called parties appear in the forms of the respondent (art. 69). -/
def formaCostituzioneChiamato : String := "art. 69 (parte resistente)"

/-- @fonte tu_giustizia_trib 58 5
Interveners serve an act on all parties and appear as in c. 4. -/
def interventoValido (notificatoATutte costituitoComeResistente : Bool) : Bool :=
  notificatoATutte && costituitoComeResistente

/-- @fonte tu_giustizia_trib 58 6
Called/intervening parties cannot autonomously challenge the act if their
own term had expired when they appeared. -/
def impugnazioneAutonomaAmmessa (scadenzaPropria costituzione : Giorno) : Bool :=
  decide (costituzione ≤ scadenzaPropria)

/-- @fonte tu_giustizia_trib 58 7
If service defects of a presupposed act by another issuer are raised, the
appeal is always brought against both. -/
def resistentiNecessari (emittenteAtto emittentePresupposto : String) (vizioNotificaPresupposto : Bool) : List String :=
  if vizioNotificaPresupposto && emittenteAtto != emittentePresupposto
  then [emittenteAtto, emittentePresupposto] else [emittenteAtto]

/-! ## Art. 59 — Spese -/

/-- @fonte tu_giustizia_trib 59 4
Costs include the contributo unificato, fees, general costs and outlays, plus
social security contribution and VAT if due. -/
def speseGiudizio (contributoUnificato onorari speseGenerali esborsi cpa iva : Euro) : Euro :=
  contributoUnificato + onorari + speseGenerali + esborsi + cpa + iva

/-- Facts for cost allocation. -/
structure FattiSpese where
  spese : Euro
  soccombenzaReciproca : Bool := false
  graviEccezionaliMotivate : Bool := false
  vittoriaPerDocumentiTardivi : Bool := false
  /-- c. 8: a settlement proposal not accepted without good reason by the
  losing party, and the outcome for it is below the proposal -/
  propostaRifiutataEsitoInferiore : Bool := false
  conciliazione : Bool := false
  diversaPattuizioneVerbale : Option Euro := none

/-- @fonte tu_giustizia_trib 59 1
«La parte soccombente e' condannata a rimborsare le spese».
@fonte tu_giustizia_trib 59 2
Compensated (wholly or partly) on reciprocal defeat, grave and exceptional
reasons expressly motivated, or victory on decisive documents produced only
during the case.
@fonte tu_giustizia_trib 59 8
Unjustified refusal of a proposal with a worse outcome: the costs «restano a
carico» of the refusing party, increased by 50%, also where the defeat is
reciprocal (a partial recognition below the proposal is the typical case), so
this rule is applied before the compensation grounds of c. 2; on settlement
costs are compensated unless otherwise agreed.
Returns the amount the losing (here: refusing) party pays (full compensation → 0).
@parziale partial compensation is left to the judge (here: full) -/
def speseACaricoSoccombente (f : FattiSpese) : Euro :=
  if f.conciliazione then f.diversaPattuizioneVerbale.getD 0
  else if f.propostaRifiutataEsitoInferiore then f.spese + pct f.spese 50 100
  else if f.soccombenzaReciproca || f.graviEccezionaliMotivate || f.vittoriaPerDocumentiTardivi then 0
  else f.spese

theorem maggiorazione_50_reciproca :
    speseACaricoSoccombente
      { spese := 100000, soccombenzaReciproca := true, propostaRifiutataEsitoInferiore := true }
      = 150000 := by decide
theorem maggiorazione_50 : speseACaricoSoccombente { spese := 100000, propostaRifiutataEsitoInferiore := true } = 150000 := by decide

/-- @fonte tu_giustizia_trib 59 3
Art. 96 cc. 1 and 3 c.p.c. (aggravated liability) apply: an extra amount set
by the judge (input) is added for bad faith or gross negligence. -/
def responsabilitaAggravata (malaFedeOColpaGrave : Bool) (importoLiquidato : Euro) : Euro :=
  if malaFedeOColpaGrave then importoLiquidato else 0

/-- @fonte tu_giustizia_trib 59 5
The interim order decides the costs of that phase; it keeps effect after the
final measure unless the judgment expressly provides otherwise. -/
def speseFaseCautelare (statuitoCautelare : Euro) (diversaStatuizioneMerito : Option Euro) : Euro :=
  diversaStatuizioneMerito.getD statuitoCautelare

/-- @fonte tu_giustizia_trib 59 6
Fees by the professional parameters; c. 4 list members use those of
commercialisti. -/
def parametriApplicabili (d : Difensore) : String :=
  if inElencoDipartimento d then "dottori commercialisti ed esperti contabili" else "categoria professionale"

/-- @fonte tu_giustizia_trib 59 7
For public parties assisted by their own officials: lawyer fees «con la
riduzione del venti per cento»; collected by definitive enrolment after
final judgment. -/
def speseEnteConFunzionari (compensoAvvocato : Euro) : Euro := compensoAvvocato - pct compensoAvvocato 20 100

theorem riduzione_20 : speseEnteConFunzionari 100000 = 80000 := by decide

/-- @fonte tu_giustizia_trib 59 7 -/
def riscossioneSpeseEnte (giudicato : Bool) : Bool := giudicato

/-- @fonte tu_giustizia_trib 59 9
Costs also account for the brevity and clarity of the parties' acts.
@parziale a criterion of judicial discretion -/
def criterioSinteticitaRilevante : Bool := true

end LeanLeggi.Codice.GiustiziaTributaria
