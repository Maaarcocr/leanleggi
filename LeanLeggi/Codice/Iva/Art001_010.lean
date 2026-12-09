import LeanLeggi.Codice.Iva.VocabolarioA
/-!
# TU IVA (D.Lgs. 10/2026), artt. 1–10: operazioni imponibili, territorio,
esercizio di imprese e professioni, cessioni, vendite a distanza, interfacce
elettroniche, acquisti intraunionali, call-off stock, prestazioni di servizi
-/
namespace LeanLeggi.Codice.Iva
open LeanLeggi.Codice

/-! ## Art. 1 — Operazioni imponibili -/

/-- Facts about an operation for the scope test of art. 1. -/
structure FattiOperazione where
  tipo : TipoOperazione
  /-- effected in the territory of the State (artt. 15–23) -/
  nelTerritorio : Bool
  /-- in the exercise of a business (art. 3) -/
  esercizioImpresa : Bool
  /-- in the exercise of arts and professions (art. 4) -/
  esercizioArtiProfessioni : Bool
  /-- for intra-EU acquisitions: conditions of art. 8 met -/
  acquistoIntraRilevante : Bool := false

/-- @fonte tu_iva 1 1
«L'imposta … si applica sulle cessioni di beni e le prestazioni di servizi
effettuate nel territorio dello Stato nell'esercizio di imprese o
nell'esercizio di arti e professioni e sulle importazioni da chiunque
effettuate.» -/
def nelCampoArt1 (f : FattiOperazione) : Bool :=
  match f.tipo with
  | .cessioneBeni | .prestazioneServizi =>
      f.nelTerritorio && (f.esercizioImpresa || f.esercizioArtiProfessioni)
  | .importazione => true
  | .acquistoIntraUE => false

/-- @fonte tu_iva 1 2
«Fino alla data di entrata in vigore del regime definitivo degli scambi …
l'imposta … si applica anche alle operazioni intraunionali secondo le
disposizioni di cui al presente testo unico.» `regimeDefinitivo` = the
definitive EU regime is in force (an outside fact). -/
def nelCampo (regimeDefinitivo : Bool) (f : FattiOperazione) : Bool :=
  match f.tipo with
  | .acquistoIntraUE => !regimeDefinitivo && f.acquistoIntraRilevante
  | _ => nelCampoArt1 f

/-! ## Art. 2 — Territorialità, definizioni -/

/-- Territories relevant to art. 2 c. 1 a)–c). -/
inductive Territorio
  | repubblicaItaliana | livigno | campioneDItalia | acqueLagoLugano
  | monteAthos | helgoland | busingen | territoriFrancesi349_355 | ceuta | melilla
  | isoleCanarie | isoleAland | principatoMonaco | akrotiriDhekelia
  /-- any other place in the TFEU field of application -/
  | altroTerritorioTFUE
  /-- any place outside the TFEU field of application -/
  | extraTFUE
  deriving DecidableEq, Repr

/-- @fonte tu_iva 2 1 a
«territorio dello Stato»: the Republic, «con esclusione dei comuni di Livigno
e Campione d'Italia e delle acque italiane del Lago di Lugano». -/
def territorioStato : Territorio → Bool
  | .repubblicaItaliana => true
  | _ => false

/-- @fonte tu_iva 2 1 b
«territorio dell'Unione europea»: the TFEU field of application minus a) and
1) Monte Athos, 2) Helgoland and Büsingen, 3) French territories of artt. 349
and 355(1) TFEU, 4) Ceuta, Melilla, Canary Islands, 5) Åland. -/
def territorioUE : Territorio → Bool
  | .repubblicaItaliana | .altroTerritorioTFUE => true
  | .principatoMonaco | .akrotiriDhekelia => true   -- c)
  | _ => false

/-- @fonte tu_iva 2 1 c
Monaco is part of France and Akrotiri/Dhekelia part of Cyprus. Returns the
member state a territory belongs to, if it is attached to one by c). -/
def statoDiAppartenenza : Territorio → Option String
  | .principatoMonaco => some "Francia"
  | .akrotiriDhekelia => some "Cipro"
  | _ => none

/-- Facts for «soggetto passivo stabilito nel territorio dello Stato». -/
structure FattiStabilimento where
  personaFisica : Bool
  /-- domicile in Italy (for non-natural persons: registered office) -/
  domicilioItalia : Bool
  /-- residence in Italy (for non-natural persons: effective seat) -/
  residenzaItalia : Bool
  /-- has established domicile abroad -/
  domicilioEstero : Bool
  /-- the operation is made or received by an Italian stabile organizzazione
  of a person domiciled and resident abroad -/
  operazioneDiStabileOrganizzazione : Bool

/-- @fonte tu_iva 2 1 d
«soggetto passivo domiciliato nel territorio dello Stato o ivi residente che
non abbia stabilito il domicilio all'estero, ovvero una stabile
organizzazione … limitatamente alle operazioni da essa rese o ricevute». For
non-natural persons domicile = sede legale and residence = sede effettiva
(the caller fills the fields accordingly). -/
def stabilitoInItalia (f : FattiStabilimento) : Bool :=
  f.domicilioItalia || (f.residenzaItalia && !f.domicilioEstero) ||
    f.operazioneDiStabileOrganizzazione

/-- One stop of a passenger transport: inside the EU or not, with boarding
and alighting flags. -/
structure Scalo where
  inUE : Bool
  imbarco : Bool
  sbarco : Bool

/-- @fonte tu_iva 2 1 e
«parte di un trasporto di passeggeri effettuata all'interno della Unione
europea»: the part with no stop outside the EU between departure (first EU
boarding point) and arrival (last EU alighting point). A return trip is a
separate transport (the caller passes each leg separately). Returns whether
a leg, given as its list of stops between the EU departure and arrival
points, is entirely within the EU. -/
def parteInUE (scaliIntermedi : List Scalo) : Bool :=
  scaliIntermedi.all (·.inUE)

/-- @fonte tu_iva 2 1 f
«trasporto intraunionale di beni»: departure and arrival in two different
member states; departure = where transport actually begins, ignoring trips to
reach the goods. Member states are given as identifiers. -/
def trasportoIntraunionale (partenza arrivo : Option Nat) : Bool :=
  match partenza, arrivo with
  | some p, some a => p != a
  | _, _ => false

/-- @fonte tu_iva 2 1 g
Short-term hire: continuous possession or use «per un periodo non superiore a
trenta giorni ovvero a novanta giorni per i natanti». -/
def breveTermine (natante : Bool) (giorni : Nat) : Bool :=
  giorni ≤ (if natante then 90 else 30)

theorem breveTermine_ex : breveTermine false 30 = true ∧ breveTermine false 31 = false ∧
    breveTermine true 90 = true := by decide

/-! ## Art. 3 — Esercizio di imprese -/

/-- Kinds of person for art. 3. -/
inductive SoggettoArt3
  | snc | sas | spa | sapa | srl | cooperativa | mutuaAssicurazione | societaArmamento
  | societaEstera2509 | societaDiFatto
  /-- other public or private entities, consortia, associations, società semplici -/
  | altroEnte
  | personaFisica
  deriving DecidableEq, Repr

/-- Facts about an activity for art. 3. -/
structure FattiImpresa where
  soggetto : SoggettoArt3
  /-- carried on «per professione abituale, ancorché non esclusiva» -/
  abituale : Bool
  /-- commercial or agricultural activity under artt. 2135, 2195 c.c. -/
  commercialeOAgricola : Bool
  /-- services outside art. 2195 c.c. -/
  serviziNon2195 : Bool
  /-- organised in business form -/
  organizzataImpresa : Bool
  /-- for `altroEnte`: exclusive or main object is commercial/agricultural -/
  oggettoCommerciale : Bool := false
  /-- the operation is done in the exercise of a commercial/agricultural activity -/
  operazioneCommerciale : Bool := false

/-- @fonte tu_iva 3 1
«l'esercizio per professione abituale, ancorché non esclusiva, delle attività
commerciali o agricole di cui agli articoli 2135 e 2195 del codice civile,
anche se non organizzate in forma di impresa, nonché l'esercizio di attività,
organizzate in forma d'impresa, dirette alla prestazione di servizi che non
rientrano nell'articolo 2195». -/
def esercizioImpresaDef (f : FattiImpresa) : Bool :=
  f.abituale && (f.commercialeOAgricola || (f.serviziNon2195 && f.organizzataImpresa))

/-- @fonte tu_iva 3 2 a
Supplies by snc, sas, spa, sapa, srl, cooperatives, mutual insurers, società di
armamento, foreign companies (art. 2509 c.c.) and società di fatto are always
business. -/
def societaCommerciale : SoggettoArt3 → Bool
  | .snc | .sas | .spa | .sapa | .srl | .cooperativa | .mutuaAssicurazione
  | .societaArmamento | .societaEstera2509 | .societaDiFatto => true
  | _ => false

/-- @fonte tu_iva 3 2 b
Supplies by other entities (incl. consortia, associations, società semplici)
whose exclusive or main object is commercial or agricultural are business. -/
def enteCommerciale (f : FattiImpresa) : Bool :=
  f.soggetto == .altroEnte && f.oggettoCommerciale

/-- The member-related facts of art. 3 cc. 3–4, 8–9. -/
structure FattiSoci where
  /-- supply to the entity's own members, associates or participants -/
  versoSoci : Bool
  /-- against specific consideration or supplementary contributions -/
  corrispettivoSpecifico : Bool
  /-- the association is political, trade-union, category, religious, welfare,
  cultural, amateur-sports, social-promotion or extra-school training -/
  associazioneQualificata : Bool
  /-- the supply conforms to institutional aims -/
  conformeFinalitaIstituzionali : Bool
  /-- recipient is a member, an associated organisation of the same national
  network, their members, or card-holders of the national organisation -/
  destinatarioDellaRete : Bool
  /-- the statute contains the clauses of c. 9 (as applicable after c. 10) -/
  clausoleStatuto : Bool

/-- @fonte tu_iva 3 4
Second period: supplies to members against specific consideration are
commercial, «ad esclusione di quelle effettuate in conformità alle finalità
istituzionali» by the listed associations towards the listed recipients;
the exclusion needs the statute clauses (c. 9). -/
def commercialeVersoSoci (s : FattiSoci) : Bool :=
  s.versoSoci && s.corrispettivoSpecifico &&
    !(s.associazioneQualificata && s.conformeFinalitaIstituzionali &&
      s.destinatarioDellaRete && s.clausoleStatuto)

/-- @fonte tu_iva 3 3
Supplies by the c. 2 companies and entities to their own members are in any
case business. -/
def impresaVersoSociC3 (f : FattiImpresa) (versoSoci : Bool) : Bool :=
  versoSoci && (societaCommerciale f.soggetto || enteCommerciale f)

/-- @fonte tu_iva 3 4
First period: for c. 2 b) entities without a commercial main object, only
supplies made in a commercial or agricultural activity are business.
Combined test of cc. 1–4 for a single supply: for such entities «soltanto»
the supplies made in a commercial or agricultural activity (or the c. 4 second
period supplies to members) count, even if the entity habitually carries on
some commercial activity. -/
def operazioneDiImpresa (f : FattiImpresa) (s : FattiSoci) : Bool :=
  if f.soggetto == .altroEnte && !f.oggettoCommerciale then
    f.operazioneCommerciale || commercialeVersoSoci s
  else esercizioImpresaDef f || societaCommerciale f.soggetto || enteCommerciale f

/-- Activities of art. 3 c. 5, always commercial. -/
inductive AttivitaSempreCommerciale
  | a_beniNuoviProdottiPerVendita | b_acquaGasEnergia | c_fiere | d_mensePasti
  | e_trasportoDepositoMerci | f_trasportoPersone | g_viaggiAlberghi
  | h_portualiAeroportuali | i_pubblicita | l_telecomunicazioni
  deriving DecidableEq, Repr

/-- @fonte tu_iva 3 5
Activities a)–l) are commercial «ancorché esercitate da enti pubblici»;
for a), publications of the listed associations sold mainly to their members
are excluded. -/
def sempreCommerciale (a : AttivitaSempreCommerciale)
    (pubblicazioneAssociazioneAiSoci : Bool := false) : Bool :=
  match a with
  | .a_beniNuoviProdottiPerVendita => !pubblicazioneAssociazioneAiSoci
  | _ => true

/-- Operations of art. 3 c. 6 that are not commercial. -/
inductive OperazioneNonCommerciale
  | a_pubblicaAutorita | b_oroValuteBancaItalia | c_menseMilitariPolizia
  | d_garanzieMutualisticheConsorzi | d_manifestazioniPartiti
  | e_organiCostituzionali | f_ticketSanitari
  deriving DecidableEq, Repr

/-- Who carries out an operation, for art. 3 c. 6. -/
inductive OperatoreC6
  /-- State, regions, provinces, municipalities, other public-law entities -/
  | entePubblico
  | bancaDItalia
  /-- military administrations or police corps -/
  | amministrazioneMilitareOPolizia
  /-- consortia or cooperatives -/
  | consorzioOCooperativa
  /-- political party represented in national or regional assemblies -/
  | partitoRappresentato
  /-- Presidency of the Republic, Senate, Chamber, Constitutional Court -/
  | organoCostituzionale
  /-- local health units and hospital companies of the national health service -/
  | aslOAziendaOspedaliera
  | altro
  deriving DecidableEq, Repr

/-- Facts on one operation for art. 3 c. 6. -/
structure FattiC6 where
  operatore : OperatoreC6
  /-- a) within an activity of public authority -/
  pubblicaAutorita : Bool := false
  /-- b) operation on gold or foreign currency, deposits included -/
  oroOValute : Bool := false
  /-- c) canteens or shops reserved to own staff and to staff of the parent
  Ministry admitted for service reasons -/
  mensaSpaccioRiservato : Bool := false
  /-- d) mutual guarantees or quality-control services (quality marks
  included) to member or partner firms -/
  garanzieOControlloQualitaASoci : Bool := false
  /-- d) supply made at a propaganda event -/
  manifestazionePropagandistica : Bool := false
  /-- e) in pursuit of institutional aims -/
  finalitaIstituzionali : Bool := false
  /-- f) health service subject to a co-payment (ticket) -/
  prestazioneSanitariaConTicket : Bool := false

/-- @fonte tu_iva 3 6
«Non sono invece considerate attività commerciali» a) operations of public
entities «nell'ambito di attività di pubblica autorità»; b) gold and foreign
currency operations of the Banca d'Italia; c) canteens and shops of military
and police administrations reserved to their staff; d) mutual guarantees and
quality-control services of consortia/cooperatives to members, and supplies
at propaganda events of parties represented in national and regional
assemblies; e) supplies of the constitutional bodies for institutional aims;
f) ticket-bearing health services of ASL and hospital companies. Returns the
letter that applies, if any. -/
def letteraC6 (f : FattiC6) : Option OperazioneNonCommerciale :=
  match f.operatore with
  | .entePubblico => if f.pubblicaAutorita then some .a_pubblicaAutorita else none
  | .bancaDItalia => if f.oroOValute then some .b_oroValuteBancaItalia else none
  | .amministrazioneMilitareOPolizia =>
      if f.mensaSpaccioRiservato then some .c_menseMilitariPolizia else none
  | .consorzioOCooperativa =>
      if f.garanzieOControlloQualitaASoci then some .d_garanzieMutualisticheConsorzi else none
  | .partitoRappresentato =>
      if f.manifestazionePropagandistica then some .d_manifestazioniPartiti else none
  | .organoCostituzionale =>
      if f.finalitaIstituzionali then some .e_organiCostituzionali else none
  | .aslOAziendaOspedaliera =>
      if f.prestazioneSanitariaConTicket then some .f_ticketSanitari else none
  | .altro => none

/-- @fonte tu_iva 3 6
The operation is not commercial when one of the letters a)–f) applies. -/
def nonCommercialeC6 (f : FattiC6) : Bool := (letteraC6 f).isSome

theorem nonCommercialeC6_ex :
    nonCommercialeC6 { operatore := .entePubblico, pubblicaAutorita := true } = true ∧
    nonCommercialeC6 { operatore := .entePubblico } = false := by decide

/-- Facts for art. 3 c. 7 a). -/
structure GodimentoBeni where
  /-- property of cadastral group A other than A10, pleasure craft, tourist
  aircraft, private-use vehicles, sports or leisure complexes -/
  beneElencato : Bool
  /-- participation grants personal or family enjoyment free or below
  normal value, directly or indirectly -/
  godimentoAgevolatoSoci : Bool

/-- @fonte tu_iva 3 7 a
Holding and managing the listed goods is not commercial, «anche in deroga al
comma 2», when the participation gives members personal or family enjoyment
free or below normal value. -/
def nonCommercialeGodimento (g : GodimentoBeni) : Bool :=
  g.beneElencato && g.godimentoAgevolatoSoci

/-- @fonte tu_iva 3 7 b
Holding non-instrumental fixed-asset participations, bonds or similar to
earn dividends or interest, without structures for financial activity or for
direction and coordination of the investees, is not commercial. -/
def nonCommercialeHolding (strumentaleOAccessorio immobilizzazione strutturaFinanziariaODirezione : Bool) : Bool :=
  !strumentaleOAccessorio && immobilizzazione && !strutturaFinanziariaODirezione

/-- @fonte tu_iva 3 8
Food and drink served by bars at the seat of a social-promotion association
(art. 3 c. 6 e) l. 287/1991) with welfare aims recognised by the Ministry of
the Interior is not commercial, if strictly complementary to the institutional
activity and served to the persons of c. 4 second period (needs c. 9 clauses). -/
def somministrazioneNonCommerciale (aps287 finalitaRiconosciute pressoSede
    strettamenteComplementare destinatariC4 clausoleStatuto : Bool) : Bool :=
  aps287 && finalitaRiconosciute && pressoSede && strettamenteComplementare &&
    destinatariC4 && clausoleStatuto

/-- The statute clauses of art. 3 c. 9 a)–f). -/
structure ClausoleStatuto where
  /-- the statute is a public deed or an authenticated or registered private deed -/
  formaAttoPubblicoOScrittura : Bool
  a_divietoDistribuzione : Bool
  b_devoluzionePatrimonio : Bool
  c_disciplinaUniforme : Bool
  d_rendicontoAnnuale : Bool
  e_democraticita : Bool
  f_intrasmissibilitaQuota : Bool

/-- @fonte tu_iva 3 10
Clauses c) and e) are not required for religious associations recognised by
confessions with agreements with the State, nor for political, trade-union and
category associations. -/
def esoneroCE (religiosaConIntesa politicaSindacaleCategoria : Bool) : Bool :=
  religiosaConIntesa || politicaSindacaleCategoria

/-- @fonte tu_iva 3 9
cc. 4 (second period) and 8 apply only if the statute, in the required form,
contains clauses a)–f) (c) and e) waived under c. 10). -/
def clausoleRispettate (c : ClausoleStatuto) (esonero : Bool) : Bool :=
  c.formaAttoPubblicoOScrittura && c.a_divietoDistribuzione && c.b_devoluzionePatrimonio &&
    (esonero || c.c_disciplinaUniforme) && c.d_rendicontoAnnuale &&
    (esonero || c.e_democraticita) && c.f_intrasmissibilitaQuota

/-- @fonte tu_iva 3 11
The rules on loss of non-commercial status of art. 158 TU imposte sui redditi
also apply for IVA: the outcome of that article is an input. -/
def enteNonCommercialeIva (perdeQualificaArt158TUIR : Bool) : Bool := !perdeQualificaArt158TUIR

/-- @fonte tu_iva 3 12
Assignments of building land acquired by municipalities through expropriation
are not commercial operations. -/
def assegnazioneAreeEspropriateCommerciale : Bool := false

/-- @fonte tu_iva 3 13
Collective credit-guarantee activity (art. 13 c. 1 d.l. 269/2003) is not
business. -/
def garanziaCollettivaFidiImpresa : Bool := false

/-! ## Art. 4 — Esercizio di arti e professioni -/

/-- Kinds of person for art. 4. -/
inductive SoggettoArt4
  | personaFisica | societaSempliceOAssociazioneProfessionisti | stp | societaAvvocati | altro
  deriving DecidableEq, Repr

/-- @fonte tu_iva 4 1
«l'esercizio per professione abituale, ancorché non esclusiva, di qualsiasi
attività di lavoro autonomo» by natural persons, società semplici or
associations of natural persons for joint exercise, STP and law firms. -/
def esercizioArtiProfessioni (s : SoggettoArt4) (abituale lavoroAutonomo : Bool) : Bool :=
  abituale && lavoroAutonomo && s != .altro

/-- Services excluded by art. 4 c. 2. -/
inductive PrestazioneEsclusaArt4
  /-- co.co.co. (art. 52 c. 1 d) TUIR) -/
  | cococo
  /-- work contributed by an associate in partecipazione (art. 55 c. 2 b) TUIR) -/
  | associazionePartecipazione
  /-- protests raised by municipal secretaries (l. 349/1973) -/
  | levataProtesti
  /-- security and custody by sworn guards (r.d.l. 1952/1935) -/
  | guardieGiurate
  deriving DecidableEq, Repr

/-- @fonte tu_iva 4 2
Co.co.co. and association-in-participation work are outside arts and
professions when rendered by persons who do not habitually carry on other
self-employed activities; protests and sworn-guard services always. -/
def esclusaDaArtiProfessioni (p : PrestazioneEsclusaArt4) (altreAttivitaAutonomeAbituali : Bool) : Bool :=
  match p with
  | .cococo | .associazionePartecipazione => !altreAttivitaAutonomeAbituali
  | .levataProtesti | .guardieGiurate => true

/-! ## Art. 5 — Cessioni di beni -/

/-- @fonte tu_iva 5 1
«atti a titolo oneroso che importano trasferimento della proprietà ovvero
costituzione o trasferimento di diritti reali di godimento su beni di ogni
genere». -/
def cessioneC1 (oneroso trasferisceProprietaODirittoReale : Bool) : Bool :=
  oneroso && trasferisceProprietaODirittoReale

/-- Facts on a free supply for art. 5 c. 2 d). -/
structure CessioneGratuita where
  /-- production or trade of the good is part of the business's own activity -/
  attivitaPropria : Bool
  costoUnitario : Euro
  /-- input tax was deducted under art. 56 on purchase or import -/
  detrazioneOperata : Bool

/-- @fonte tu_iva 5 2 d
Free supplies are supplies, except goods outside the business's own trade
with unit cost «non superiore a 50 euro», and goods whose input tax was not
deducted (also by the art. 94 option). -/
def cessioneGratuitaImponibile (c : CessioneGratuita) : Bool :=
  !(!c.attivitaPropria && c.costoUnitario ≤ 5000) && c.detrazioneOperata

theorem omaggio_50 : cessioneGratuitaImponibile ⟨false, 5000, true⟩ = false ∧
    cessioneGratuitaImponibile ⟨false, 5001, true⟩ = true := by decide

/-- @fonte tu_iva 5 2 e
Self-supply for personal or family use or for non-business purposes (also on
cessation of the activity) is a supply, except goods for which input tax was
not deducted on purchase. -/
def autoconsumoImponibile (destinazioneEstranea detrazioneOperata : Bool) : Bool :=
  destinazioneEstranea && detrazioneOperata

/-- Other operations treated as supplies by art. 5 c. 2. -/
inductive CessioneAssimilata
  | a_venditaRiservaProprieta
  | b_locazioneConPattoVincolante
  | c_passaggioCommittenteCommissionario
  | f_assegnazioneSoci
  deriving DecidableEq, Repr

/-- @fonte tu_iva 5 2 a
Sales with retention of title are supplies. -/
def venditaRiservaProprieta : CessioneAssimilata := .a_venditaRiservaProprieta
/-- @fonte tu_iva 5 2 b
Leases with a transfer-of-ownership clause binding on both parties are
supplies (a lease with a mere option is not). -/
def locazioneTraslativa (clausolaVincolanteEntrambi : Bool) : Bool := clausolaVincolanteEntrambi
/-- @fonte tu_iva 5 2 c
Transfers between principal and commission agent of goods sold or bought under
a commission contract are supplies. -/
def passaggioCommissione : CessioneAssimilata := .c_passaggioCommittenteCommissionario
/-- @fonte tu_iva 5 2 f
Assignments to members by companies of any type, and analogous operations of
other private or public entities, are supplies. -/
def assegnazioneSoci : CessioneAssimilata := .f_assegnazioneSoci

/-- Operations excluded by art. 5 c. 3. -/
inductive NonCessione
  | a_denaroCrediti
  | b_aziendaORamo
  | c_terrenoNonEdificabile
  | d_campioniGratuiti
  | e_fusioniScissioniTrasformazioni
  | f_valoriBollati
  | g_concorsiOperazioniPremio
  deriving DecidableEq, Repr

/-- Facts for art. 5 c. 3. -/
structure FattiNonCessione where
  oggettoDenaroOCrediti : Bool := false
  /-- business or branch, or unitary complex organised for an artistic or
  professional activity, transferred or contributed -/
  aziendaOComplessoProfessionale : Bool := false
  /-- land not suitable for building under the rules in force -/
  terrenoNonEdificabile : Bool := false
  /-- the only "building" use is the works of art. 17 c. 3 a) d.P.R. 380/2001 -/
  soloOpereArt17c3a : Bool := false
  terreno : Bool := false
  campioneGratuitoModicoContrassegnato : Bool := false
  fusioneScissioneTrasformazione : Bool := false
  valoriBollatiPostali : Bool := false
  concorsoOperazionePremio430 : Bool := false

/-- @fonte tu_iva 5 3
«Non sono considerate cessioni di beni» a)–g); for c) the works of art. 17
c. 3 a) d.P.R. 380/2001 do not count as building use. -/
def nonCessione (f : FattiNonCessione) : Bool :=
  f.oggettoDenaroOCrediti || f.aziendaOComplessoProfessionale ||
    (f.terreno && (f.terrenoNonEdificabile || f.soloOpereArt17c3a)) ||
    f.campioneGratuitoModicoContrassegnato || f.fusioneScissioneTrasformazione ||
    f.valoriBollatiPostali || f.concorsoOperazionePremio430

/-! ## Art. 6 — Vendite a distanza -/

/-- Kinds of recipient in distance sales. -/
inductive DestinatarioVD
  | privato
  /-- recipient of non-taxable supplies under art. 52 (diplomats, etc.) -/
  | soggettoArt52
  /-- a person (taxable or not) not required to pay IVA on intra-EU
  acquisitions and who has not opted to -/
  | nonTenutoAcquistiIntra
  | altro
  deriving DecidableEq, Repr

/-- Facts on a supply of goods with transport. -/
structure FattiVenditaDistanza where
  /-- transported by or for the supplier, also indirectly -/
  trasportoACuraFornitore : Bool
  /-- departure: a member state (id), or `none` for a third country/territory -/
  partenza : Option Nat
  /-- arrival member state (id) -/
  arrivo : Nat
  destinatario : DestinatarioVD
  beniAccisa : Bool
  mezzoTrasportoNuovo : Bool
  /-- installed, assembled by or for the supplier in the arrival state -/
  installazione : Bool

/-- Recipient test common to cc. 1 and 2. -/
def destinatarioVD (f : FattiVenditaDistanza) : Bool :=
  match f.destinatario with
  | .privato | .soggettoArt52 => true
  | .nonTenutoAcquistiIntra => !f.beniAccisa
  | .altro => false

/-- @fonte tu_iva 6 3
cc. 1 and 2 do not apply to a) new means of transport, b) goods installed or
assembled by the supplier in the arrival state. -/
def esclusaDaVD (f : FattiVenditaDistanza) : Bool := f.mezzoTrasportoNuovo || f.installazione

/-- @fonte tu_iva 6 1
Intra-EU distance sale: goods transported by or for the supplier from a
member state other than arrival, to the recipients of c. 1. -/
def venditaDistanzaIntraUE (f : FattiVenditaDistanza) : Bool :=
  f.trasportoACuraFornitore && destinatarioVD f && !esclusaDaVD f &&
    match f.partenza with
    | some p => p != f.arrivo
    | none => false

/-- @fonte tu_iva 6 2
Distance sale of imported goods: from a third territory or country to a
member state, to the same recipients. -/
def venditaDistanzaImportati (f : FattiVenditaDistanza) : Bool :=
  f.trasportoACuraFornitore && destinatarioVD f && !esclusaDaVD f && f.partenza.isNone

/-- @fonte tu_iva 6 4
For art. 7 supplies, transport is attributed to the supply made by the
facilitating platform. `true` = the platform's supply carries the transport. -/
def trasportoImputatoAllaPiattaforma (cessioneArt7 : Bool) : Bool := cessioneArt7

/-! ## Art. 7 — Interfacce elettroniche -/

/-- @fonte tu_iva 7 1 a
Intra-EU distance sales, and domestic supplies to non-taxable persons, by
suppliers not established in the EU, facilitated by an electronic interface. -/
def piattaformaLetteraA (venditaDistanzaIntra cessioneInternaANonSoggetto fornitoreNonStabilitoUE : Bool) : Bool :=
  (venditaDistanzaIntra || cessioneInternaANonSoggetto) && fornitoreNonStabilitoUE

/-- @fonte tu_iva 7 1 b
Distance sales of imported goods in consignments of intrinsic value «non
superiore a 150 euro». -/
def piattaformaLetteraB (venditaDistanzaImport : Bool) (valoreIntrinseco : Euro) : Bool :=
  venditaDistanzaImport && valoreIntrinseco ≤ 15000

/-- Who is deemed to make the supply. -/
inductive Cedente | fornitore | piattaforma
  deriving DecidableEq, Repr

/-- @fonte tu_iva 7 1
Supplies under a) or b) facilitated by an interface «si considerano
effettuate dal soggetto passivo che facilita le stesse». -/
def cedenteEffettivo (facilitataDaInterfaccia letteraA letteraB : Bool) : Cedente :=
  if facilitataDaInterfaccia && (letteraA || letteraB) then .piattaforma else .fornitore

/-- @fonte tu_iva 7 2
The facilitating platform «si considera cessionario e rivenditore»: two
supplies, supplier → platform, platform → customer. -/
def catenaPiattaforma (c : Cedente) : List (String × String) :=
  match c with
  | .piattaforma => [("fornitore", "piattaforma"), ("piattaforma", "cliente")]
  | .fornitore => [("fornitore", "cliente")]

/-! ## Art. 8 — Acquisti intraunionali -/

/-- Facts on an intra-EU acquisition. -/
structure FattiAcquistoIntra where
  /-- onerous acquisition of ownership or other right in rem -/
  oneroso : Bool
  dirittoReale : Bool
  /-- shipped from another member state into Italy -/
  daAltroStatoUE : Bool
  /-- shipped by the supplier acting as taxable person, or by the buyer or
  third parties on their behalf -/
  trasportoCedenteSoggettoOAcquirente : Bool
  /-- buyer acts as business/professional, or is an art. 3 c. 4 entity
  that is a taxable person -/
  acquirenteSoggettoPassivo : Bool
  /-- buyer is an art. 3 c. 4 entity that is not a taxable person -/
  enteNonSoggetto : Bool := false
  mezzoTrasportoNuovo : Bool := false

/-- @fonte tu_iva 8 2
Intra-EU acquisition: onerous acquisition of ownership or another right in
rem on goods shipped into Italy from another member state by the supplier
(as taxable person) or by the buyer or third parties for them. -/
def acquistoIntraC2 (f : FattiAcquistoIntra) : Bool :=
  f.oneroso && f.dirittoReale && f.daAltroStatoUE && f.trasportoCedenteSoggettoOAcquirente

/-- Assimilated acquisitions of art. 8 c. 3. -/
inductive AcquistoIntraAssimilato
  /-- a) transfer of own goods from another member state into Italy -/
  | a_trasferimentoBeniPropri
  /-- b) c. 2 acquisitions by non-taxable art. 3 c. 4 entities -/
  | b_entiNonSoggetti
  /-- c) introduction by such entities of goods they imported in another state -/
  | c_beniImportatiAltroStato
  /-- d) armed forces in a CSDP effort, if the import exemption of art. 44 c. 1 c) does not apply -/
  | d_forzeArmate (esenzioneArt44c1c : Bool)
  /-- e) new means of transport, from any supplier, also by private persons -/
  | e_mezziTrasportoNuovi

/-- @fonte tu_iva 8 3
«Costituiscono inoltre acquisti intraunionali» a)–e); d) only when the import
exemption of art. 44 c. 1 c) is not available. -/
def acquistoAssimilato : AcquistoIntraAssimilato → Bool
  | .d_forzeArmate esente => !esente
  | _ => true

/-- @fonte tu_iva 8 1
The tax applies to intra-EU acquisitions in Italy by businesses,
professionals, or art. 3 c. 4 entities that are taxable persons. Combined
with c. 3 b)–c), e) for non-taxable buyers. -/
def acquistoIntraTassato (f : FattiAcquistoIntra) : Bool :=
  acquistoIntraC2 f && (f.acquirenteSoggettoPassivo || f.enteNonSoggetto || f.mezzoTrasportoNuovo)

/-- Kinds of vehicle for art. 8 c. 4. -/
inductive TipoMezzo | imbarcazione | aeromobile | veicolo
  deriving DecidableEq, Repr

/-- Data of a vehicle for art. 8 c. 4. Lengths in cm, weight in kg, engine in cc
and tenths of kW. -/
structure Mezzo where
  tipo : TipoMezzo
  lunghezzaCm : Nat := 0
  pesoDecolloKg : Nat := 0
  cilindrataCc : Nat := 0
  potenzaDecimiKw : Nat := 0
  /-- boats for commercial activity, fishing, rescue; aircraft of art. 48 c. 1 d) -/
  esclusoPerDestinazione : Bool := false
  kmPercorsi : Nat := 0
  oreNavigazione : Nat := 0
  oreVolo : Nat := 0
  /-- months from first registration to the supply -/
  mesiDaImmatricolazione : Nat

/-- @fonte tu_iva 8 4
Means of transport: boats over 7.5 m, aircraft over 1,550 kg take-off weight,
vehicles over 48 cc or 7.2 kW, minus the excluded ones. Not new only if
«oltre seimila chilometri» and more than six months from registration, or
over 100 hours sailed or 40 hours flown and more than three months.
@parziale the text attaches the 6-month term to land vehicles and the 3-month
term to boats and aircraft; «decorso il termine» read as strictly more -/
def mezzoDiTrasporto (m : Mezzo) : Bool :=
  !m.esclusoPerDestinazione &&
  match m.tipo with
  | .imbarcazione => m.lunghezzaCm > 750
  | .aeromobile => m.pesoDecolloKg > 1550
  | .veicolo => m.cilindrataCc > 48 || m.potenzaDecimiKw > 72

def mezzoNuovo (m : Mezzo) : Bool :=
  mezzoDiTrasporto m &&
  !(match m.tipo with
    | .veicolo => m.kmPercorsi > 6000 && m.mesiDaImmatricolazione > 6
    | .imbarcazione => m.oreNavigazione > 100 && m.mesiDaImmatricolazione > 3
    | .aeromobile => m.oreVolo > 40 && m.mesiDaImmatricolazione > 3)

theorem mezzoNuovo_ex :
    mezzoNuovo { tipo := .veicolo, cilindrataCc := 125, kmPercorsi := 5000, mesiDaImmatricolazione := 12 } = true ∧
    mezzoNuovo { tipo := .veicolo, cilindrataCc := 125, kmPercorsi := 7000, mesiDaImmatricolazione := 7 } = false := by
  decide

/-- Kinds of product for excise purposes. -/
inductive Prodotto
  | energetico | alcole | bevandaAlcolica | tabacchiLavorati
  | gasViaSistemaUE
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_iva 8 5
Excise goods are energy products, alcohol, alcoholic beverages and
manufactured tobacco, «escluso il gas fornito mediante un sistema di gas
naturale situato nel territorio dell'Unione europea». -/
def soggettoAccisa : Prodotto → Bool
  | .energetico | .alcole | .bevandaAlcolica | .tabacchiLavorati => true
  | _ => false

/-- Facts for the exclusions of art. 8 c. 6. -/
structure FattiEsclusioneIntra where
  /-- a) goods for appraisal/processing returned to the principal in the
  origin state, or temporarily used for services / eligible for full
  temporary admission -/
  perizieOTemporaneo : Bool := false
  /-- b) goods installed or assembled by the supplier -/
  installazione : Bool := false
  /-- c) buyer is a non-taxable art. 3 c. 4 entity, a taxable person with
  wholly non-deductible tax (art. 56 c. 2), or an art. 133 farmer not opting -/
  soggettoSottosoglia : Bool := false
  mezzoNuovoOAccisa : Bool := false
  /-- intra-EU acquisitions plus art. 16 c. 3 purchases, net of IVA, new
  means of transport and excise goods: previous calendar year -/
  acquistiAnnoPrecedente : Euro := 0
  /-- same, current year up to and including this purchase -/
  acquistiAnnoInCorso : Euro := 0
  /-- has opted under c. 7 -/
  opzione : Bool := false
  /-- d) gas through the EU system, electricity, heat or cold via networks -/
  gasEnergiaReti : Bool := false
  /-- e) supplier enjoys the small-business exemption in its state -/
  cedenteFranchigia : Bool := false

/-- @fonte tu_iva 8 6
«Non costituiscono acquisti intraunionali» a)–e); for c) the threshold is
10,000 euro in the previous year «e fino a quando, nell'anno in corso, tale
limite non è superato», unless the option of c. 7 was exercised. -/
def nonAcquistoIntra (f : FattiEsclusioneIntra) : Bool :=
  f.perizieOTemporaneo || f.installazione || f.gasEnergiaReti || f.cedenteFranchigia ||
    (f.soggettoSottosoglia && !f.mezzoNuovoOAccisa && !f.opzione &&
      f.acquistiAnnoPrecedente ≤ 1000000 && f.acquistiAnnoInCorso ≤ 1000000)

/-- @fonte tu_iva 8 7
The option takes effect from 1 January of the current year if made in the
previous year's return, otherwise from when it is exercised; in both cases the
year of effect is the calendar year `annoEsercizio` in which it is made. It
binds «fino al compimento del biennio successivo all'anno nel corso del quale
è esercitata», while the conditions last. Revocation (in the annual return,
or by registered letter for non-taxable entities) takes effect «dall'anno in
corso». Returns whether the option is effective in year `anno`.
@parziale year granularity: the in-year starting moment is not modelled -/
def opzioneEfficace (annoEsercizio anno : Nat) (annoRevoca : Option Nat)
    (presuppostiPermangono : Bool) : Bool :=
  presuppostiPermangono && anno ≥ annoEsercizio &&
    match annoRevoca with
    | none => true
    | some r => anno < max r (annoEsercizio + 3)

/-- @fonte tu_iva 8 8
No tax on an intra-EU acquisition in Italy by a taxable person of another
member state, of goods bought in another state and shipped to its Italian
customers (taxable persons or art. 3 c. 4 entities liable for intra-EU
acquisitions) designated to pay the tax on the supply (triangulation). -/
def triangolazioneEsente (acquirenteSoggettoAltroStato beniAcquistatiAltroStato
    speditiAiCessionariItaliani cessionarioDesignato : Bool) : Bool :=
  acquirenteSoggettoAltroStato && beniAcquistatiAltroStato && speditiAiCessionariItaliani &&
    cessionarioDesignato

/-- @fonte tu_iva 8 9
Intra-EU acquisitions by undisclosed commission agents are made «in proprio». -/
def acquirenteEffettivoCommissionario (commissionarioSenzaRappresentanza : Bool) : String :=
  if commissionarioSenzaRappresentanza then "commissionario" else "committente"

/-! ## Art. 9 — Call-off stock -/

/-- Facts on a call-off stock transfer into Italy. Days count from arrival. -/
structure CallOff where
  /-- a) shipped to be later supplied to a taxable person entitled to buy
  under a pre-existing agreement -/
  accordoPreesistente : Bool
  /-- b) the sender has no seat or stabile organizzazione in Italy -/
  mittenteNonStabilito : Bool
  /-- c) the recipient is VAT-identified in Italy and known at departure -/
  destinatarioIdentificatoNoto : Bool

/-- @fonte tu_iva 9 1
No intra-EU acquisition by the sender if conditions a)–c) hold. -/
def regimeCallOff (c : CallOff) : Bool :=
  c.accordoPreesistente && c.mittenteNonStabilito && c.destinatarioIdentificatoNoto

/-- What happened to the goods within the twelve months after arrival. -/
inductive EventoCallOff
  /-- bought by the recipient or its c. 5 substitute on day `g` -/
  | acquistoDestinatario (g : Nat)
  /-- nothing within twelve months -/
  | nessuno
  /-- one condition of c. 1 failed on day `g` -/
  | vienemenoCondizione (g : Nat)
  /-- supplied to another person on day `g` -/
  | cessioneAltro (g : Nat)
  /-- shipped to another state (not the origin) on day `g` -/
  | speditoAltroStato (g : Nat)
  /-- destroyed, stolen or lost (or ascertained) on day `g` -/
  | distruzione (g : Nat)
  /-- returned to the origin state on day `g`, return recorded in the art. 101 c. 5 register -/
  | rispedizione (g : Nat) (annotata : Bool)

/-- Who makes the intra-EU acquisition and when (day after arrival). -/
inductive EsitoCallOff
  | acquistoDestinatario (g : Nat)
  | acquistoMittente (g : Nat)
  | nessunAcquisto
  deriving DecidableEq, Repr

/-- Twelve months after arrival, as days (an input fixed by the calendar). -/
abbrev GiorniDodiciMesi := Nat

/-- @fonte tu_iva 9 2
If the c. 1 conditions hold, the acquisition is made by the recipient (or
its c. 5 substitute), provided the goods are bought «entro dodici mesi» of
arrival. -/
def esitoAcquistoTempestivo (dodici g : Nat) : Option EsitoCallOff :=
  if g ≤ dodici then some (.acquistoDestinatario g) else none

/-- @fonte tu_iva 9 3
The sender makes an art. 8 c. 3 a) acquisition: a) the day after the twelve
months if unsold; b) when a c. 1 condition fails; c) before a supply to
another person; d) before shipment to another state; e) on destruction,
theft or loss. (The "before" moments are rendered as the event day.) -/
def esitoCallOff (dodici : GiorniDodiciMesi) : EventoCallOff → EsitoCallOff
  | .acquistoDestinatario g =>
      if g ≤ dodici then .acquistoDestinatario g else .acquistoMittente (dodici + 1)
  | .nessuno => .acquistoMittente (dodici + 1)
  | .vienemenoCondizione g | .cessioneAltro g | .speditoAltroStato g | .distruzione g =>
      if g ≤ dodici then .acquistoMittente g else .acquistoMittente (dodici + 1)
  | .rispedizione g annotata =>
      if g ≤ dodici && annotata then .nessunAcquisto else .acquistoMittente (min g (dodici + 1))

/-- @fonte tu_iva 9 4
No acquisition for unsold goods returned to the origin state within twelve
months, if the recipient (or its substitute) records the return in the art.
101 c. 5 register. -/
def rispedizioneSenzaAcquisto (dodici g : Nat) (annotata : Bool) : Bool :=
  esitoCallOff dodici (.rispedizione g annotata) == .nessunAcquisto

/-- @fonte tu_iva 9 5
A person who replaces the recipient within twelve months makes the
acquisition, if all other c. 1 conditions hold at substitution and the sender
records the substitution in the art. 101 c. 5 register. -/
def sostituzioneValida (dodici giornoSostituzione : Nat) (altreCondizioni annotataDalMittente : Bool) : Bool :=
  giornoSostituzione ≤ dodici && altreCondizioni && annotataDalMittente

theorem callOff_ex : esitoCallOff 365 .nessuno = .acquistoMittente 366 ∧
    esitoCallOff 365 (.acquistoDestinatario 100) = .acquistoDestinatario 100 := by decide

/-! ## Art. 10 — Prestazioni di servizi -/

/-- @fonte tu_iva 10 1
Services: supplies for consideration under contracts of work, contract,
carriage, mandate, forwarding, agency, brokerage, deposit, and in general
obligations to do, not to do or to permit, whatever their source. -/
def prestazioneC1 (verso corrispettivo obbligazioneFareNonFarePermettere : Bool) : Bool :=
  verso && corrispettivo && obbligazioneFareNonFarePermettere

/-- Services of art. 10 c. 2 (if for consideration). -/
inductive ServizioAssimilato
  | a_locazioneNoleggio | b_dirittiAutoreBrevettiMarchi | c_prestitiDenaroTitoli
  | d_somministrazioneAlimenti | e_cessioneContratti
  /-- deposits with banks or the State, also on current account (c) second sentence) -/
  | c_depositoBancario
  deriving DecidableEq, Repr

/-- @fonte tu_iva 10 2
Items a)–e), if made for consideration, are services; under c), deposits with
banks or State administrations are not loans. -/
def servizioC2 (s : ServizioAssimilato) (corrispettivo : Bool) : Bool :=
  corrispettivo && s != .c_depositoBancario

/-- Facts on a free or private-use service for art. 10 c. 3. -/
structure ServizioGratuito where
  /-- input tax on related purchases is deductible -/
  imposteAcquistiDetraibile : Bool
  valore : Euro
  /-- for personal/family use or free for non-business purposes -/
  usoPersonaleOGratuito : Bool
  /-- canteen, transport, educational, recreational, social and health services for staff -/
  serviziPersonale : Bool := false
  /-- advertising for non-profit or Third-sector entities (not social
  enterprises in company form), or public-interest messages requested by the State -/
  pubblicitaSociale : Bool := false
  /-- c. 6 case (cars with art. 58 deduction, mobile phones) -/
  esclusoC6 : Bool := false

/-- @fonte tu_iva 10 3
First period: if input tax is deductible, each operation «di valore superiore
a 50 euro» for personal use or free for non-business purposes is a service,
except staff services and social advertising; c. 6 excludes some goods. -/
def servizioGratuitoImponibile (s : ServizioGratuito) : Bool :=
  s.imposteAcquistiDetraibile && s.valore > 5000 && s.usoPersonaleOGratuito &&
    !s.serviziPersonale && !s.pubblicitaSociale && !s.esclusoC6

/-- @fonte tu_iva 10 3
Second and third periods: assignments to members (art. 5 c. 2 f)) are
services when they concern c. 2 a), b), e); services through undisclosed
agents count also between principal and agent. -/
def assegnazioneComeServizio (s : ServizioAssimilato) : Bool :=
  s == .a_locazioneNoleggio || s == .b_dirittiAutoreBrevettiMarchi || s == .e_cessioneContratti

def mandatarioSenzaRappresentanza (rapportoMandanteMandatario : Bool) : Bool := rapportoMandanteMandatario

/-- Operations excluded by art. 10 c. 4. -/
inductive NonServizio
  /-- a) copyright transfers by authors or heirs, except works under art. 2
  nn. 5)–6) l. 633/1941 and works used for commercial advertising -/
  | a_dirittiAutoreAutori (opereArchitetturaFotografiaOPubblicita : Bool)
  | b_prestitiObbligazionari
  /-- c) transfers of contracts under art. 5 c. 3 a)–c) -/
  | c_cessioneContrattiArt5
  /-- d) transfers of art. 5 c. 3 e) -/
  | d_fusioniScissioni
  /-- e) agency/brokerage on copyright (except a) works) and copyright protection -/
  | e_mandatoDirittiAutore (opereA : Bool)
  | f_mandatoPrestitiObbligazionari
  | g_commissionariMandatari

/-- @fonte tu_iva 10 4
«Non sono considerate prestazioni di servizi» a)–g). -/
def nonServizio : NonServizio → Bool
  | .a_dirittiAutoreAutori eccezione => !eccezione
  | .e_mandatoDirittiAutore opereA => !opereA
  | _ => true

/-- Issuers of free tickets under art. 10 c. 5. -/
inductive EmittenteOmaggio | organizzatore | coni | ministeroAgricoltura | aciEAltriNazionali
  deriving DecidableEq, Repr

/-- @fonte tu_iva 10 5
Shows of table C to holders of free tickets are not services, within the
quota and rules of the four-yearly ministerial decree; for organisers, «nel
limite massimo del 5 per cento dei posti del settore». -/
def omaggioNonImponibile (e : EmittenteOmaggio) (entroContingenteDM : Bool)
    (omaggiSettore postiSettore : Nat) : Bool :=
  entroContingenteDM &&
    match e with
    | .organizzatore => omaggiSettore * 100 ≤ postiSettore * 5
    | _ => true

/-- @fonte tu_iva 10 6
c. 3 first period does not apply to private use or free provision to staff of
a) road vehicles whose input tax was deducted at the art. 58 c. 1 c)
percentage; b) mobile terminals and services when the deducted share did not exceed the
share of use for purposes other than those of art. 56 c. 4 second period
(i.e. the business-use share). -/
def esclusoC6 (veicoloDetrazioneArt58c1c : Bool) (cellulare : Bool)
    (quotaDetrattaPct quotaUsoImpresaPct : Nat) : Bool :=
  veicoloDetrazioneArt58c1c || (cellulare && quotaDetrattaPct ≤ quotaUsoImpresaPct)

/-- @fonte tu_iva 10 7
Contributions imposed by land-reclamation consortia and overheads of public
works concessions are not consideration for commercial services. -/
def contributoConsorzioBonificaCorrispettivo : Bool := false

end LeanLeggi.Codice.Iva
