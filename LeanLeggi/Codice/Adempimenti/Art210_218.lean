import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 210–218
Digital platform reporting (DAC7): definitions and due diligence.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 210 -/

/-- @fonte tu_adempimenti 210 1
Artt. 210–224 govern the exchange of the art. 220 information collected by
reporting platform operators, between the Agenzia and the authorities of
Member States and of non-EU jurisdictions with a qualifying agreement
(art. 211 c. 1 g)). -/
def controparteDAC7 (statoUE accordoQualificante : Bool) : Bool := statoUE || accordoQualificante

/-! ## Art. 211 — Definizioni -/

/-- Kinds of relevant activity (lett. h)). -/
inductive AttivitaPertinente
  | locazioneImmobili | serviziPersonali | venditaBeni | noleggioTrasporto
  deriving DecidableEq, Repr

/-- Functions of a software. -/
structure Software where
  accessibileUtenti : Bool
  collegaVenditoriAUtenti : Bool
  /-- the only function is one of 1)–3): payment processing, listing/advertising, redirection -/
  soloPagamentiOCatalogoORedirect : Bool

/-- @fonte tu_adempimenti 211 1 a
Platform: software accessible to users connecting sellers with other users
to carry out a relevant activity (including collection and payment
arrangements), excluding software that only processes payments, lists or
advertises, or redirects users. -/
def piattaforma (s : Software) : Bool :=
  s.accessibileUtenti && s.collegaVenditoriAUtenti && !s.soloPagamentiOCatalogoORedirect

/-- Facts on a platform operator. -/
structure Gestore where
  /-- contracts with sellers to make the platform available (lett. b)) -/
  contrattoConVenditori : Bool
  /-- has shown annually from the start that the business model excludes reportable sellers (lett. c)) -/
  dimostratoAssenzaVenditori : Bool
  residenteItalia : Bool
  costituitoLeggeItaliana : Bool
  sedeDirezioneItalia : Bool
  stabileOrgItalia : Bool
  /-- qualified non-EU platform operator (lett. e)) -/
  qualificatoNonUE : Bool
  /-- facilitates relevant activities of reportable sellers or rental of property in Italy -/
  facilitaVenditoriOImmobiliItalia : Bool

/-- @fonte tu_adempimenti 211 1 b
@fonte tu_adempimenti 211 1 c
@fonte tu_adempimenti 211 1 d
Reporting platform operator: an operator (contract with sellers), not
excluded, that is 1) resident in Italy, or incorporated under Italian law,
or managed in Italy, or with an Italian PE and not qualified non-EU; or 2)
none of these, but facilitating activities of reportable sellers or rental
of Italian property, and not qualified non-EU. -/
def gestoreConObbligo (g : Gestore) : Bool :=
  g.contrattoConVenditori && !g.dimostratoAssenzaVenditori &&
  (g.residenteItalia || g.costituitoLeggeItaliana || g.sedeDirezioneItalia ||
     (g.stabileOrgItalia && !g.qualificatoNonUE) ||
   (!g.residenteItalia && !g.costituitoLeggeItaliana && !g.sedeDirezioneItalia && !g.stabileOrgItalia &&
     g.facilitaVenditoriOImmobiliItalia && !g.qualificatoNonUE))

/-- @fonte tu_adempimenti 211 1 e
Qualified non-EU operator: facilitates only relevant activities that are
qualified relevant activities, and is resident in (or incorporated under the
laws of) a qualified non-EU jurisdiction.
@parziale the text of lett. e) is truncated after point 1) and lett. f) is missing -/
def qualificatoNonUE (tutteQualificate residenteGiurisdizioneQualificata
    costituitoGiurisdizioneQualificata : Bool) : Bool :=
  tutteQualificate && (residenteGiurisdizioneQualificata || costituitoGiurisdizioneQualificata)

/-- @fonte tu_adempimenti 211 1 g
Effective qualifying agreement: an agreement with a non-EU jurisdiction
requiring automatic exchange of information equivalent to art. 220,
confirmed by an implementing act under art. 8-bis-quater(7) dir. 2011/16.
@parziale the head of lett. g) is lost in the corrupted text -/
def accordoQualificanteEffettivo (scambioEquivalenteArt220 attoEsecuzione : Bool) : Bool :=
  scambioEquivalenteArt220 && attoEsecuzione

/-- A unit of activity carried out through a platform. -/
structure Operazione where
  tipo : AttivitaPertinente
  /-- performed for consideration -/
  aTitoloOneroso : Bool
  /-- seller acts as employee of the operator or of a related entity -/
  venditoreDipendente : Bool
  /-- consideration net of fees, commissions and taxes withheld, if known or reasonably knowable -/
  corrispettivoNetto : Euro
  /-- for rentals: listed property identifier -/
  proprieta : Option String := none

/-- @fonte tu_adempimenti 211 1 h
Relevant activity: carried out for consideration, not by a seller who is an
employee of the operator or a related entity, in one of the four kinds. -/
def attivitaPertinente (o : Operazione) : Bool := o.aTitoloOneroso && !o.venditoreDipendente

/-- @fonte tu_adempimenti 211 1 i
Qualified relevant activity: covered by automatic exchange under an
effective qualifying agreement. -/
def attivitaQualificata (coperteDaAccordo : List AttivitaPertinente) (a : AttivitaPertinente) : Bool :=
  coperteDaAccordo.contains a

/-- @fonte tu_adempimenti 211 1 l
Consideration: compensation in any form, net of fees, commissions or taxes
withheld or charged by the operator, paid or credited to a seller, whose
amount is known or reasonably knowable. -/
def corrispettivo (lordo trattenute : Euro) (conoscibile : Bool) : Option Euro :=
  if conoscibile then some (lordo - trattenute) else none

/-- @fonte tu_adempimenti 211 1 m
Personal service: time- or task-based work by one or more persons, at a
user's request, online or physically offline after facilitation. -/
def servizioPersonale (basatoSuDurataOCompiti suRichiestaUtente facilitatoDaPiattaforma : Bool) : Bool :=
  basatoSuDurataOCompiti && suRichiestaUtente && facilitatoDaPiattaforma

/-- A seller during the reportable period. -/
structure Venditore where
  personaFisica : Bool
  registratoNelPeriodo : Bool
  svolgeAttivitaPertinente : Bool
  /-- provided an activity or was paid/credited consideration in the period -/
  attivoNelPeriodo : Bool
  residenteItalia : Bool
  haLocatoImmobiliItalia : Bool
  entitaStatale : Bool
  quotataOCollegataQuotata : Bool
  /-- rental activities per listed property in the period -/
  locazioniPerProprieta : List Nat
  /-- number of sales of goods in the period, and total consideration -/
  numeroVendite : Nat
  corrispettivoVendite : Euro

/-- @fonte tu_adempimenti 211 1 n
@fonte tu_adempimenti 211 1 o
Seller: user registered in the period carrying on a relevant activity;
active seller: provides an activity or is paid consideration in the period. -/
def venditore (v : Venditore) : Bool := v.registratoNelPeriodo && v.svolgeAttivitaPertinente
def venditoreAttivo (v : Venditore) : Bool := venditore v && v.attivoNelPeriodo

/-- @fonte tu_adempimenti 211 1 q
Excluded seller: 1) a governmental entity; 2) a listed entity or related to
one; 3) an entity with more than 2,000 rentals of one listed property;
4) fewer than 30 sales of goods with total consideration not above 2,000
euro. -/
def venditoreEscluso (v : Venditore) : Bool :=
  (!v.personaFisica && v.entitaStatale) ||
  (!v.personaFisica && v.quotataOCollegataQuotata) ||
  (!v.personaFisica && v.locazioniPerProprieta.any (· > 2000)) ||
  (v.numeroVendite < 30 && v.corrispettivoVendite ≤ 200000)

/-- @fonte tu_adempimenti 211 1 p
Reportable seller: active, not excluded, resident in Italy or having let
property located there. -/
def venditoreDaComunicare (v : Venditore) : Bool :=
  venditoreAttivo v && !venditoreEscluso v && (v.residenteItalia || v.haLocatoImmobiliItalia)

def venditoreEsempio : Venditore :=
  { personaFisica := true, registratoNelPeriodo := true, svolgeAttivitaPertinente := true
    attivoNelPeriodo := true, residenteItalia := true, haLocatoImmobiliItalia := false
    entitaStatale := false, quotataOCollegataQuotata := false, locazioniPerProprieta := []
    numeroVendite := 29, corrispettivoVendite := 200000 }

theorem piccolo_venditore_escluso : venditoreEscluso venditoreEsempio = true := by decide

/-- @fonte tu_adempimenti 211 1 r
Entity: a legal person or legal arrangement (company, partnership, trust,
foundation). -/
inductive Entita | societaCapitali | societaPersone | trust | fondazione | altraPersonaGiuridica
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 211 1 s
Related entities: one controls the other or both are under common control;
control = «possesso diretto o indiretto di piu' del 50 per cento dei diritti
di voto e del valore» (both conditions, each direct or indirect). Indirect
ownership is tested «moltiplicando le percentuali delle partecipazioni
attraverso i livelli successivi»; a holder of more than 50% of the votes is
treated as holding 100% of them. A chain is the list of percentages from the
holder down to the target, a direct holding being a one-element chain. -/
def quotaIndiretta (catena : List Nat) : Nat :=
  catena.foldl (fun acc p => acc * p / 100) 100

/-- Votes through a chain: at each tier a majority of votes counts as 100%. -/
def votiIndiretti (catena : List Nat) : Nat :=
  catena.foldl (fun acc p => let p' := if p > 50 then 100 else p; acc * p' / 100) 100

def controllo (catenaVoti catenaValore : List Nat) : Bool :=
  votiIndiretti catenaVoti > 50 && quotaIndiretta catenaValore > 50

def entitaCollegate (aControllaB bControllaA controlloComune : Bool) : Bool :=
  aControllaB || bControllaA || controlloComune

theorem controllo_indiretto_voti : controllo [60, 60] [80, 70] = true := by decide
theorem controllo_valore_moltiplicato : controllo [60, 60] [70, 70] = false := by decide

/-- @fonte tu_adempimenti 211 1 t
Governmental entity: a government, any political subdivision, or any
agency or instrumentality wholly owned by them. -/
def entitaStatale (governoOSuddivisione : Bool) (quotaPubblica : Nat) : Bool :=
  governoOSuddivisione || quotaPubblica == 100

/-- @fonte tu_adempimenti 211 1 u
@fonte tu_adempimenti 211 1 v
@fonte tu_adempimenti 211 1 cc
@fonte tu_adempimenti 211 1 dd
Identifiers: NIF (or equivalent), VAT number, financial account identifier;
«beni»: any tangible good. -/
structure Identificativi where
  nif : Option String
  partitaIva : Option String
  contoFinanziario : Option String

def bene (materiale : Bool) : Bool := materiale

/-- @fonte tu_adempimenti 211 1 z
Primary address: residence or, if unavailable, domicile for a natural
person; registered office for an entity. -/
def indirizzoPrincipale (personaFisica : Bool) (residenza domicilio sede : Option String) : Option String :=
  if personaFisica then residenza <|> domicilio else sede

/-- @fonte tu_adempimenti 211 1 aa
Reportable period: the calendar year for which the report is made. -/
def periodoComunicazione (anno : Int) : Data × Data := (⟨anno, 1, 1⟩, Data.fineAnno anno)

/-- @fonte tu_adempimenti 211 1 bb
Listed property: all units at the same postal address, of the same owner,
offered for rent on a platform by the same seller. Key of a listed
property. -/
def chiaveProprieta (indirizzo proprietario venditore : String) : String × String × String :=
  (indirizzo, proprietario, venditore)

/-- @fonte tu_adempimenti 211 1 ee
Joint audit: administrative enquiry conducted jointly by two or more
Member States' authorities on taxpayers of common interest. -/
def verificaCongiunta (numeroStati : Nat) (interesseComune : Bool) : Bool := numeroStati ≥ 2 && interesseComune

/-- @fonte tu_adempimenti 211 1 ff
Identification service: electronic process made available free of charge
by a Member State or the Union to establish identity and tax residence. -/
def servizioIdentificazione (gratuito messoDaStatoOUnione : Bool) : Bool := gratuito && messoDaStatoOUnione

/-! ## Art. 212 — Venditori esclusi -/

/-- Source of information for an exclusion test. -/
inductive FonteVerifica | pubblica | confermaVenditore | datiGestore
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 212 1
@fonte tu_adempimenti 212 2
@fonte tu_adempimenti 212 3
Due diligence to identify excluded sellers: for 211 q) 1)–2) on public
information or the seller's confirmation; for 3)–4) on the operator's own
data. `numero` = point of lett. q). -/
def fonteAmmessaEsclusione (numero : Nat) (f : FonteVerifica) : Bool :=
  if numero ≤ 2 then f == .pubblica || f == .confermaVenditore else f == .datiGestore

/-! ## Art. 213 — Venditori da comunicare -/

/-- Data items on sellers. -/
inductive DatoVenditore
  | nomeCognome | ragioneSociale | indirizzoPrincipale | nif | luogoNascita | partitaIva
  | dataNascita | numeroRegistrazione | stabileOrgUE
  deriving DecidableEq, Repr

/-- Circumstances for derogations (cc. 3–4). -/
structure CircostanzeVenditore where
  confermaServizioIdentificazione : Bool
  statoNonRilasciaNif : Bool
  statoNonConsenteNif : Bool
  partitaIvaDisponibile : Bool
  haNif : Bool
  /-- c. 4 a): the State of residence issues no business registration number -/
  statoNonRilasciaNumeroRegistrazione : Bool := false

/-- @fonte tu_adempimenti 213 1 a
@fonte tu_adempimenti 213 1 b
@fonte tu_adempimenti 213 1 c
@fonte tu_adempimenti 213 1 d
@fonte tu_adempimenti 213 1 e
@fonte tu_adempimenti 213 2 a
@fonte tu_adempimenti 213 2 b
@fonte tu_adempimenti 213 2 c
@fonte tu_adempimenti 213 2 d
@fonte tu_adempimenti 213 2 e
@fonte tu_adempimenti 213 2 f
@fonte tu_adempimenti 213 3
@fonte tu_adempimenti 213 4
Information to collect for each non-excluded seller: natural persons a)–e)
(NIF or, without NIF, place of birth; VAT number if available); entities
a)–f). With confirmation through an identification service only the name
(c. 1 a) / c. 2 a)) is needed (c. 3); NIF and business registration number
are not needed where the State does not issue them or (NIF) does not allow
their collection (c. 4); c. 4 lifts only the NIF, not the fallback of c. 1
c): a natural person whose NIF is not collected gives the place of birth. -/
def datiDaAcquisire (personaFisica : Bool) (c : CircostanzeVenditore) : List DatoVenditore :=
  let nifEsente := c.statoNonRilasciaNif || c.statoNonConsenteNif
  if personaFisica then
    if c.confermaServizioIdentificazione then [.nomeCognome] else
    [.nomeCognome, .indirizzoPrincipale] ++
      (if c.haNif && !nifEsente then [.nif] else [.luogoNascita]) ++
      (if c.partitaIvaDisponibile then [.partitaIva] else []) ++ [.dataNascita]
  else
    if c.confermaServizioIdentificazione then [.ragioneSociale] else
    [.ragioneSociale, .indirizzoPrincipale] ++ (if nifEsente then [] else [.nif]) ++
      (if c.partitaIvaDisponibile then [.partitaIva] else []) ++
      (if c.statoNonRilasciaNumeroRegistrazione then [] else [.numeroRegistrazione]) ++ [.stabileOrgUE]

/-- How reliability of the data is checked (cc. 5–7). -/
inductive MetodoAffidabilita
  | archiviEInterfacceGratuite  -- c. 5
  | soloArchiviElettronici      -- c. 6, for pre-existing sellers under art. 216 c. 2
  | documentiIndipendenti       -- c. 7, after a Member State flags inaccuracy
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 213 5
@fonte tu_adempimenti 213 6
@fonte tu_adempimenti 213 7 a
@fonte tu_adempimenti 213 7 b
Reliability: own records and free electronic interfaces of a Member State
or the Union to check NIF and VAT number (c. 5); for sellers under art. 216
c. 2, electronically searchable records only (c. 6); if a Member State's
answer gives reason to believe data are inaccurate, the operator asks the
seller to correct them with independent evidence such as a valid State ID
or a recent tax residence certificate (c. 7). -/
def metodoAffidabilita (venditorePreesistente segnalazioneInesattezza : Bool) : MetodoAffidabilita :=
  if segnalazioneInesattezza then .documentiIndipendenti
  else if venditorePreesistente then .soloArchiviElettronici
  else .archiviEInterfacceGratuite

/-! ## Art. 214 — Stato di residenza -/

/-- @fonte tu_adempimenti 214 1
@fonte tu_adempimenti 214 2
@fonte tu_adempimenti 214 3
@fonte tu_adempimenti 214 4
Seller resident in the State of the primary address; also in the State
issuing its NIF if different; also where its PE is located; also in each
State confirmed by an identification service. -/
def statiResidenza (indirizzo : String) (statoNif : Option String) (statiSO : List String)
    (confermati : List String) : List String :=
  let base := [indirizzo] ++ statoNif.toList ++ statiSO ++ confermati
  base.foldl (fun acc s => if acc.contains s then acc else acc ++ [s]) []

/-! ## Art. 215 — Immobili -/

/-- @fonte tu_adempimenti 215 1
@fonte tu_adempimenti 215 2
For rentals: the address of each listed property and, if available, its
land-registry number; for entities with more than 2,000 rentals of a listed
property, evidence that it belongs to the same owner. Returns
(cadastral number to collect?, ownership evidence required?). -/
def obblighiImmobili (catastoDisponibile : Bool) (entita : Bool) (locazioniProprieta : Nat) : Bool × Bool :=
  (catastoDisponibile, entita && locazioniProprieta > 2000)

/-! ## Art. 216 — Termini -/

/-- @fonte tu_adempimenti 216 1
@fonte tu_adempimenti 216 2
Due diligence by 31 December of the reportable period; for sellers already
registered at 26 March 2023, or when the operator first became reporting,
by 31 December of the second reportable period. -/
def termineAdeguataVerifica (periodo : Int) (preesistente : Bool) (primoPeriodo : Int) : Data :=
  if preesistente then Data.fineAnno (primoPeriodo + 1) else Data.fineAnno periodo

/-- @fonte tu_adempimenti 216 3 a
@fonte tu_adempimenti 216 3 b
The operator may rely on earlier due diligence if the art. 213 data were
collected and verified or confirmed in the last 36 months and it has no
reason to believe them unreliable or inaccurate. -/
def puoRiutilizzare (verificaPrecedente oggi : Data) (motivoInattendibilita : Bool) : Bool :=
  Data.le oggi (verificaPrecedente.addMesi 36) && !motivoInattendibilita

/-! ## Artt. 217–218 -/

/-- @fonte tu_adempimenti 217 1
The operator «puo' scegliere» to apply the procedures only to active
sellers. -/
def soggettoAProcedure (v : Venditore) (sceltaSoloAttivi : Bool) : Bool :=
  venditore v && (!sceltaSoloAttivi || venditoreAttivo v)

/-- @fonte tu_adempimenti 218 1
The operator may entrust due diligence to a third-party provider or another
operator, but «la responsabilita' … rimane in capo al gestore». Returns the
responsible party. -/
def responsabileAdeguataVerifica (_affidataATerzi : Bool) : String := "gestore con obbligo di comunicazione"

/-!
@nonnormativo tu_adempimenti 210 2 delegation to MEF decree of due diligence and exchange rules for qualifying agreements
-/

end LeanLeggi.Codice.Adempimenti.ParteB
