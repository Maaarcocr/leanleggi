import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 264–268
Fiscal domicile; notification of tax acts (messi, post, abroad, EU
assistance, digital domicile).
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 264 — Domicilio fiscale -/

/-- Facts for the fiscal domicile of a natural person. -/
structure FattiDomicilioPF where
  residente : Bool
  comuneAnagrafe : Option String
  /-- income produced per municipality (for non-residents) -/
  redditiPerComune : List (String × Euro)
  /-- Italian citizen resident abroad for public service, or deemed resident (art. 2 c. 3 TU redditi) -/
  servizioPAoResidenzaPresunta : Bool
  ultimaResidenza : Option String

/-- @fonte tu_adempimenti 264 1
@fonte tu_adempimenti 264 2
Every subject is domiciled in an Italian municipality. Residents: the
municipality of the anagrafe; non-residents: where the income was produced
(the highest if several); public servants abroad and deemed residents: the
last municipality of residence. -/
def domicilioPF (f : FattiDomicilioPF) : Option String :=
  if f.servizioPAoResidenzaPresunta then f.ultimaResidenza
  else if f.residente then f.comuneAnagrafe
  else (f.redditiPerComune.foldl (fun (acc : Option (String × Euro)) p =>
          match acc with
          | none => some p
          | some q => if p.2 > q.2 then some p else some q) none).map (·.1)

/-- @fonte tu_adempimenti 264 3
Other subjects: registered office; failing that, administrative office;
then secondary office or PE; then where they mainly operate. -/
def domicilioEnte (sedeLegale sedeAmministrativa sedeSecondariaOSO attivitaPrevalente : Option String) :
    Option String :=
  sedeLegale <|> sedeAmministrativa <|> sedeSecondariaOSO <|> attivitaPrevalente

/-- @fonte tu_adempimenti 264 4
Acts, contracts and returns filed with tax offices state the parties'
municipality of fiscal domicile; the address only where expressly required. -/
def indicazioniDomicilio (indirizzoRichiesto : Bool) : List String :=
  ["comune di domicilio fiscale"] ++ (if indirizzoRichiesto then ["indirizzo"] else [])

/-- @fonte tu_adempimenti 264 5
Changes of domicile take effect from the sixtieth day after they occur. -/
def effettoVariazioneDomicilio (evento : Data) : Data := evento.addGiorni 60

/-! ## Art. 265 — Domicilio stabilito dall'amministrazione -/

/-- Who decides a domicile measure. -/
inductive OrganoDomicilio | direzioneRegionale | divisioneContribuenti
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 265 1
@fonte tu_adempimenti 265 2
The administration may set the domicile where the person continuously
carries on the main activity (entities: administrative office), or, on
reasoned application in particular circumstances, in another municipality. -/
def domicilioStabilito (personaFisica : Bool) (attivitaPrincipale sedeAmministrativa : String)
    (istanzaAccolta : Option String) : String :=
  match istanzaAccolta with
  | some c => c
  | none => if personaFisica then attivitaPrincipale else sedeAmministrativa

/-- @fonte tu_adempimenti 265 3
Competent: Direzione regionale (same region) or Divisione contribuenti
(other region); the measure is final, reasoned, notified and effective from
the period following notification. -/
def organoCompetenteDomicilio (stessaRegione : Bool) : OrganoDomicilio :=
  if stessaRegione then .direzioneRegionale else .divisioneContribuenti

def periodoEffettoDomicilio (annoNotifica : Int) : Int := annoNotifica + 1

/-- @fonte tu_adempimenti 265 4
Revocation or further changes: by measure of the office, effective from the
sixtieth day after notification; only revocation belongs to the original
body; revocation with a new change, to the regional or central body by
region. -/
def effettoRevocaDomicilio (notifica : Data) : Data := notifica.addGiorni 60

def organoRevoca (soloRevoca : Bool) (organoOriginario : OrganoDomicilio) (stessaRegione : Bool) : OrganoDomicilio :=
  if soloRevoca then organoOriginario else organoCompetenteDomicilio stessaRegione

/-! ## Art. 266 — Notificazioni -/

/-- Who performs the notification (c. 1 a)). -/
inductive Notificatore | messoComunale | messoSpeciale | altro
  deriving DecidableEq, Repr

/-- A notification by messo. -/
structure NotificaMesso where
  notificatore : Notificatore
  /-- b) consignee signed, or reasons for not signing recorded -/
  firmaOMotivi : Bool
  consegnatarioEDestinatario : Bool
  /-- c) sealed envelope, number, no hint of content, receipt, registered letter -/
  bustaSigillataERaccomandata : Bool
  inManiProprie : Bool
  /-- d) at the fiscal domicile (or elected domicile, e)) -/
  pressoDomicilio : Bool

/-- @fonte tu_adempimenti 266 1 a
@fonte tu_adempimenti 266 1 b
@fonte tu_adempimenti 266 1 c
@fonte tu_adempimenti 266 1 d
Notification under artt. 137 ff. c.p.c. with changes: by municipal or
special messengers (a); signature or reasons (b); for a consignee other
than the addressee, sealed envelope without hints of content, receipt and
registered-letter notice (c); at the fiscal domicile unless delivered in
person (d). -/
def notificaMessoValida (n : NotificaMesso) : Bool :=
  n.notificatore != .altro && n.firmaOMotivi &&
  (n.consegnatarioEDestinatario || n.bustaSigillataERaccomandata) &&
  (n.inManiProprie || n.pressoDomicilio)

/-- @fonte tu_adempimenti 266 1 e
@fonte tu_adempimenti 266 2
The taxpayer may elect domicile with a person or office in the municipality
of fiscal domicile, by registered letter or electronically; effective from
the thirtieth day after receipt. -/
def effettoElezioneDomicilio (ricevimento : Data) (stessoComune : Bool) : Option Data :=
  if stessoComune then some (ricevimento.addGiorni 30) else none

/-- @fonte tu_adempimenti 266 1 f
Where the taxpayer has no dwelling, office or business in the municipality,
the art. 140 c.p.c. notice is posted on the municipal board and notification
is complete, for appeal purposes, on the eighth day after posting. -/
def perfezionamentoAffissione (affissione : Data) : Data := affissione.addGiorni 8

/-- @fonte tu_adempimenti 266 1 g
A non-resident without elected domicile or fiscal representative may
communicate a foreign address; notifications are then by registered letter
with receipt (unless delivered in person). -/
def modalitaNonResidente (indirizzoEsteroComunicato : Bool) : Option String :=
  if indirizzoEsteroComunicato then some "raccomandata con avviso di ricevimento all'indirizzo estero" else none

/-- @fonte tu_adempimenti 266 1 h
Artt. 142, 143, 146, 150, 151 c.p.c. do not apply; art. 142 applies to
Italian citizens with a foreign residence known from AIRE. -/
def articoloCPCApplicabile (art : Nat) (cittadinoAIRE : Bool) : Bool :=
  if art == 142 then cittadinoAIRE else !([143, 146, 150, 151].contains art)

/-- @fonte tu_adempimenti 266 3
Address changes take effect for notifications from the thirtieth day after
the registry change or, for entities, after receipt of the VAT
declaration (artt. 68 and 70 TU IVA) or the tax code application. -/
def effettoVariazioneIndirizzo (evento : Data) : Data := evento.addGiorni 30

/-- Addresses available for a non-resident (c. 4). -/
structure IndirizziEsteri where
  aire : Option String
  sedeRegistroImprese : Option String
  indicatoNelleDomande : Option String

/-- @fonte tu_adempimenti 266 4
@fonte tu_adempimenti 266 5
For non-residents who have not communicated a foreign address or elected
domicile, notification by registered letter to the AIRE address or foreign
registered office; failing those, to the address given in tax code
applications; if unsuccessful, c. 1 f) posting. A communicated address takes
effect from the thirtieth day after receipt. -/
def indirizzoNotificaNonResidente (i : IndirizziEsteri) (comunicato : Option String) : Option String :=
  comunicato <|> i.aire <|> i.sedeRegistroImprese <|> i.indicatoNelleDomande

/-- @fonte tu_adempimenti 266 6
Postal notification is made on the date of dispatch; terms running from
notification start on the date of receipt. Returns (date for the
notifier, start of terms for the addressee). -/
def notificaPostale (spedizione ricezione : Data) : Data × Data := (spedizione, ricezione)

/-! ## Art. 267 — Assistenza UE -/

/-- @fonte tu_adempimenti 267 1
@fonte tu_adempimenti 267 2
@fonte tu_adempimenti 267 3
The administration may ask another Member State to notify acts on taxes of
art. 2 dir. 2011/16 under that State's rules; on request it notifies other
States' acts under Italian rules; it may also notify directly to a person
in another Member State under art. 266. -/
inductive ViaNotificaUE | tramiteAutoritaEstera | direttaArt266 | perContoAltroStato
  deriving DecidableEq, Repr

def regoleNotificaUE : ViaNotificaUE → String
  | .tramiteAutoritaEstera => "norme dello Stato interpellato"
  | .direttaArt266 => "articolo 266"
  | .perContoAltroStato => "norme nazionali per atti corrispondenti"

/-- @fonte tu_adempimenti 267 4
The request states the act's content, the addressee's name, address and
any identifying data. -/
def domandaNotificaCompleta (contenuto nome indirizzo : Bool) : Bool := contenuto && nome && indirizzo

/-- @fonte tu_adempimenti 267 5
The administration informs the requesting authority «immediatamente»,
stating the date of notification. -/
def informativaNotificaUE (dataNotifica : Option Data) : Bool := dataNotifica.isSome

/-! ## Art. 268 — Domicilio digitale -/

/-- Kind of addressee (c. 1). -/
inductive DestinatarioDigitale | pa | impresaOProfessionista | personaFisicaOEnteINAD | domicilioSpeciale
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 268 1 a
@fonte tu_adempimenti 268 1 b
@fonte tu_adempimenti 268 1 c
@fonte tu_adempimenti 268 1 d
@fonte tu_adempimenti 268 2
Acts may be sent directly by PEC/certified service (DPR 68/2005): to PAs at
the IPA address; to firms and professionals at INI-PEC (even if another
address is in INAD or IPA); to persons and private bodies at the INAD
professional address or the only one there; to those electing the special
digital domicile, there. The office may consult and extract addresses. -/
def indiceDomicilio : DestinatarioDigitale → String
  | .pa => "IPA"
  | .impresaOProfessionista => "INI-PEC"
  | .personaFisicaOEnteINAD => "INAD"
  | .domicilioSpeciale => "domicilio digitale speciale"

/-- Outcome of a failed digital notification. -/
inductive Ripiego | secondoTentativo | notificaOrdinaria | depositoInfoCamere | nessuno
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 268 3 a
@fonte tu_adempimenti 268 3 b
Mailbox full: second attempt at least seven days later; if still full, or
the address is invalid/inactive: ordinary notification (art. 266 and
c.p.c., not art. 149-bis) for a), c), d); for b), deposit in the
InfoCamere reserved area with notice published by the second day after
deposit for fifteen days and a registered letter. -/
def ripiego (d : DestinatarioDigitale) (tentativi : Nat) (saturo nonValido : Bool) : Ripiego :=
  if saturo && tentativi < 2 && !nonValido then .secondoTentativo
  else if saturo || nonValido then
    (if d == .impresaOProfessionista then .depositoInfoCamere else .notificaOrdinaria)
  else .nessuno

def minimoGiorniSecondoTentativo : Nat := 7

/-- @fonte tu_adempimenti 268 4
For the notifier, notification is complete on the acceptance receipt; for
the addressee, on the delivery receipt or, for InfoCamere deposit, on the
fifteenth day after publication of the notice. -/
def perfezionamentoDigitale (accettazione : Data) (consegna : Option Data)
    (pubblicazioneInfoCamere : Option Data) : Data × Option Data :=
  (accettazione, consegna <|> pubblicazioneInfoCamere.map (·.addGiorni 15))

/-- @fonte tu_adempimenti 268 5
INAD subjects may elect a special digital domicile for both notified acts
and other communications.
@parziale modalities by Director's measure -/
def domicilioSpecialeAmmesso (soggettoINAD : Bool) : Bool := soggettoINAD

/-- @fonte tu_adempimenti 268 6
The Agenzia keeps transferring special digital domiciles to the platform
list of DM 58/2022 (and the platform operator transfers back).
@parziale terms delegated to a Director's measure -/
def sincronizzazioneDomicili (domiciliSpeciali : List String) : List String := domiciliSpeciali

end LeanLeggi.Codice.Adempimenti.ParteB
