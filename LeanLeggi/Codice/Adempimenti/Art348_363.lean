import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 348–363
Accertamento con adesione: procedure, PVC adhesion, application, the act,
payment and instalments, consolidation; indirect taxes; coordination.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 348 — Competenza -/

/-- @fonte tu_adempimenti 348 1
@fonte tu_adempimenti 348 2
@fonte tu_adempimenti 356 1
Competent: the office of the taxpayer's fiscal domicile (for indirect
taxes, the Agenzia office); for art. 5 entities, spousal businesses and
transparent companies, the entity's office settles the members' income too,
in one act and in their presence. -/
def ufficioAdesione (domicilio : String) (ufficioEnte : Option String) : String := ufficioEnte.getD domicilio

/-- @fonte tu_adempimenti 348 2
Against members who do not adhere or did not attend although duly
summoned, offices assess on the basis of the settlement; artt. 346 c. 5 and
360 c. 1 do not apply to them. -/
def accertamentoSuBaseDefinizione (aderisce partecipato : Bool) : Bool := !aderisce || !partecipato

/-- @fonte tu_adempimenti 348 3
Art. 263 (municipal participation) does not apply. -/
def partecipazioneComuneAdesione : Bool := false

/-! ## Artt. 349 / 357 — Invito -/

/-- Contents of the invitation to appear. -/
structure InvitoComparire where
  periodiOAtto : Bool       -- a)
  giornoELuogo : Bool       -- b)
  maggioriImposte : Bool    -- c)
  motivi : Bool             -- d)

/-- @fonte tu_adempimenti 349 1 a
@fonte tu_adempimenti 349 1 b
@fonte tu_adempimenti 349 1 c
@fonte tu_adempimenti 349 1 d
@fonte tu_adempimenti 357 1 a
@fonte tu_adempimenti 357 1 b
@fonte tu_adempimenti 357 1 c
@fonte tu_adempimenti 357 1 d
The office invites (on its initiative in the art. 6-bis c. 2 Statuto cases
with the notice, or on application) stating a) periods (or the act/return
for indirect taxes), b) day and place, c) higher taxes, penalties and
interest, d) reasons. -/
def invitoCompleto (i : InvitoComparire) : Bool := i.periodiOAtto && i.giornoELuogo && i.maggioriImposte && i.motivi

/-- @fonte tu_adempimenti 349 2
@fonte tu_adempimenti 357 2
If fewer than ninety days separate the appearance date from the lapse of
the power to notify, the lapse term is extended by 120 days. -/
def prorogaDecadenzaAdesione (comparizione decadenza : Data) : Data :=
  if Data.giorniTra comparizione decadenza < 90 then decadenza.addGiorni 120 else decadenza

/-! ## Art. 350 — Adesione al PVC -/

/-- Kind of adhesion to a PVC. -/
inductive AdesionePVC | senzaCondizioni | condizionataErrori
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 350 1 a
@fonte tu_adempimenti 350 1 b
@fonte tu_adempimenti 350 2
@fonte tu_adempimenti 350 3
@fonte tu_adempimenti 350 5
Adhesion to the whole PVC (art. 151), unconditional or conditioned on
removal of manifest errors, within thirty days of delivery; for b) the
drafting body may correct within ten days; the office notifies the partial
assessment within sixty days of the taxpayer's communication (a) or of the
drafting body's communication (b). Returns (adhesion deadline, notice
deadline). -/
def terminiAdesionePVC (consegna comunicazione : Data) (t : AdesionePVC) (correzione : Option Data) :
    Data × Option Data :=
  let notifica := match t with
    | .senzaCondizioni => some (comunicazione.addGiorni 60)
    | .condizionataErrori => correzione.map (·.addGiorni 60)
  (consegna.addGiorni 30, notifica)

def adesionePVCValida (integrale : Bool) (consegna comunicazione : Data) : Bool :=
  integrale && Data.le comunicazione (consegna.addGiorni 30)

/-- @fonte tu_adempimenti 350 4
Assessment terms are suspended until the adhesion is communicated and at
most until the thirtieth day from delivery. Returns the suspension days. -/
def sospensioneTerminiPVC (consegna : Data) (comunicazione : Option Data) : Int :=
  match comunicazione with
  | some c => min (Data.giorniTra consegna c) 30
  | none => 30

/-- @fonte tu_adempimenti 350 6
@fonte tu_adempimenti 350 7
Penalties under art. 69-viciessexies; sums paid as in art. 353, with legal
interest on instalments after the first from the day after notification of
the act; unpaid sums are entered on the roll definitively (art. 93 TU
versamenti). -/
def iscrizioneRuoloPVC (pagato : Bool) : Bool := !pagato

/-! ## Art. 351 / 358 — Istanza -/

/-- Situation of the taxpayer applying. -/
inductive SituazioneIstanza
  | dopoVerifica                         -- 351 c. 1
  | avvisoSenzaContraddittorio           -- 351 c. 2 / 358 c. 1
  | schemaAtto                           -- 351 c. 3 first / 358 c. 2 first
  | avvisoDopoContraddittorio            -- 351 c. 3 second / 358 c. 2 second
  | accordoDopoOsservazioni              -- 351 c. 4 / 358 c. 2 fourth
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 351 1
@fonte tu_adempimenti 351 2
@fonte tu_adempimenti 351 3
@fonte tu_adempimenti 351 4
@fonte tu_adempimenti 358 1
@fonte tu_adempimenti 358 2
Application terms: after an audit, any time (c. 1); after a notice without
prior hearing, within the appeal term and before appealing; after the draft
act, within thirty days of its communication; after a notice preceded by the
hearing, within fifteen days of notification; by agreement after the
observations, any time. Returns the deadline, if any. -/
def termineIstanza (s : SituazioneIstanza) (evento : Data) (termineRicorso : Data) : Option Data :=
  match s with
  | .dopoVerifica | .accordoDopoOsservazioni => none
  | .avvisoSenzaContraddittorio => some termineRicorso
  | .schemaAtto => some (evento.addGiorni 30)
  | .avvisoDopoContraddittorio => some (evento.addGiorni 15)

/-- @fonte tu_adempimenti 351 5
@fonte tu_adempimenti 358 3
Who used cc. 1, 3 first period or 4 cannot apply again after the notice. -/
def nuovaIstanzaAmmessa (precedente : Option SituazioneIstanza) : Bool :=
  match precedente with
  | some .dopoVerifica | some .schemaAtto | some .accordoDopoOsservazioni => false
  | _ => true

/-- @fonte tu_adempimenti 351 6
@fonte tu_adempimenti 351 3
@fonte tu_adempimenti 351 8
@fonte tu_adempimenti 358 4
The appeal term (and the VAT payment term of art. 287 c. 1) is suspended for
ninety days from the application (thirty for applications after a notice
preceded by the hearing), cumulatively with the court holiday suspension;
for indirect taxes, for all co-obligors; provisional roll entry only after
the suspension; appealing means renouncing the application. -/
def sospensioneIstanza (s : SituazioneIstanza) : Nat :=
  if s == .avvisoDopoContraddittorio then 30 else 90

def termineRicorsoSospeso (termineRicorso : Data) (s : SituazioneIstanza) (giorniSospensioneFeriale : Nat) : Data :=
  termineRicorso.addGiorni (sospensioneIstanza s + giorniSospensioneFeriale)

def rinunciaIstanza (impugnato : Bool) : Bool := impugnato

/-- @fonte tu_adempimenti 351 7
@fonte tu_adempimenti 358 5
@fonte tu_adempimenti 358 6
Within fifteen days of receiving the application the office invites the
taxpayer (also by phone or electronically); on completion of the settlement
the notice loses effect. -/
def termineInvitoDaIstanza (ricezione : Data) : Data := ricezione.addGiorni 15

def avvisoEfficace (definizionePerfezionata : Bool) : Bool := !definizionePerfezionata

/-! ## Art. 352 — Atto -/

/-- @fonte tu_adempimenti 352 1
@fonte tu_adempimenti 352 2
Written act in two copies signed by the taxpayer (or special attorney under
art. 270) and the head of office (or delegate), stating separately for each
tax the elements, reasons and liquidation, also in instalments. -/
def attoAdesioneValido (dueEsemplari firmaContribuenteOProcuratore firmaCapoUfficio perTributo : Bool) : Bool :=
  dueEsemplari && firmaContribuenteOProcuratore && firmaCapoUfficio && perTributo

/-- @fonte tu_adempimenti 352 3
@fonte tu_adempimenti 355 2
The taxpayer (or the consolidating company for the group's losses) may ask
that unused losses of art. 262 c. 4 (art. 257 c. 3) be offset up to their
amount; the application accompanies the adhesion communication. Returns
(residual higher income, losses used). -/
def scomputoPerditeAdesione (maggiore perdite : Euro) (istanza : Bool) : Euro × Euro :=
  if istanza then let u := min maggiore perdite; (maggiore - u, u) else (maggiore, 0)

/-- @fonte tu_adempimenti 352 4
@fonte tu_adempimenti 358 7
After a notice preceded by the hearing, the office need not consider facts
other than those in the taxpayer's observations or in the notice. -/
def elementoDaConsiderare (dedottoNelleOsservazioni oggettoAvviso dopoContraddittorio : Bool) : Bool :=
  !dopoContraddittorio || dedottoNelleOsservazioni || oggettoAvviso

/-! ## Art. 353 — Pagamento -/

/-- @fonte tu_adempimenti 353 1
@fonte tu_adempimenti 353 2
@fonte tu_adempimenti 353 3
Payment within twenty days of the act; or up to eight equal quarterly
instalments (sixteen if above 50,000 euro), the first within twenty days,
the others by the last day of each quarter, with interest from the day
after the first instalment's deadline; no instalments or set-off for
recovery acts. Returns the maximum number of instalments. -/
def maxRateAdesione (dovuto : Euro) (attoRecupero : Bool) : Nat :=
  if attoRecupero then 1 else if dovuto > 5000000 then 16 else 8

def terminePrimaRataAdesione (redazione : Data) : Data := redazione.addGiorni 20

theorem rate_adesione : maxRateAdesione 6000000 false = 16 := by decide

/-- @fonte tu_adempimenti 353 4
Within ten days of paying (all or the first instalment) the taxpayer sends
the receipt; the office then gives a copy of the act. -/
def termineQuietanza (versamento : Data) : Data := versamento.addGiorni 10

/-- @fonte tu_adempimenti 353 5
@fonte tu_adempimenti 361 1
Payment by F24 (artt. 3 and 9 TU versamenti), save other methods by tax
kind; on default in instalments art. 96 TU versamenti applies (wired in
`Collegamenti.AdempimentiVersamenti`). -/
def modalitaPagamentoAdesione (modalitaSpecifica : Option String) : String :=
  modalitaSpecifica.getD "F24 (artt. 3 e 9 TU versamenti)"

/-! ## Art. 354 / 359 — Perfezionamento -/

/-- @fonte tu_adempimenti 354 1
@fonte tu_adempimenti 359 1
Settlement is completed by paying the full amount within twenty days or the
first instalment (for indirect taxes, payment at the Agenzia office). -/
def definizionePerfezionata (redazione : Data) (pagamentoPrimaRataOIntero : Option Data) : Bool :=
  match pagamentoPrimaRataOIntero with
  | some p => Data.le p (terminePrimaRataAdesione redazione)
  | none => false

/-! ## Art. 355 — Consolidato -/

/-- @fonte tu_adempimenti 355 1
For art. 257 c. 2 adjustments both the parent and the subsidiary take part
before the art. 257 c. 1 office; the act, signed even by one of them, is
completed if either performs the art. 354 payments. -/
def adesioneConsolidatoPerfezionata (firmataDaAlmenoUno pagatoDaAlmenoUno : Bool) : Bool :=
  firmataDaAlmenoUno && pagatoDaAlmenoUno

/-! ## Art. 360 — Coordinamento -/

/-- @fonte tu_adempimenti 360 1
@fonte tu_adempimenti 360 2
@fonte tu_adempimenti 360 3
On failure to appeal (also of liquidation notices after loss of first-home
benefits and art. 173 c. 1 TU registro), penalties follow art.
69-viciesnovies; artt. 346 cc. 3, 4, 5 second period and 353 cc. 2, 4, 5
apply (instalments). -/
def maxRateAcquiescenza (dovuto : Euro) : Nat := maxRateAdesione dovuto false

/-! ## Art. 362 -/

/-- @fonte tu_adempimenti 362 1
If returns later differ from copies acquired during controls, or were not
filed, offices assess and may supplement, modify or revoke notified acts
and penalties; keeping a copy of the return is mandatory for those keeping
accounts and for members of art. 5 entities or spousal businesses. -/
def riaperturaAccertamento (difformeDaCopia omessa : Bool) : Bool := difformeDaCopia || omessa

def obbligoCopiaDichiarazione (scrittureContabili socioArt5OConiuge : Bool) : Bool :=
  scrittureContabili || socioArt5OConiuge

/-!
@nonnormativo tu_adempimenti 361 2 optional MEF decree on further payment methods
@nonnormativo tu_adempimenti 363 1 delegification clause (regulations under art. 17 c. 2 l. 400/1988)
-/

end LeanLeggi.Codice.Adempimenti.ParteB
