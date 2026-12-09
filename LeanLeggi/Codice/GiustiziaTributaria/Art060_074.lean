import LeanLeggi.Codice.GiustiziaTributaria.Art045_059
/-!
# TU giustizia tributaria (D.Lgs. 175/2024), artt. 60–74
Comunicazioni e notificazioni, atti, ricorso, costituzione, fascicoli,
cautele per il credito erariale.
-/
namespace LeanLeggi.Codice.GiustiziaTributaria
open LeanLeggi.Codice

/-! ## Art. 60 — Comunicazioni e notificazioni -/

/-- Ways of communicating or serving. -/
inductive Mezzo
  | consegnaConRicevuta | raccomandataAR | elencoDuplice | ufficialeOMesso
  | telematico | plicoSenzaBustaAR | consegnaImpiegatoAddetto | messoAutorizzato
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 60 1
Communications by the secretariat: delivery with immediate receipt or
registered mail with return receipt; to public parties also by a duplicate
list returned signed; or service by bailiff/messo. -/
def comunicazioneValida (m : Mezzo) (destinatarioPubblico : Bool) : Bool :=
  match m with
  | .consegnaConRicevuta | .raccomandataAR | .ufficialeOMesso => true
  | .elencoDuplice => destinatarioPubblico
  | _ => false

/-- @fonte tu_giustizia_trib 60 2
Service follows artt. 137 ff. c.p.c. save art. 62 (place).
@fonte tu_giustizia_trib 60 3
Service «esclusivamente con modalita' telematiche»; in the art. 61 c. 3 cases
also by registered envelope-less mail with return receipt bearing no hint of
content, or by delivery to the MEF office / local body employee who signs the
copy.
@fonte tu_giustizia_trib 60 4
Public parties may also serve by the messo comunale or a messo authorised by
the tax administration. -/
def notificazioneValida (m : Mezzo) (casoArt61c3 notificantePubblico plicoAnonimo : Bool) : Bool :=
  match m with
  | .telematico => true
  | .plicoSenzaBustaAR => casoArt61c3 && plicoAnonimo
  | .consegnaImpiegatoAddetto => casoArt61c3
  | .ufficialeOMesso | .messoAutorizzato => notificantePubblico
  | _ => false

/-- @fonte tu_giustizia_trib 60 5
A postal communication or service «si considera fatta nella data della
spedizione»; terms that run from it start from receipt. Returns (date of
service for the sender, start of terms for the recipient). -/
def dataNotificaPostale (spedizione ricezione : Giorno) : Giorno × Giorno := (spedizione, ricezione)

/-! ## Art. 61 — Telematica -/

/-- Delivery outcome of a PEC message. -/
inductive EsitoPEC
  | consegnato | mancataConsegnaImputabileDestinatario | altroErrore
  deriving DecidableEq, Repr

/-- Where a communication is made. -/
inductive LuogoComunicazione
  | pec | depositoInSegreteria
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 61 2
Without a PEC address (and none in public lists), or if delivery fails for
reasons attributable to the recipient, communications are made «esclusivamente
mediante deposito in segreteria».
@fonte tu_giustizia_trib 61 1
Otherwise by PEC (or art. 76 CAD between PAs); address given in the first
act; counsel must notify changes or the secretariat need not search. -/
def modalitaComunicazione (pecIndicata pecInPubbliciElenchi : Bool) (esito : EsitoPEC) : LuogoComunicazione :=
  if (!pecIndicata && !pecInPubbliciElenchi) || esito == .mancataConsegnaImputabileDestinatario
  then .depositoInSegreteria else .pec

/-- @fonte tu_giustizia_trib 61 1
With several counsel, the communication is perfected if received by at
least one of them. -/
def comunicazionePerfezionata (ricevutaDa : List Bool) : Bool := ricevutaDa.any id

/-- @fonte tu_giustizia_trib 61 3
Parties, consultants and technical bodies serve and file «esclusivamente con
le modalita' telematiche», save the c. 2 and art. 129 c. 3 cases (then art.
60). -/
def depositoTelematicoObbligatorio (casoComma2 casoArt129c3 : Bool) : Bool :=
  !(casoComma2 || casoArt129c3)

/-- @fonte tu_giustizia_trib 61 4
Indicating a PEC address valid for communications equals electing domicile. -/
def domicilioEletto (pecIndicata : Bool) : Bool := pecIndicata

/-- @fonte tu_giustizia_trib 61 5
Breach of cc. 1–3 or the technical rules does not invalidate the filing,
save regularisation within the peremptory term set by the judge. -/
def depositoValido (violazioneRegoleTelematiche regolarizzatoNelTermine : Bool) : Bool :=
  !violazioneRegoleTelematiche || regolarizzatoNelTermine

/-! ## Art. 62 — Luogo delle comunicazioni -/

/-- @fonte tu_giustizia_trib 62 1
Save delivery in person, at the elected domicile or else the residence/seat
declared on appearing.
@fonte tu_giustizia_trib 62 3
Failing these in Italy, or if absolutely uncertain, at the secretariat. -/
def luogoNotifica (domicilioEletto residenzaDichiarata : Option String) (incertezzaAssoluta : Bool) : String :=
  if incertezzaAssoluta then "segreteria della corte"
  else match domicilioEletto, residenzaDichiarata with
    | some d, _ => d
    | none, some r => r
    | none, none => "segreteria della corte"

/-- @fonte tu_giustizia_trib 62 1
A change of domicile/residence/seat «ha effetto dal decimo giorno successivo»
to its notice to the secretariat and the parties. -/
def efficaciaVariazione (notificaVariazione : Giorno) : Giorno := notificaVariazione + 10

/-- @fonte tu_giustizia_trib 62 2
Residence/seat and elected domicile also hold for later degrees. -/
def domicilioValePerGrado (_g : Grado) (domicilioPrimoGrado : String) : String := domicilioPrimoGrado

/-! ## Art. 63 — Atti in generale -/

/-- @fonte tu_giustizia_trib 63 1
Acts, minutes and measures «redatti in modo chiaro e sintetico».
@parziale a drafting standard; its sanction is in art. 59 c. 9 -/
def requisitoRedazione : List String := ["chiarezza", "sinteticita'"]

/-- @fonte tu_giustizia_trib 63 2
All acts of judge, auxiliaries, secretariats, parties and counsel are
digitally signed, save the exceptional cases of art. 129 c. 3 rules. -/
def firmaDigitaleRichiesta (casoEccezionaleArt129c3 : Bool) : Bool := !casoEccezionaleArt129c3

/-- @fonte tu_giustizia_trib 63 3
Cost liquidation always accounts for counsel's breach of art. 61 c. 5 and the
technical rules, with the duty to regularise in the term set. -/
def violazioneRilevanteSpese (violazioneTelematica : Bool) : Bool := violazioneTelematica

/-- @fonte tu_giustizia_trib 63 4
Judicial measures not digitally signed are null. -/
def provvedimentoNullo (firmatoDigitalmente casoEccezionale : Bool) : Bool :=
  !firmatoDigitalmente && !casoEccezionale

/-! ## Art. 64 — Il ricorso -/

/-- @fonte tu_giustizia_trib 64 1
The process is introduced by an appeal to the first degree court. -/
def gradoIntroduttivo : Grado := .primo

/-- Contents of an appeal (c. 2 a)–e), c. 3). Each field: present and not
absolutely uncertain. -/
structure Ricorso where
  corte : Bool                    -- a)
  ricorrente : Bool               -- b) person, representative, residence/seat/domicile
  codiceFiscale : Bool            -- b)
  pec : Bool                      -- b)
  ufficio : Bool                  -- c)
  attoEOggetto : Bool             -- d)
  motivi : Bool                   -- e)
  sottoscrittoDifensore : Bool    -- c. 3
  categoriaDifensore : Bool       -- c. 3 a)
  incarico : Bool                 -- c. 3 b)
  pecDifensore : Bool             -- c. 3 c)
  sottoscrittoPersonalmente : Bool

/-- @fonte tu_giustizia_trib 64 2
Required indications a)–e). -/
def contenutoCompleto (r : Ricorso) : Bool :=
  r.corte && r.ricorrente && r.codiceFiscale && r.pec && r.ufficio && r.attoEOggetto && r.motivi

/-- @fonte tu_giustizia_trib 64 3
Signed by counsel, stating category, mandate (unless signed personally) and
counsel's PEC. -/
def sottoscrizioneRegolare (r : Ricorso) : Bool :=
  r.sottoscrittoPersonalmente ||
  (r.sottoscrittoDifensore && r.categoriaDifensore && r.incarico && r.pecDifensore)

/-- @fonte tu_giustizia_trib 64 4
Inadmissible if any c. 2 indication is missing or absolutely uncertain, except
tax code and PEC, or if not signed under c. 3.
@parziale the c. 3 elements a)–c) are read as part of «sottoscritto a norma del comma 3» -/
def ricorsoAmmissibileForma (r : Ricorso) : Bool :=
  r.corte && r.ricorrente && r.ufficio && r.attoEOggetto && r.motivi && sottoscrizioneRegolare r

/-! ## Art. 65 — Atti impugnabili -/

/-- c. 1 a)–p). -/
inductive AttoImpugnabile
  | a_avvisoAccertamento | b_avvisoLiquidazione | c_irrogazioneSanzioni | d_ruoloCartella
  | e_avvisoMora | f_ipotecaArt178 | g_fermoArt187 | h_attiCatastali
  | i_rifiutoRimborso (tacito : Bool)
  | l_rifiutoAutotutela10quater (tacito : Bool)
  | m_rifiutoAutotutela10quinquies (tacito : Bool)
  | n_diniegoAgevolazioniODefinizione | o_rigettoProceduraAmichevole
  | p_altroPrevistoDaLegge
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 65 1
Challengeable acts; m) only the express refusal under art. 10-quinquies.
@fonte tu_giustizia_trib 65 3
Other acts are not challengeable autonomously. -/
def impugnabile : AttoImpugnabile → Bool
  | .m_rifiutoAutotutela10quinquies tacito => !tacito
  | .altro => false
  | _ => true

/-- @fonte tu_giustizia_trib 65 2
Express acts must state the term to appeal, the competent court and the forms. -/
def indicazioniObbligatorie (espresso termine corte forme : Bool) : Bool :=
  !espresso || (termine && corte && forme)

/-- @fonte tu_giustizia_trib 65 3
Each act only «per vizi propri»; an earlier challengeable act not served may
be challenged together with the one served. -/
def vizioDeducibile (vizioProprio attoPresuppostoNonNotificato : Bool) : Bool :=
  vizioProprio || attoPresuppostoNonNotificato

/-- @fonte tu_giustizia_trib 65 4
Annullability of the assessment for the listed TU adempimenti grounds and,
in general, lack of reasoning must be raised «a pena di decadenza in primo
grado». -/
def eccezioneMotivazioneAmmessa (g : Grado) : Bool := g == .primo

/-! ## Artt. 66–67 — Proposizione e termine -/

/-- @fonte tu_giustizia_trib 66 1
The appeal is brought by service under art. 61 c. 3 (telematic). -/
def ricorsoPropostoTelematico (m : Mezzo) (casoArt61c3 : Bool) : Bool :=
  m == .telematico || (casoArt61c3 && (m == .plicoSenzaBustaAR || m == .consegnaImpiegatoAddetto))

/-- @fonte tu_giustizia_trib 66 2
By post: registered envelope-less with return receipt; the appeal is brought
«al momento della spedizione». -/
def dataProposizione (m : Mezzo) (spedizione consegna : Giorno) : Giorno :=
  if m == .plicoSenzaBustaAR then spedizione else consegna

/-- @fonte tu_giustizia_trib 67 1
«entro sessanta giorni dalla data di notificazione dell'atto impugnato», on
pain of inadmissibility; service of the cartella counts as service of the
ruolo. -/
def ricorsoTempestivo (notificaAtto proposizione : Giorno) (sospensioneFeriale : Int := 0) : Bool :=
  decide (proposizione ≤ notificaAtto + 60 + sospensioneFeriale)

theorem termine_60 : ricorsoTempestivo 0 60 = true := by decide
theorem termine_61 : ricorsoTempestivo 0 61 = false := by decide

/-- @fonte tu_giustizia_trib 67 2
Against tacit refusal (65 c. 1 i, l): after the 90th day from the request and
until the right is time-barred. -/
def ricorsoSilenzioAmmesso (domanda proposizione : Giorno) (prescritto : Bool) : Bool :=
  decide (proposizione > domanda + 90) && !prescritto

/-- @fonte tu_giustizia_trib 67 2
Absent specific rules, the refund request is due «non … dopo due anni dal
pagamento ovvero, se posteriore, dal giorno in cui si e' verificato il
presupposto». Years as 365-day blocks. -/
def domandaRimborsoTempestiva (pagamento presupposto domanda : Giorno) (termineSpecifico : Option Int) : Bool :=
  match termineSpecifico with
  | some t => decide (domanda ≤ pagamento + t)
  | none => decide (domanda ≤ max pagamento presupposto + 2 * 365)

/-! ## Art. 68 — Costituzione del ricorrente -/

/-- @fonte tu_giustizia_trib 68 1
Within thirty days of bringing the appeal, on pain of inadmissibility, filing
online (or by post in art. 61 c. 3 cases) with the note of enrolment. -/
def costituzioneRicorrenteTempestiva (proposizione deposito : Giorno) (notaIscrizione : Bool) : Bool :=
  decide (deposito ≤ proposizione + 30) && notaIscrizione

/-- @fonte tu_giustizia_trib 68 2
Inadmissibility is raised ex officio at every stage and degree, even if the
respondent appears. -/
def inammissibilitaRilevabile : Bool := true

/-- @fonte tu_giustizia_trib 68 3
By post: the appellant certifies conformity; if the filed act differs from
the one delivered, the appeal is inadmissible. -/
def ricorsoConforme (attestato conforme : Bool) : Bool := attestato && conforme

/-- @fonte tu_giustizia_trib 68 4
With the appeal the appellant files his dossier with the contested act (if
served) and documents, originals or copies. -/
def fascicoloRicorrenteCompleto (attoImpugnatoNotificato attoAllegato : Bool) : Bool :=
  !attoImpugnatoNotificato || attoAllegato

/-- @fonte tu_giustizia_trib 68 5
On dispute the judge orders the originals to be shown. -/
def esibizioneOriginali (contestazione : Bool) : Bool := contestazione

/-! ## Art. 69 — Costituzione del resistente -/

/-- @fonte tu_giustizia_trib 69 1
The respondent appears «entro sessanta giorni dal giorno in cui il ricorso e'
stato notificato, consegnato o ricevuto». -/
def costituzioneResistenteTempestiva (ricezione costituzione : Giorno) : Bool :=
  decide (costituzione ≤ ricezione + 60)

/-- @fonte tu_giustizia_trib 69 2
Online filing of its dossier with counter-arguments and documents; in the
art. 129 c. 3 cases as many copies as parties. -/
def copieControdeduzioni (casoArt129c3 : Bool) (parti : Nat) : Nat := if casoArt129c3 then parti else 0

/-- @fonte tu_giustizia_trib 69 3
Counter-arguments take a position on the grounds, state evidence, raise
non-ex-officio objections and may ask to call third parties. -/
structure Controdeduzioni where
  posizioneSuiMotivi : Bool
  prove : List String
  eccezioniNonRilevabiliDUfficio : List String
  chiamataTerzi : List String

/-! ## Art. 70 — Documenti e motivi aggiunti -/

/-- @fonte tu_giustizia_trib 70 1
Documents listed in the act or in a signed note filed with copies equal to
the number of other parties. -/
def copieNotaDocumenti (altreParti : Nat) : Nat := altreParti

/-- @fonte tu_giustizia_trib 70 2
Added grounds made necessary by others' filing of unknown documents or by
court order: «entro il termine perentorio di sessanta giorni» from notice. -/
def motiviAggiuntiTempestivi (notiziaDeposito proposizione : Giorno) (perDocumentiNuoviOOrdine : Bool) : Bool :=
  perDocumentiNuoviOOrdine && decide (proposizione ≤ notiziaDeposito + 60)

/-- @fonte tu_giustizia_trib 70 3
If the hearing is already fixed, the party must declare the intention no
later than the hearing, on pain of inadmissibility; the hearing is then
postponed. -/
def motiviAggiuntiAmmissibili (trattazioneFissata : Bool) (dichiarazione : Option Giorno) (trattazione : Giorno) : Bool :=
  !trattazioneFissata || match dichiarazione with
    | some d => decide (d ≤ trattazione)
    | none => false

/-- @fonte tu_giustizia_trib 70 4
Added grounds by an act meeting art. 64; artt. 66 cc. 1–2, 68 cc. 1, 2, 3, 5
and 69 c. 3 apply. -/
def attoMotiviAggiuntiValido (r : Ricorso) (deposito notifica : Giorno) : Bool :=
  ricorsoAmmissibileForma r && costituzioneRicorrenteTempestiva notifica deposito true

/-! ## Art. 71 — Registro generale e fascicoli -/

/-- @fonte tu_giustizia_trib 71 1
The secretariat enrols the appeal and forms the court file with the parties'
dossiers, then minutes, orders, decrees and copies of judgments. -/
structure FascicoloUfficio where
  fascicoliParti : List String
  verbali : List String
  ordinanzeEDecreti : List String
  copieSentenze : List String

/-- @fonte tu_giustizia_trib 71 2
Party dossiers stay in the court file and are returned at the end; parties
may obtain certified copies. -/
def fascicoloRestituibile (processoConcluso : Bool) : Bool := processoConcluso

/-- @fonte tu_giustizia_trib 71 3
The secretariat submits the newly formed file to the court president. -/
def destinatarioFascicolo (g : Grado) : Organo := .presidenteCorte g

/-! ## Art. 72 — Certificazione di conformità -/

/-- Who certifies. -/
inductive Certificante
  | difensore | dipendenteEnte | segreteria | altro
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 72 1
Counsel and employees used by public parties certify conformity of digital
copies of analog acts held in original or certified copy. -/
def puoAttestare (c : Certificante) : Bool :=
  match c with | .difensore | .dipendenteEnte => true | _ => false

/-- @fonte tu_giustizia_trib 72 2
The same power extends (also for paper copies) to acts in the digital file or
attached to secretariat communications, which equal the original even without
the secretariat's certification. -/
def attoFascicoloEquivaleOriginale (nelFascicoloInformaticoOAllegato : Bool) : Bool :=
  nelFascicoloInformaticoOAllegato

/-- @fonte tu_giustizia_trib 72 3
A certified copy equals the original or certified copy. -/
def copiaEquivaleOriginale (attestata : Bool) (c : Certificante) : Bool :=
  attestata && (puoAttestare c || c == .segreteria)

/-- @fonte tu_giustizia_trib 72 4
Certified copies under this article are exempt from copy fees. -/
def dirittiCopia (estrattaArt72 : Bool) (diritti : Euro) : Euro := if estrattaArt72 then 0 else diritti

/-- @fonte tu_giustizia_trib 72 5
In certifying they act as public officials. -/
def pubblicoUfficiale (attestando : Bool) : Bool := attestando

/-- @fonte tu_giustizia_trib 72 6
Acts in the digital file are not refiled in later phases or degrees; paper
acts without a certified digital copy in the file are disregarded. -/
def attoConsiderato (nelFascicoloTelematico copiaInformaticaAttestata : Bool) : Bool :=
  nelFascicoloTelematico || copiaInformaticaAttestata

/-! ## Art. 73 — Assegnazione -/

/-- @fonte tu_giustizia_trib 73 1
The president assigns to a section; «al di fuori dei casi di cui
all'articolo 77, comma 1» (appeals with the same object or connected, already
in one section, which its president joins) he may route appeals on
identical repetitive questions of law to the same section, to be heard
together. -/
def stessaSezione (questioneDirittoIdenticaRipetitiva : Bool) (casoRiunioneArt77c1 : Bool := false) : Bool :=
  questioneDirittoIdenticaRipetitiva && !casoRiunioneArt77c1

/-! ## Art. 74 — Ipoteca e sequestro conservativo -/

/-- @fonte tu_giustizia_trib 74 1
After service of the notice of charges, sanction measure or PVC, the office
with «fondato timore di perdere la garanzia» may ask the first degree
president for a mortgage and conservative seizure on the offender's and joint
obligors' assets. -/
def istanzaCautelareAmmessa (attoNotificato fondatoTimore motivata : Bool) : Bool :=
  attoNotificato && fondatoTimore && motivata

/-- @fonte tu_giustizia_trib 74 2
The provincial GdF commander may file for its PVCs, informing the Agency,
whose conforming opinion is deemed given after 20 days from receipt.
@fonte tu_giustizia_trib 74 3
A request for clarification interrupts that term once. -/
def parereAgenziaAcquisito (ricezione oggi : Giorno) (osservazioni : Bool) (interruzione : Option Giorno) : Bool :=
  !osservazioni && decide (oggi ≥ (interruzione.getD ricezione) + 20)

/-- @fonte tu_giustizia_trib 74 4
Notified parties may file defences «entro venti giorni dalla notifica». -/
def memorieTempestive (notifica deposito : Giorno) : Bool := decide (deposito ≤ notifica + 20)

/-- @fonte tu_giustizia_trib 74 5
After that term, hearing at the first useful council session, notice to the
parties at least 10 days before (tripled if served abroad); decided by
judgment. -/
def preavvisoMinimo (estero : Bool) : Int := if estero then 30 else 10

/-- @fonte tu_giustizia_trib 74 6
If summoning could prejudice the measure: reasoned decree, chamber hearing
«entro un termine non superiore a trenta giorni», applicant's peremptory term
«non superiore a quindici giorni» to serve; the court then confirms, modifies
or revokes. -/
def decretoInauditaAltraParteValido (decreto camera termineNotifica : Giorno) : Bool :=
  decide (camera ≤ decreto + 30) && decide (termineNotifica ≤ decreto + 15)

/-- @fonte tu_giustizia_trib 74 7
If the parties give the art. 127 c. 2 guarantee, the measure may be denied or
granted only partly. Returns the amount still to be secured. -/
def importoDaCautelare (richiesto garanzia : Euro) : Euro := max 0 (richiesto - garanzia)

/-- @fonte tu_giustizia_trib 74 8
The measures lapse: a) not executed within 60 days of communication; b) no
assessment/charge/sanction act served within 120 days of adoption; c) on a
judgment (even not final) upholding the appeal against those acts; partial
upholding → proportional reduction. -/
def cautelaEfficace (comunicazione adozione oggi : Giorno) (eseguita : Option Giorno)
    (attoImpositivo : Option Giorno) (accolto : Bool) : Bool :=
  (match eseguita with
    | some e => decide (e ≤ comunicazione + 60)
    | none => decide (oggi ≤ comunicazione + 60)) &&
  (match attoImpositivo with
    | some a => decide (a ≤ adozione + 120)
    | none => decide (oggi ≤ adozione + 120)) &&
  !accolto

/-- @fonte tu_giustizia_trib 74 8 c
Partial upholding: the registration/seizure is reduced proportionally. -/
def riduzioneProporzionale (iscrizione pretesa confermata : Euro) : Euro :=
  if pretesa = 0 then 0 else iscrizione * confermata / pretesa

end LeanLeggi.Codice.GiustiziaTributaria
