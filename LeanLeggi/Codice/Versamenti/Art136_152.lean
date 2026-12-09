import LeanLeggi.Codice.Versamenti.VocabolarioB
/-!
# TU versamenti e riscossione: artt. 136–152
(garanzie per entrate non tributarie; riscossione spontanea e coattiva;
pagamenti delle PA; espropriazione forzata: disposizioni generali)

@nonnormativo tu_versamenti 144 4 pure delegation to a MEF regulation of the «modalita' di attuazione» of c. 1
-/
namespace LeanLeggi.Codice.Versamenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 136 — Entrate non tributarie -/

/-- @fonte tu_versamenti 136 1
«Per le entrate non tributarie il giudice competente a conoscere le
controversie concernenti il ruolo puo' sospendere la riscossione se ricorrono
gravi motivi.» -/
def sospensioneGiudice136 (tributaria graviMotivi : Bool) : Bool := !tributaria && graviMotivi

/-- @fonte tu_versamenti 136 2
For non-tax revenue «non si applica la disposizione dell'articolo 154, comma
1, e le opposizioni all'esecuzione e agli atti esecutivi si propongono nelle
forme ordinarie»; the appeal is served on the creditor body at the
territorial office where the private party resides. `true` = the limits of
art. 154 c. 1 apply. -/
def limiti154Applicabili (tributaria : Bool) : Bool := tributaria

/-- @fonte tu_versamenti 136 3
«A esecuzione iniziata il giudice puo' sospendere la riscossione solo in
presenza dei presupposti di cui all'articolo 157» (gravi motivi and fondato
pericolo di grave e irreparabile danno). -/
def sospensioneDopoInizio136 (graviMotivi pericoloDannoGraveIrreparabile : Bool) : Bool :=
  graviMotivi && pericoloDannoGraveIrreparabile

/-! ## Art. 137 — Esito negativo del terzo incanto -/

/-- @fonte tu_versamenti 137 1
«La disposizione prevista dall'articolo 186, si applica solo se si procede
per entrate tributarie dello Stato.» -/
def assegnazioneAlloStatoApplicabile (e : Entrata) : Bool := e.creditore == .stato && e.tributaria

/-- «prezzo base inferiore di un terzo» to the previous one. -/
def ridottoDiUnTerzo (p : Euro) : Euro := p - p / 3

/-- Facts after a failed third auction (art. 137 c. 2, art. 186 c. 3). -/
structure DopoIncantoNegativo where
  dataEvento : Giorno
  /-- day the agent declared it will hold a further auction -/
  dichiarazioneUlterioreIncanto : Option Giorno
  /-- the declaration follows an indication of the office that formed the roll -/
  suIndicazioneUfficio : Bool
  /-- outcome of the further auction, if held (`true` = sold) -/
  esitoUlteriore : Option Bool

/-- Extinction rule shared by art. 137 c. 2 and art. 186 c. 3: the
procedure ends unless the agent declares, within `giorni`, a further auction;
it ends anyway if that auction fails too. -/
def estintoSenzaUlterioreIncanto (giorni : Nat) (f : DopoIncantoNegativo) : Bool :=
  match f.dichiarazioneUlterioreIncanto with
  | some d => !(f.suIndicazioneUfficio && entro f.dataEvento giorni d) || f.esitoUlteriore == some false
  | none => true

/-- @fonte tu_versamenti 137 2
For other revenue, after a failed third auction «il procedimento si estingue
qualora, nel termine di sessanta giorni da tale incanto, l'agente della
riscossione non dichiara, su indicazione dell'ufficio che ha formato il
ruolo, di voler procedere a un ulteriore incanto per un prezzo base inferiore
di un terzo … Il processo esecutivo si estingue comunque se anche tale
incanto ha esito negativo.» -/
def estinto137 (e : Entrata) (f : DopoIncantoNegativo) : Bool :=
  !assegnazioneAlloStatoApplicabile e && estintoSenzaUlterioreIncanto 60 f

/-- @fonte tu_versamenti 137 2
Base price of the further auction. -/
def prezzoUlterioreIncanto137 (prezzoUltimoIncanto : Euro) : Euro := ridottoDiUnTerzo prezzoUltimoIncanto

/-! ## Art. 138 — Procedure concorsuali -/

/-- @fonte tu_versamenti 138 1
«Le disposizioni previste dagli articoli 189 e 191, comma 2, non si applicano
se le contestazioni relative alle somme iscritte a ruolo sono devolute alla
giurisdizione del giudice ordinario.» -/
def riservaConcorsualeApplicabile (giurisdizioneGiudiceOrdinario : Bool) : Bool :=
  !giurisdizioneGiudiceOrdinario

/-! ## Art. 139 — Riscossione spontanea a mezzo ruolo -/

/-- @fonte tu_versamenti 139 1
«Si considera riscossione spontanea a mezzo ruolo quella da effettuare, nei
casi previsti dalla legge: a) a seguito di iscrizione a ruolo non derivante
da inadempimento; b) quando la somma da iscrivere a ruolo e' ripartita in piu'
rate su richiesta del debitore.» -/
def riscossioneSpontanea (casoPrevistoLegge nonDaInadempimento rateSuRichiesta : Bool) : Bool :=
  casoPrevistoLegge && (nonDaInadempimento || rateSuRichiesta)

/-- @fonte tu_versamenti 139 1
«e' effettuata nel numero di rate previsto dalle disposizioni relative alle
singole entrate; le rate scadono l'ultimo giorno del mese.» -/
def scadenzaRataSpontanea (meseRata : DataCivile) : Giorno := fineMeseSuccessivo meseRata 0

/-- Matters that a convention may regulate (art. 139 c. 2 a). -/
inductive MateriaConvenzione139
  | formazioneEConsegnaRuoli                       -- 1)
  | richiestaPagamentoRiversamentoRemunerazione     -- 2) only before the cartella
  | terminiNotificaCartella                         -- 3)
  | penalitaInadempimento                           -- 4)
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 139 2 a
In case c. 1 a), «su richiesta dell'ente creditore, possono essere regolate
con convenzioni» the matters 1)–4); matter 2) «limitatamente alla fase
antecedente la notifica della cartella di pagamento». -/
def convenzionabile139 (richiestaEnte : Bool) (m : MateriaConvenzione139)
    (faseAnteNotificaCartella : Bool) : Bool :=
  richiestaEnte && (m != .richiestaPagamentoRiversamentoRemunerazione || faseAnteNotificaCartella)

/-- @fonte tu_versamenti 139 2 b
Without that request the creditor indicates the cadence of instalments; the
agent may send, by non-registered letter, a notice with the cartella's
contents, «in modo che la prima o unica rata di pagamento cada entro l'ultimo
giorno del terzo mese successivo a quello di consegna del ruolo». Returns the
latest day for the first instalment. -/
def terminePrimaRata139 (consegnaRuolo : DataCivile) : Giorno := fineMeseSuccessivo consegnaRuolo 3

/-- @fonte tu_versamenti 139 2 b -/
def comunicazioneConforme139 (consegnaRuolo : DataCivile) (primaRata : Giorno) : Bool :=
  primaRata ≤ terminePrimaRata139 consegnaRuolo

/-- @fonte tu_versamenti 139 3
In case c. 1 b) the agent notifies the cartella «entro l'ultimo giorno del
secondo mese successivo a quello di consegna del ruolo». -/
def termineNotificaCartella139 (consegnaRuolo : DataCivile) : Giorno := fineMeseSuccessivo consegnaRuolo 2

/-- @fonte tu_versamenti 139 4
«Se il ruolo emesso per la riscossione spontanea e' ripartito in piu' rate,
l'intimazione ad adempiere contenuta nella cartella di pagamento produce
effetti relativamente a tutte le rate.» Returns the instalments covered by
the intimation. -/
def rateIntimate139 (rate : List Giorno) : List Giorno := rate

/-- @fonte tu_versamenti 139 4
Whether instalment `k` (0-based) of a roll split into `numRate` instalments
is covered by the intimation contained in the notified cartella. For a
spontaneous roll every instalment is covered, later ones included, so no
further intimation is needed before enforcing any of them; a single
instalment is trivially covered. Other split rolls fall outside c. 4
(`false`: coverage is not established by this rule). -/
def intimazioneCopreRata139 (ruoloSpontaneo cartellaConIntimazioneNotificata : Bool) (numRate k : Nat) : Bool :=
  cartellaConIntimazioneNotificata && k < numRate && (numRate ≤ 1 || ruoloSpontaneo)

theorem intimazione139_tutte_le_rate (n k : Nat) (h : k < n) :
    intimazioneCopreRata139 true true n k = true := by
  simp [intimazioneCopreRata139, h]

theorem esempio139 : civileDi (terminePrimaRata139 ⟨2027, 11, 20⟩) = ⟨2028, 2, 29⟩ := by decide

/-! ## Art. 140 — Riscossione coattiva -/

/-- @fonte tu_versamenti 140 1
The agent collects coercively «le somme iscritte a ruolo, … gli interessi di
mora, e … le spese di esecuzione … previa notifica della cartella di
pagamento». Returns the amount pursued, or none if the cartella was not
notified. -/
def importoCoattivo140 (cartellaNotificata : Bool) (iscritte mora speseEsecuzione : Euro) : Option Euro :=
  if cartellaNotificata then some (iscritte + mora + speseEsecuzione) else none

/-! ## Art. 141 — Gratuità di trascrizioni e iscrizioni -/

/-- Formalities at the public registers covered by art. 141 c. 1. -/
inductive Formalita141
  | trascrizionePignoramento | cancellazionePignoramento
  | iscrizioneIpoteca | cancellazioneIpoteca | trascrizioneAssegnazione186 | altra
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 141 1
The registrars carry out the listed formalities «richieste dall'agente della
riscossione … in esenzione da ogni tributo e diritto». Returns the taxes and
fees due. -/
def tributiFormalita141 (f : Formalita141) (richiedente : Attore) (ordinari : Euro) : Euro :=
  if richiedente == .agenteRiscossione && f != .altra then 0 else ordinari

/-- Content of the list issued by the registrars (art. 141 c. 2). -/
structure ElencoConservatoria where
  titoliTrascritti : Bool
  creditiIscritti : Bool
  domicilioBeneficiari : Bool
  cartaLiberaGratuito : Bool

/-- @fonte tu_versamenti 141 2
Registrars must issue to the agent «in carta libera e gratuitamente» the
list of entries on the goods it indicates, specifying the titles, the credits
and the domicile of the beneficiaries. -/
def elencoConforme141 (e : ElencoConservatoria) : Bool :=
  e.titoliTrascritti && e.creditiIscritti && e.domicilioBeneficiari && e.cartaLiberaGratuito

/-! ## Art. 142 — Altre gratuità; registro e bollo -/

/-- Services covered by art. 142 c. 1. -/
inductive Servizio142
  /-- visure ipotecarie e catastali -/
  | visura
  /-- activities of art. 180 c. 2 (attribution of cadastral rent, appraisal
  of building land) -/
  | attivitaArt180c2
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 142 1
Offices issue free of charge «all'agente della riscossione e ai soggetti da
esso incaricati le visure ipotecarie e catastali relative agli immobili dei
debitori iscritti a ruolo e dei coobbligati e svolgono gratuitamente le
attivita' di cui all'articolo 180, comma 2». Returns the fee due. -/
def costoServizio142 (s : Servizio142) (richiedente : Attore) (incaricatoAgente : Bool)
    (immobileDiDebitoreOCoobbligato : Bool) (ordinario : Euro) : Euro :=
  let perAgente := richiedente == .agenteRiscossione || incaricatoAgente
  match s with
  | .visura => if perAgente && immobileDiDebitoreOCoobbligato then 0 else ordinario
  | .attivitaArt180c2 => if perAgente then 0 else ordinario
  | .altro => ordinario

/-- @fonte tu_versamenti 142 1
Searches only (kept for compatibility). -/
def costoVisure142 (richiedente : Attore) (incaricatoAgente : Bool) (ordinario : Euro) : Euro :=
  costoServizio142 .visura richiedente incaricatoAgente true ordinario

/-- @fonte tu_versamenti 142 2
Coercive transfers of unregistered movables sold by the agent: «l'imposta di
registro si applica nella misura fissa di 10 euro.» -/
def registroTrasferimentoCoattivo142 (mobileNonRegistrato venditaCurataDaAgente : Bool) : Option Euro :=
  if mobileNonRegistrato && venditaCurataDaAgente then some (euroInteri 10) else none

/-- @fonte tu_versamenti 142 3
«Sono esenti dalle imposte di registro e di bollo gli atti e le copie
relativi alle procedure esecutive svolte per la riscossione delle entrate
iscritte a ruolo.» -/
def esenteRegistroBollo142 (attoDiProceduraEsecutivaARuolo : Bool) : Bool := attoDiProceduraEsecutivaARuolo

/-! ## Art. 143 — Tasse e diritti per atti giudiziari -/

/-- @fonte tu_versamenti 143 1
Court taxes and fees in the coercive procedure «sono ridotti alla meta' e
prenotati a debito per il recupero nei confronti della parte soccombente,
quando questa non sia l'agente della riscossione.» Returns (amount, booked
as debt). -/
def tasseGiudiziarie143 (ordinarie : Euro) (soccombente : Attore) : Euro × Bool :=
  (ordinarie / 2, soccombente != .agenteRiscossione)

/-- @fonte tu_versamenti 143 2
The agent «non puo' abbandonare il procedimento in seguito al pagamento del
credito, ma deve proseguirlo ai fini del recupero delle tasse e dei diritti
prenotati a debito. In difetto, ne risponde in proprio.» Returns the amount
for which the agent is personally liable. -/
def responsabilitaAgente143 (abbandonato : Bool) (prenotateADebito : Euro) : Euro :=
  if abbandonato then prenotateADebito else 0

/-! ## Art. 144 — Verifiche sui pagamenti delle PA -/

inductive NaturaPagamento144
  | ordinario
  /-- stipendio, salario, altre indennità del rapporto di lavoro, anche da licenziamento -/
  | retribuzione
  /-- compensi art. 56 TU redditi per attività professionale (anche patrocinio a spese dello Stato) -/
  | compensoProfessionale
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 144 1
Excluded savers: those of art. 1 c. 494 l. 145/2018 harmed by banks with
registered office in Italy «poste in liquidazione coatta amministrativa dopo
il 16 novembre 2015 e prima del 16 gennaio 2018». -/
def risparmiatoreEscluso144 (pregiudizioIngiusto sedeBancaItalia : Bool) (dataLca : DataCivile) : Bool :=
  pregiudizioIngiusto && sedeBancaItalia &&
  dataLca.num > (DataCivile.mk 2015 11 16).num && dataLca.num < (DataCivile.mk 2018 1 16).num

structure Pagamento144 where
  /-- payer is a PA of art. 1 c. 2 d.lgs. 165/2001 or a majority publicly owned company -/
  pagatoreObbligato : Bool
  /-- the MEF regulation of c. 4 is in force -/
  regolamentoInVigore : Bool
  importo : Euro
  natura : NaturaPagamento144
  data : DataCivile
  /-- total unpaid from notified cartelle -/
  debitoCartelle : Euro
  /-- company under seizure/confiscation (art. 240-bis c.p., d.lgs. 159/2011) -/
  sequestroOConfisca : Bool := false
  /-- has obtained a dilazione under art. 105 -/
  dilazione105 : Bool := false
  risparmiatoreEscluso : Bool := false
  /-- threshold as changed by MEF decree under c. 5, if any -/
  sogliaDecreto : Option Euro := none

inductive Esito144
  | paga
  /-- does not pay and reports to the agent -/
  | sospendeESegnala
  /-- c. 3-bis: pays `agente` to the agent and `beneficiario` to the payee -/
  | ripartisce (agente beneficiario : Euro)
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 144 5
The c. 1 amount «puo' essere aumentato, in misura comunque non superiore al
doppio, ovvero diminuito» by MEF non-regulatory decree. -/
def sogliaDecretoValida144 (s : Euro) : Bool := 0 < s && s ≤ 2 * euroInteri 5000

/-- @fonte tu_versamenti 144 5 -/
def soglia144 (p : Pagamento144) : Euro :=
  match p.sogliaDecreto with
  | some s => if sogliaDecretoValida144 s then s else euroInteri 5000
  | none => euroInteri 5000

/-- @fonte tu_versamenti 144 1
Before paying «un importo superiore a 5.000 euro» the payer checks whether
the payee is in default on notified cartelle «per un ammontare complessivo
pari almeno a tale importo» and, if so, does not pay and reports to the
agent; not for seized/confiscated companies, those with an art. 105
dilazione, or the protected savers. -/
def verificaComma1 (p : Pagamento144) : Bool :=
  p.importo > soglia144 p && p.debitoCartelle ≥ soglia144 p

def esentato144 (p : Pagamento144) : Bool :=
  !p.pagatoreObbligato || !p.regolamentoInVigore || p.sequestroOConfisca || p.dilazione105
    || p.risparmiatoreEscluso

/-- @fonte tu_versamenti 144 2
For wages «le disposizioni di cui al comma 1 si applicano anche al pagamento
di importi superiori a 2.500 euro»; the debt checked is «pari almeno a 5.000
euro». -/
def verificaComma2 (p : Pagamento144) : Bool :=
  p.natura == .retribuzione && p.importo > euroInteri 2500 && p.debitoCartelle ≥ euroInteri 5000

/-- @fonte tu_versamenti 144 3
Comma 2 applies to wage payments «a decorrere dal 1° gennaio 2026». -/
def comma2Vigente (d : DataCivile) : Bool := d.num ≥ (DataCivile.mk 2026 1 1).num

/-- @fonte tu_versamenti 144 3-bis
Professional fees (art. 56 TU redditi), from 15 June 2026, «anche al
pagamento di importi fino a 5.000 euro»: if the debt is at least 5,000 euro
the payer pays a) the agent up to the debt, b) the payee the excess. -/
def ripartizione3bis (p : Pagamento144) : Option (Euro × Euro) :=
  if p.natura == .compensoProfessionale && p.data.num ≥ (DataCivile.mk 2026 6 15).num
     && p.importo ≤ euroInteri 5000 && p.debitoCartelle ≥ euroInteri 5000
  then some (min p.importo p.debitoCartelle, max 0 (p.importo - p.debitoCartelle))
  else none

/-- Art. 144 cc. 1–3-bis and 5 together. -/
def esito144 (p : Pagamento144) : Esito144 :=
  if esentato144 p then .paga
  else if verificaComma1 p || (verificaComma2 p && comma2Vigente p.data) then .sospendeESegnala
  else match ripartizione3bis p with
    | some (a, b) => .ripartisce a b
    | none => .paga

/-- In c. 3-bis the payment is at most 5,000 euro and the debt at least
5,000 euro, so lettera b) («del beneficiario, nei limiti delle somme
eventualmente eccedenti») never gives the payee anything. -/
theorem lettera_b_3bis_vuota (p : Pagamento144) (a b : Euro)
    (h : ripartizione3bis p = some (a, b)) : b = 0 := by
  unfold ripartizione3bis at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, hb⟩ := h
    subst hb
    simp only [euroInteri] at hc
    have h1 : (p.importo : Int) ≤ 500000 := hc.1.2
    have h2 : (p.debitoCartelle : Int) ≥ 500000 := hc.2
    exact Int.max_eq_left (Int.sub_nonpos_of_le (Int.le_trans h1 h2))
  · simp at h

/-! ## Art. 145 — Espropriazione forzata -/

/-- Actions open to the agent (art. 145 c. 1). -/
inductive AzioneAgente145
  | espropriazioneForzata | azioneCautelare | azioneConservativa | altraTutelaCreditore
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 145 1
«Per la riscossione delle somme non pagate l'agente della riscossione procede
a espropriazione forzata sulla base del ruolo, che costituisce titolo
esecutivo»; it may also bring precautionary and conservative actions and any
other action of a creditor. The roll is the enforceable title: no further
title is required. -/
def azioneAmmessa145 (_a : AzioneAgente145) (sommeNonPagate : Bool) : Bool := sommeNonPagate

/-- @fonte tu_versamenti 145 2
Payments to the creditor or sgravi «effettuati in una data successiva a
quella di iscrizione a ruolo, devono essere tempestivamente comunicati
dall'ente creditore all'agente della riscossione.» -/
def obbligoComunicazione145 : Obbligo :=
  { obbligato := .enteCreditore, destinatario := some .agenteRiscossione }

/-- @fonte tu_versamenti 145 2 -/
def daComunicare145 (dataIscrizione dataPagamentoOSgravio : Giorno) : Bool :=
  dataPagamentoOSgravio > dataIscrizione

/-- @fonte tu_versamenti 145 3
The procedure follows the ordinary rules for the asset «in quanto non
derogate dalle disposizioni del presente capo e con esso compatibili»; its
acts are served as under art. 102. -/
def normaOrdinariaApplicabile145 (derogataDalCapo compatibile : Bool) : Bool :=
  !derogataDalCapo && compatibile

/-- @fonte tu_versamenti 145 4
«Le funzioni demandate agli ufficiali giudiziari sono esercitate dagli
ufficiali della riscossione.» -/
def esercenteFunzione145 : Attore → Attore
  | .ufficialeGiudiziario => .ufficialeRiscossione
  | a => a

/-- @fonte tu_versamenti 145 5
Debts up to 1,000 euro: «non si procede alle azioni cautelari ed esecutive
prima del decorso di centoventi giorni dall'invio, mediante posta ordinaria,
di una comunicazione contenente il dettaglio delle iscrizioni a ruolo», unless
the Agenzia notified the unsuitability of the documentation (art. 120 c. 3). -/
def azioniAmmesse145_5 (debito : Euro) (inidoneitaNotificata : Bool)
    (invioComunicazione : Option Giorno) (oggi : Giorno) : Bool :=
  if debito ≤ euroInteri 1000 && !inidoneitaNotificata then
    match invioComunicazione with
    | some i => decorso i 120 oggi
    | none => false
  else true

/-- @fonte tu_versamenti 145 6
In enforcement for debts to the Treasury or to social-security bodies, the
debtor is not charged the sanctions «dalla data di inizio dell'evento lesivo
… fino al termine di scadenza delle sospensioni e della proroga» of art. 20
cc. 1–4 l. 44/1999 (victims of extortion and usury). -/
def sanzioneACaricoEsecutato145 (debitoErarialeOPrevidenziale : Bool)
    (inizioEventoLesivo fineSospensioni : Option Giorno) (dataSanzione : Giorno) : Bool :=
  match debitoErarialeOPrevidenziale, inizioEventoLesivo, fineSospensioni with
  | true, some i, some f => !(i ≤ dataSanzione && dataSanzione ≤ f)
  | _, _, _ => true

/-! ## Art. 146 — Termine per l'inizio dell'esecuzione -/

/-- @fonte tu_versamenti 146 1
Expropriation «quando e' inutilmente decorso il termine di sessanta giorni
dalla notificazione della cartella», saving dilazione and suspension. -/
def termineCartellaDecorso (notificaCartella oggi : Giorno) (dilazioneOSospensione : Bool) : Bool :=
  decorso notificaCartella 60 oggi && !dilazioneOSospensione

/-- @fonte tu_versamenti 146 2
If not started within a year of the cartella, expropriation must be preceded
by an avviso intimating payment «entro cinque giorni». -/
def avvisoNecessario146 (notificaCartella : DataCivile) (oggi : Giorno) : Bool :=
  oggi > aggiungiAnni notificaCartella 1

/-- @fonte tu_versamenti 146 3
The avviso follows the Agenzia's model and «perde efficacia trascorso un anno
dalla data della notifica». -/
def avvisoEfficace146 (notificaAvviso : DataCivile) (oggi : Giorno) : Bool :=
  oggi ≤ aggiungiAnni notificaAvviso 1

/-- Art. 146 together: expropriation may start on `oggi`. -/
def espropriazioneIniziabile (notificaCartella : DataCivile) (dilazioneOSospensione : Bool)
    (notificaAvviso : Option DataCivile) (oggi : Giorno) : Bool :=
  termineCartellaDecorso notificaCartella.num oggi dilazioneOSospensione &&
  (!avvisoNecessario146 notificaCartella oggi ||
    match notificaAvviso with
    | some a => decorso a.num 5 oggi && avvisoEfficace146 a oggi
    | none => false)

/-! ## Art. 147 — Misure cautelari dell'ufficio -/

/-- @fonte tu_versamenti 147 1
Precautionary measures taken under art. 74 TU giustizia tributaria
«conservano, senza bisogno di alcuna formalita' o annotazione, la loro
validita' e il loro grado a favore dell'agente della riscossione che ha in
carico il ruolo», which may execute on the seized or mortgaged goods, subject
to art. 177. -/
def misuraValePerAgente147 (adottataArt74 agenteHaInCaricoRuolo : Bool) : Bool :=
  adottataArt74 && agenteHaInCaricoRuolo

/-- @fonte tu_versamenti 147 1 -/
def esecuzioneSuBeniCautelati147 (adottataArt74 agenteHaInCaricoRuolo limiti177Rispettati : Bool) : Bool :=
  misuraValePerAgente147 adottataArt74 agenteHaInCaricoRuolo && limiti177Rispettati

/-! ## Art. 148 — Surroga dell'agente -/

structure Surroga148 where
  /-- another expropriation on the debtor's goods is pending -/
  altraProceduraPendente : Bool
  /-- declaration to the giudice dell'esecuzione, naming the credit -/
  dichiarazione : Giorno
  creditoIndicato : Bool
  /-- day the declaration was served on the creditor and on the debtor -/
  notifica : Giorno
  /-- day the creditor or debtor paid the agent's credit, if ever -/
  pagamentoAgente : Option Giorno
  aggiudicazioneOAssegnazione : Option Giorno

/-- @fonte tu_versamenti 148 1
The agent may declare to the judge «di volersi surrogare al creditore
procedente, indicando il credito»; the declaration is served on that
creditor and on the debtor. -/
def dichiarazioneSurrogaValida (s : Surroga148) : Bool :=
  s.altraProceduraPendente && s.creditoIndicato && s.notifica ≥ s.dichiarazione

/-- @fonte tu_versamenti 148 3
«L'agente della riscossione puo' esercitare il diritto di surroga fino al
momento dell'aggiudicazione o dell'assegnazione.» -/
def surrogaTempestiva (s : Surroga148) : Bool :=
  match s.aggiudicazioneOAssegnazione with
  | some a => s.dichiarazione ≤ a
  | none => true

/-- @fonte tu_versamenti 148 2
If within ten days of service the creditor or debtor have not paid the
agent's credit, «lo stesso agente resta surrogato negli atti esecutivi gia'
iniziati e li prosegue secondo le norme del presente titolo». -/
def surrogato148 (s : Surroga148) : Bool :=
  dichiarazioneSurrogaValida s && surrogaTempestiva s &&
  match s.pagamentoAgente with
  | some p => !entro s.notifica 10 p
  | none => true

/-! ## Art. 149 — Procedimento di vendita -/

/-- @fonte tu_versamenti 149 1
The sale is made by public auction or the other forms of this decree «a cura
dell'agente della riscossione, senza necessita' di autorizzazione
dell'autorita' giudiziaria». -/
def venditaRegolare149 (curataDaAgente formaPrevista : Bool) : Bool := curataDaAgente && formaPrevista

/-- @fonte tu_versamenti 149 2
«L'incanto e' tenuto e verbalizzato dall'ufficiale della riscossione.» -/
def incantoTenutoDa149 : Attore := .ufficialeRiscossione

/-- @fonte tu_versamenti 149 3
The debtor may sell the seized or mortgaged asset «al valore determinato ai
sensi degli articoli 165, 180 e 181, comma 3, lettera b), con il consenso
dell'agente della riscossione», who joins the deed and receives the whole
price. (Read as: not below that value.) -/
def venditaDebitoreAmmessa149 (consensoAgente : Bool) (prezzo valoreDeterminato : Euro) : Bool :=
  consensoAgente && prezzo ≥ valoreDeterminato

/-- @fonte tu_versamenti 149 3
«L'eccedenza del corrispettivo rispetto al debito e' rimborsata al debitore
entro i dieci giorni lavorativi successivi all'incasso.» Returns (excess,
deadline). -/
def rimborsoEccedenza149 (lavorativo : Giorno → Bool) (corrispettivo debito : Euro) (incasso : Giorno) :
    Euro × Giorno :=
  (max 0 (corrispettivo - debito), giornoLavorativoN lavorativo incasso 10)

/-- @fonte tu_versamenti 149 4
The debtor's sale «deve aver luogo entro i cinque giorni antecedenti la data
fissata … per il primo incanto» (or the new date after an art. 181 c. 3 b)
appointment). Read as: no later than the fifth day before. -/
def venditaDebitoreTempestiva149 (primoIncanto vendita : Giorno) : Bool := vendita ≤ primoIncanto - 5

/-- @fonte tu_versamenti 149 5
If no sale took place and a second auction is needed, the debtor may still
sell «entro il giorno che precede tale incanto … al prezzo stabilito ai
sensi degli articoli 166 e 182». -/
def venditaPrimaSecondoIncanto149 (secondoIncanto vendita : Giorno) (prezzo prezzoSecondoIncanto : Euro) : Bool :=
  vendita < secondoIncanto && prezzo ≥ prezzoSecondoIncanto

/-- @fonte tu_versamenti 149 6
Buildings without cadastral rent: with the agent's consent, sale at the
value of the Agenzia's binding appraisal requested by the debtor; the
appraisal cost is borne by the debtor and paid with the price «ovvero, in
mancanza di vendita, entro il termine di novanta giorni dalla consegna della
perizia»; after that the agent may collect it coercively with the spese
esecutive of art. 209 c. 3 a) b). -/
def costoPeriziaRiscuotibileCoattivamente149 (consegnaPerizia oggi : Giorno) (venduto pagato : Bool) : Bool :=
  !venduto && !pagato && decorso consegnaPerizia 90 oggi

/-- @fonte tu_versamenti 149 6 -/
def venditaSenzaRenditaAmmessa149 (immobileSenzaRendita consensoAgente richiestaDebitore : Bool)
    (prezzo valorePerizia : Euro) : Bool :=
  immobileSenzaRendita && consensoAgente && richiestaDebitore && prezzo ≥ valorePerizia

/-! ## Art. 150 — Cessazione dell'efficacia del pignoramento -/

/-- @fonte tu_versamenti 150 1
«Il pignoramento perde efficacia quando dalla sua esecuzione sono trascorsi
duecento giorni senza che sia stato effettuato il primo incanto.» `giorni`
is 200 save art. 159 c. 2 (360). -/
def pignoramentoEfficace (giorni : Nat := 200) (esecuzione : Giorno) (primoIncanto : Option Giorno)
    (oggi : Giorno) : Bool :=
  match primoIncanto with
  | some p => p ≤ esecuzione + giorni || oggi ≤ esecuzione + giorni
  | none => oggi ≤ esecuzione + giorni

/-- @fonte tu_versamenti 150 2
If the seizure was registered, the agent, in case of c. 1 «e in ogni altro
caso di estinzione del procedimento, richiede entro dieci giorni al
conservatore la cancellazione della trascrizione». -/
def obbligoCancellazione150 : Obbligo :=
  { obbligato := .agenteRiscossione, destinatario := some .conservatoreRegistri, termineGiorni := some 10 }

/-! ## Art. 151 — Intervento dei creditori -/

/-- @fonte tu_versamenti 151 1
Intervening creditors «debbono notificare all'agente della riscossione un atto
contenente le indicazioni prescritte dall'articolo 499, secondo comma» c.p.c. -/
def interventoValido151 (notificatoAgente indicazioni499 : Bool) : Bool := notificatoAgente && indicazioni499

/-- Procedural rights a creditor could claim in the agent's enforcement. -/
inductive Diritto151
  | partecipazioneDistribuzione
  /-- giving impulse to the procedure, provoking the sale, etc. -/
  | impulsoProcedura
  | sceltaBeniPignorare
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 151 2
«L'intervento conferisce ai creditori soltanto il diritto di partecipare
alla distribuzione della somma ricavata dalla vendita dei beni pignorati.»
An intervening creditor has that right and no other. -/
def dirittoInterveniente151 (d : Diritto151) (interventoValido : Bool) : Bool :=
  interventoValido && d == .partecipazioneDistribuzione

/-- @fonte tu_versamenti 151 3
Unsecured creditors intervening after the first-auction date (or, in
garnishment, after the assignment date) share only what remains after the
agent, the secured creditors and the timely unsecured creditors are paid. -/
def residuoPerTardivi151 (ricavato agente privilegiati chirografariTempestivi : Euro) : Euro :=
  max 0 (ricavato - agente - privilegiati - chirografariTempestivi)

/-- @fonte tu_versamenti 151 3 -/
def chirografarioTardivo151 (chirografario : Bool) (intervento dataRiferimento : Giorno) : Bool :=
  chirografario && intervento > dataRiferimento

/-! ## Art. 152 — Divieto di acquisto -/

/-- @fonte tu_versamenti 152 1
«l'agente della riscossione non puo' chiedere l'assegnazione dei beni
pignorati, ne' rendersi acquirente dei medesimi negli incanti, neppure per
interposta persona.» -/
def acquistoOAssegnazioneAmmessi152 (richiedente : Attore) (interpostaPersonaDellAgente : Bool) : Bool :=
  richiedente != .agenteRiscossione && !interpostaPersonaDellAgente

end LeanLeggi.Codice.Versamenti.ParteB
