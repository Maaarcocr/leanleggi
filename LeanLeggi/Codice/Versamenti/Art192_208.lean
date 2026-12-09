import LeanLeggi.Codice.Versamenti.Art177_191
/-!
# TU versamenti e riscossione: artt. 192–208
(assistenza reciproca nel recupero dei crediti, direttiva 2010/24/UE)

@nonnormativo tu_versamenti 194 5 organizational: the offices are set up within existing structures of the Dipartimento delle finanze and the Agenzie
@nonnormativo tu_versamenti 208 1 financial invariance clause («non devono derivare nuovi o maggiori oneri»)
-/
namespace LeanLeggi.Codice.Versamenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 192 — Ambito di applicazione -/

/-- Kinds of claims for mutual recovery assistance (art. 192). -/
inductive Credito192
  /-- @fonte tu_versamenti 192 1 a — taxes and duties of any kind levied by or for a Member State, its subdivisions or the Union -/
  | tributoODazio
  /-- @fonte tu_versamenti 192 1 b — refunds, interventions and other EAGF/EAFRD measures -/
  | feagaFeasr
  /-- @fonte tu_versamenti 192 1 c — levies in the sugar common market organisation -/
  | zucchero
  /-- @fonte tu_versamenti 192 1 d — administrative penalties, fines and surcharges on a)–c) claims, imposed or confirmed by the competent authorities -/
  | sanzioneAmministrativa (relativaACreditoAc irrogataOConfermata : Bool)
  /-- @fonte tu_versamenti 192 1 e — fees for certificates in procedures on duties or taxes -/
  | corrispettivoCertificati
  /-- @fonte tu_versamenti 192 1 f — interest and costs on a)–e) claims for which assistance may be requested -/
  | interessiESpese (relativiACreditoAmmissibile : Bool)
  /-- @fonte tu_versamenti 192 2 a — compulsory social-security contributions -/
  | contributoPrevidenziale
  /-- @fonte tu_versamenti 192 2 b — fees other than those of c. 1 e) -/
  | altroCorrispettivo
  /-- @fonte tu_versamenti 192 2 c — contractual dues such as consideration for public utilities -/
  | dirittoContrattuale
  /-- @fonte tu_versamenti 192 2 d — criminal pecuniary penalties -/
  | sanzionePenale
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 192 1
«Le disposizioni del presente titolo si applicano ai crediti relativi» to
a)–f); @fonte tu_versamenti 192 2 they «non si applicano» to a)–d). -/
def ambito192 : Credito192 → Bool
  | .tributoODazio | .feagaFeasr | .zucchero | .corrispettivoCertificati => true
  | .sanzioneAmministrativa r i => r && i
  | .interessiESpese r => r
  | .contributoPrevidenziale | .altroCorrispettivo | .dirittoContrattuale | .sanzionePenale => false

/-! ## Art. 193 — Definizioni -/

inductive TipoUfficio193
  /-- @fonte tu_versamenti 193 1 c — «ufficio centrale di collegamento»: main national office for contacts with the Commission and other Member States -/
  | centrale
  /-- @fonte tu_versamenti 193 1 d — «ufficio di collegamento»: national office for contacts with other Member States on 192 c. 1 claims -/
  | collegamento
  | servizioCollegamento
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 193 1 a
«autorita' richiedente»: a central liaison office, liaison office or liaison
department of a Member State «che presenta una domanda di assistenza per uno
dei crediti di cui all'articolo 192». -/
def autoritaRichiedente193 (t : TipoUfficio193) (presentaDomanda creditoInAmbito : Bool) : Bool :=
  t != .altro && presentaDomanda && creditoInAmbito

/-- @fonte tu_versamenti 193 1 b
«autorita' adita»: such an office «che riceve una domanda di assistenza». -/
def autoritaAdita193 (t : TipoUfficio193) (riceveDomanda creditoInAmbito : Bool) : Bool :=
  t != .altro && riceveDomanda && creditoInAmbito

inductive Persona193
  /-- @fonte tu_versamenti 193 1 e — 1) natural person -/
  | personaFisica
  /-- @fonte tu_versamenti 193 1 e — 2) legal person -/
  | personaGiuridica
  /-- @fonte tu_versamenti 193 1 e — 3) association without legal personality but with capacity to act -/
  | associazione (capacitaAtti : Bool)
  /-- @fonte tu_versamenti 193 1 e — 4) any legal arrangement owning or managing assets subject to a covered tax -/
  | istitutoGiuridico (beniSoggettiATributo : Bool)
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 193 1 e -/
def persona193 : Persona193 → Bool
  | .personaFisica | .personaGiuridica => true
  | .associazione c => c
  | .istitutoGiuridico b => b

/-- Basis of enforcement measures in the requested State. -/
inductive TitoloRecupero
  | titoloUniforme | titoloIniziale | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 193 1 f
The uniform instrument «costituisce l'unica base per le misure di recupero e
le misure cautelari adottate nello Stato membro adito e non e' oggetto di
alcun atto di riconoscimento, completamento o sostituzione». Returns whether
`t` is a valid basis and whether recognition is required. -/
def basePerMisure193 (t : TitoloRecupero) : Bool × Bool := (t == .titoloUniforme, false)

/-- @fonte tu_versamenti 193 1 g
«modulo standard di notifica (UNF)»: accompanies a notification request and
describes the documents to be served. -/
inductive ModuloStandard193 | unf | uipe | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 193 1 g -/
def moduloRichiestaNotifica193 (m : ModuloStandard193) : Bool := m == .unf

inductive MezzoTrasmissione | elettronicoFili | elettronicoRadio | elettronicoOttico
  | elettronicoAltroElettromagnetico | cartaceo
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 193 1 h
«per via elettronica»: by electronic processing and storage equipment, over
wire, radio, optical or other electromagnetic means. -/
def perViaElettronica193 (m : MezzoTrasmissione) : Bool := m != .cartaceo

/-- @fonte tu_versamenti 193 1 i
«rete CCN»: the common EU platform for all electronic transmissions between
requesting and requested authorities in taxation. -/
def reteCcn193 (trasmissioneTraAutoritaFiscali elettronica : Bool) : Bool :=
  trasmissioneTraAutoritaFiscali && elettronica

/-! ## Art. 194 — Organizzazione -/

/-- @fonte tu_versamenti 194 1
«L'autorita' competente per il territorio nazionale e' il direttore generale
delle finanze.» -/
def autoritaCompetente194 : Attore := .direttoreGeneraleFinanze

inductive UfficioCollegamento194
  /-- @fonte tu_versamenti 194 2 a -/
  | agenziaEntrate
  /-- @fonte tu_versamenti 194 2 b -/
  | agenziaDogane
  /-- @fonte tu_versamenti 194 2 c -/
  | dipartimentoFinanze
  deriving DecidableEq, Repr

/-- Legal basis of the competence on the tax concerned. -/
inductive BaseCompetenza
  | artt62e64Dlgs300 | art63Dlgs300 | dpr43del2008
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 194 3
Each liaison office makes and receives requests for the taxes within its
competence: a) Agenzia entrate (artt. 62, 64 d.lgs. 300/1999); b) Agenzia
dogane (art. 63); c) Dipartimento finanze (d.P.R. 43/2008). -/
def ufficioCompetente194 : BaseCompetenza → UfficioCollegamento194
  | .artt62e64Dlgs300 => .agenziaEntrate
  | .art63Dlgs300 => .agenziaDogane
  | .dpr43del2008 => .dipartimentoFinanze

/-- @fonte tu_versamenti 194 2
The national authorities entitled to make and receive requests are the three
liaison offices of c. 2 a)–c). -/
def uffici194 : List UfficioCollegamento194 := [.agenziaEntrate, .agenziaDogane, .dipartimentoFinanze]

/-- @fonte tu_versamenti 194 4
The DG finanze designates by measure the central liaison office and the
liaison office of c. 3 c). -/
inductive UfficioDesignato194 | centraleDiCollegamento | collegamentoDipartimentoFinanze | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 194 4 -/
def designatoDa194 : UfficioDesignato194 → Option Attore
  | .altro => none
  | _ => some .direttoreGeneraleFinanze

/-! ## Art. 195 — Informazioni -/

/-- @fonte tu_versamenti 195 1
Liaison offices give the requesting authority all useful information, using
data acquired under the TU adempimenti (artt. 1–10, 12–14) and TU sanzioni
(artt. 63–64), and the powers of art. 159 c. 2 l) TU adempimenti; the office
of art. 194 c. 3 c) needs the DG finanze's authorization for those powers. -/
def poteriIstruttoriUsabili195 (u : UfficioCollegamento194) (autorizzazioneDg : Bool) : Bool :=
  u != .dipartimentoFinanze || autorizzazioneDg

/-- @fonte tu_versamenti 195 2
Information is not given when it «puo' rivelare un segreto commerciale,
industriale o professionale», could prejudice security or public order, or
could not be obtained for similar domestic claims. -/
def informazioneFornibile195 (segreto sicurezzaOrdinePubblico nonOttenibileInterno : Bool) : Bool :=
  !segreto && !sicurezzaOrdinePubblico && !nonOttenibileInterno

/-- @fonte tu_versamenti 195 3
Liaison offices inform the requesting authority of the grounds for refusal. -/
def obbligoMotivazioneRifiuto195 : Obbligo :=
  { obbligato := .ufficioCollegamento, destinatario := some .autoritaRichiedente }

/-- @fonte tu_versamenti 195 4
Requests to other Member States are made by the liaison offices according
to their competence (art. 194 c. 3). -/
def richiedenteUscita195 (b : BaseCompetenza) : UfficioCollegamento194 := ufficioCompetente194 b

/-! ## Art. 196 — Scambio senza richiesta -/

/-- @fonte tu_versamenti 196 1
For a refund «di dazi o imposte, diversi dall'imposta sul valore aggiunto»
to a person established or resident in another Member State, the liaison
offices «possono informare» that State. -/
def informazioneSpontaneaAmmessa196 (rimborso iva stabilitoAltroStato : Bool) : Bool :=
  rimborso && !iva && stabilitoAltroStato

/-! ## Art. 197 — Funzionari di altri Stati -/

/-- @fonte tu_versamenti 197 1
Officials authorized by the requesting authority may be present in the
national tax offices and during administrative inquiries and court
proceedings, «previo accordo e secondo le modalita' stabilite dall'Autorita'
competente italiana». -/
def presenzaAmmessa197 (accordo modalitaRispettate : Bool) : Bool := accordo && modalitaRispettate

/-- @fonte tu_versamenti 197 2
They «devono produrre, in qualsiasi momento, un mandato scritto da cui
risulti la loro identita' e la loro qualifica ufficiale». -/
def presenzaRegolare197 (accordo modalitaRispettate mandatoScrittoProdotto : Bool) : Bool :=
  presenzaAmmessa197 accordo modalitaRispettate && mandatoScrittoProdotto

/-! ## Art. 198 — Notifica -/

/-- @fonte tu_versamenti 198 1
Assistance for service may be asked «solo: a) se non sia in grado di
provvedere direttamente alla notifica …; b) qualora tale notifica dia luogo a
difficolta' eccessive.» -/
def notificaAssistitaAmmessa198 (incapaceDiNotificare difficoltaEccessive : Bool) : Bool :=
  incapaceDiNotificare || difficoltaEccessive

/-- @fonte tu_versamenti 198 2
The request is accompanied by the standard notification form of Reg.
1189/2011. -/
def richiestaNotificaCompleta198 (moduloUnf : Bool) : Bool := moduloUnf

/-- @fonte tu_versamenti 198 3
When c. 1 is met, on request the competent liaison offices serve on the
addressee all documents, judicial included, on 192 c. 1 claims, with the
UNF form. -/
def notificaDovuta198 (incapace difficolta moduloUnf creditoInAmbito : Bool) : Bool :=
  notificaAssistitaAmmessa198 incapace difficolta && moduloUnf && creditoInAmbito

/-- @fonte tu_versamenti 198 4
The DF liaison office uses the agent, who serves under art. 102 at the
address given «entro il termine indicato nel modulo standard di notifica». -/
def notificaAgenteTempestiva198 (termineModulo notifica : Giorno) : Bool := notifica ≤ termineModulo

/-- @fonte tu_versamenti 198 5
Omitted or late service: administrative sanction «da 100 euro a 1.000 euro»,
not applied when the documents were not delivered to the agent «almeno due
mesi prima della scadenza del termine»; imposed by the DF office designated
by the DG. Returns the range (min, max) when due. -/
def sanzione198 (omessaOTardiva : Bool) (consegnaDocumenti : Giorno) (scadenza : DataCivile) : Option (Euro × Euro) :=
  -- two months before the deadline: the same day two months earlier
  let (y, m) := if scadenza.mese > 2 then (scadenza.anno, scadenza.mese - 2) else (scadenza.anno - 1, scadenza.mese + 10)
  let dueMesiPrima := (DataCivile.mk y m (min scadenza.giorno (giorniDelMese y m))).num
  if omessaOTardiva && consegnaDocumenti ≤ dueMesiPrima then some (euroInteri 100, euroInteri 1000) else none

/-- @fonte tu_versamenti 198 6
Notification costs as under art. 209 c. 3 b); the agent is paid by the
Treasury «12,81 euro per ciascuna notifica effettuata» (updatable by MEF
decree), paid «entro il mese di gennaio dell'anno successivo». Returns
(fee, payment deadline). -/
def compensoNotifiche198 (notifiche : Nat) (anno : Int) (compensoAggiornato : Option Euro := none) : Euro × Giorno :=
  ((compensoAggiornato.getD 1281) * notifiche, (DataCivile.mk (anno + 1) 1 31).num)

/-- @fonte tu_versamenti 198 7
Liaison offices promptly inform the requesting authority of the follow-up
and of the date of service. -/
def obbligoInformazioneNotifica198 : Obbligo :=
  { obbligato := .ufficioCollegamento, destinatario := some .autoritaRichiedente }

inductive ModoNotificaInterna198 | normeInterne | raccomandata | postaElettronica
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 198 8
Service of documents on 192 c. 1 claims is made directly by national offices
under national law «e, ove non previsto, per raccomandata o per posta
elettronica». -/
def modoNotificaAmmesso198 (normaInternaPrevista : Bool) (m : ModoNotificaInterna198) : Bool :=
  if normaInternaPrevista then m == .normeInterne else m != .normeInterne

/-- @fonte tu_versamenti 198 9
When c. 1 is met, the liaison offices request service from other Member
States. -/
def richiestaNotificaUscita198 (incapace difficolta : Bool) : Bool := notificaAssistitaAmmessa198 incapace difficolta

/-! ## Art. 199 — Recupero -/

/-- @fonte tu_versamenti 199 1 a
Recovery may be requested «se e fino a quando il credito o il titolo che ne
permette l'esecuzione non sono contestati …, salva l'espressa richiesta
motivata di procedere comunque al recupero». -/
def condizioneA199 (contestato richiestaMotivata : Bool) : Bool := !contestato || richiestaMotivata

/-- @fonte tu_versamenti 199 1 b
… and only once domestic recovery procedures started, unless 1) there are no
assets or they will not pay in full and the authority has specific
information on assets in Italy, or 2) recourse to them would be excessively
difficult. -/
def condizioneB199 (procedureAvviate nessunBeneOIncapienza infoBeniInItalia eccessivamenteDifficoltoso : Bool) : Bool :=
  procedureAvviate || (nessunBeneOIncapienza && infoBeniInItalia) || eccessivamenteDifficoltoso

/-- @fonte tu_versamenti 199 2
Requests are accompanied by the uniform instrument (Reg. 1189/2011 form),
drawn from the initial title; «Un unico titolo uniforme puo' riguardare anche
crediti diversi.» -/
def domandaRecuperoCompleta199 (titoloUniforme conformeTitoloIniziale : Bool) : Bool :=
  titoloUniforme && conformeTitoloIniziale

/-- @fonte tu_versamenti 199 3
On request and under the uniform instrument, the offices, after checking the
request, entrust collection to the agent «in deroga alle disposizioni in
materia di iscrizione a ruolo», enforcement included. -/
def affidamentoAgente199 (domandaCompleta verificaPositiva : Bool) : Option Attore :=
  if domandaCompleta && verificaPositiva then some .agenteRiscossione else none

/-- @fonte tu_versamenti 199 4
A uniform instrument covering claims of different offices gives rise to a
single entrustment through one office, named by the c. 3 measure. -/
def numeroAffidamenti199 (ufficiCompetenti : List UfficioCollegamento194) : Nat :=
  if ufficiCompetenti.isEmpty then 0 else 1

/-- @fonte tu_versamenti 199 5
The agent informs the debtor by simple registered letter that it took the
sums in charge, attaching the uniform instrument. -/
def obbligoInformativaDebitore199 : Obbligo := { obbligato := .agenteRiscossione, destinatario := some .debitore }

/-- @fonte tu_versamenti 199 6
Under the uniform instrument and «senza la preventiva notifica della cartella
di pagamento o di altra intimazione», the agent may expropriate at any time;
the art. 178 mortgage may be registered on the same title. -/
def espropriazioneSuTitoloUniforme199 (titoloUniforme : Bool) : Bool := titoloUniforme

/-- @fonte tu_versamenti 199 7
Showing the extract of the uniform instrument as transmitted «tiene luogo, a
tutti gli effetti, dell'esibizione dell'atto stesso» when the agent attests
its provenance. -/
def estrattoEquivalente199 (attestazioneProvenienza : Bool) : Bool := attestazioneProvenienza

/-- @fonte tu_versamenti 199 8
The agent is reimbursed the fixed costs, «interamente a carico del debitore»,
and enforcement expenses, under art. 209. -/
def rimborsiAgente199 (costiFissi speseProcedure : Euro) : Euro × Attore := (costiFissi + speseProcedure, .debitore)

/-- @fonte tu_versamenti 199 9
References to the roll and the cartella mean the uniform instrument;
references to sums entered in the roll mean the sums entrusted; otherwise
parte I titoli IV–VI and parte II titolo I apply. -/
def equivalenzaRiferimenti199 (t : TitoloRecupero) : Bool := t == .titoloUniforme

/-- @fonte tu_versamenti 199 10
Claims on taxes not levied in Italy follow the income-tax rules and are
entrusted to the Agenzia delle entrate. -/
def regimeTributoEstero199 (tributoNonRiscossoInItalia : Bool) : Option (Bool × Attore) :=
  if tributoNonRiscossoInItalia then some (true, .agenziaEntrate) else none

/-- @fonte tu_versamenti 199 11
Default interest of art. 111 accrues «a partire dalla data di ricevimento
della domanda di recupero». `tassoGiornaliero` = art. 111 interest for one
day on the amount. -/
def interessiMora199 (interessiArt111 : Nat → Euro) (ricevimento pagamento : Giorno) : Euro :=
  interessiArt111 (pagamento - ricevimento).toNat

/-- @fonte tu_versamenti 199 12
Deferrals or instalments may be granted within national limits; the
offices inform the requesting authority. -/
def dilazioneConcedibile199 (entroLimitiNazionali : Bool) : Bool := entroLimitiNazionali

/-- @fonte tu_versamenti 199 13
Foreign claims «non godono del grado di prelazione di crediti analoghi sorti
nel territorio nazionale, salvo diverso accordo». -/
def prelazione199 (accordo : Bool) : Bool := accordo

/-- @fonte tu_versamenti 199 14
Default interest and instalment interest collected «vanno rimesse
all'autorita' richiedente». -/
def destinatarioInteressi199 : Attore := .autoritaRichiedente

/-! ## Art. 200 — Controversie -/

/-- @fonte tu_versamenti 200 1
Disputes on the claim, the initial title, the uniform instrument or the
service made by the requesting State go before that State's bodies. -/
def foroRichiedente200 (contestaCreditoOTitoliONotificaRichiedente : Bool) : Bool :=
  contestaCreditoOTitoliONotificaRichiedente

/-- @fonte tu_versamenti 200 2
If such an action is brought before a national body during recovery, the
offices inform the requested authority, stating the uncontested elements. -/
def obbligoInformazioneContestazione200 : Obbligo :=
  { obbligato := .ufficioCollegamento, destinatario := some .autoritaAdita }

/-- @fonte tu_versamenti 200 3
On notice of a challenge in the requesting State the offices suspend
enforcement «fino alla decisione del predetto organo», «salva istanza
contraria formulata dalla stessa autorita' richiedente». -/
def sospensioneEsecuzione200 (impugnazioneNotificata istanzaContraria decisione : Bool) : Bool :=
  impugnazioneNotificata && !istanzaContraria && !decisione

/-- @fonte tu_versamenti 200 4
On request, and where necessary, precautionary measures are sought under
art. 74 TU giustizia tributaria. -/
def cautelariRichiedibili200 (domandaRichiedente necessarie : Bool) : Bool := domandaRichiedente && necessarie

/-- @fonte tu_versamenti 200 5
If recovery of a contested claim went ahead on a motivated request and the
debtor wins, the requesting authority returns the amount recovered plus any
further sum due under the requested State's law. -/
def restituzione200 (procedutoSuRichiestaMotivata esitoFavorevoleDebitore : Bool)
    (recuperato ulterioriSomme : Euro) : Euro :=
  if procedutoSuRichiestaMotivata && esitoFavorevoleDebitore then recuperato + ulterioriSomme else 0

/-- @fonte tu_versamenti 200 6
Disputes on service or enforcement acts of the requested State go before
that State's bodies. -/
def foroAdito200 (contestaNotificaOAttiEsecutiviAdito : Bool) : Bool := contestaNotificaOAttiEsecutiviAdito

/-- @fonte tu_versamenti 200 7
With a pending mutual agreement procedure that may affect the claim,
recovery is suspended until it ends, «a meno che si tratti di un caso di
estrema urgenza per frode o insolvenza»; precautionary measures remain
available (c. 4). -/
def sospensioneProceduraAmichevole200 (proceduraInCorso incideSulCredito urgenzaFrodeOInsolvenza : Bool) : Bool :=
  proceduraInCorso && incideSulCredito && !urgenzaFrodeOInsolvenza

/-! ## Art. 201 — Modifica o ritiro -/

/-- @fonte tu_versamenti 201 1
When a request must be amended or withdrawn the offices immediately inform
the requested authority, stating the reasons. -/
def obbligoComunicazioneModifica201 : Obbligo :=
  { obbligato := .ufficioCollegamento, destinatario := some .autoritaAdita, termineGiorni := some 0 }

/-- What the offices send to the requested authority (art. 201 c. 2). -/
structure Invio201 where
  decisione : Bool
  nuovoTitoloUniforme : Bool
  nuovaRichiesta : Bool
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 201 2
If the amendment follows a decision on an art. 200 c. 1 appeal, the offices
send the decision with a new uniform instrument; if the claim increases,
also a new request. -/
def invio201 (dovutaADecisione : Bool) (vecchio nuovo : Euro) : Invio201 :=
  ⟨dovutaADecisione, dovutaADecisione, dovutaADecisione && nuovo > vecchio⟩

/-- @fonte tu_versamenti 201 3
Amended request reducing the claim: recovery continues on the new
instrument only for the residual amount (art. 222 applies); increasing it:
the further amount is collected by a new entrustment (artt. 199–200 apply).
Returns (amount still pursued under the old charge, new charge). -/
def effettoModifica201 (vecchio nuovo giaRiscosso : Euro) : Euro × Euro :=
  if nuovo ≤ vecchio then (max 0 (nuovo - giaRiscosso), 0) else (max 0 (vecchio - giaRiscosso), nuovo - vecchio)

/-! ## Art. 202 — Misure cautelari -/

/-- @fonte tu_versamenti 202 1
Precautionary measures are sought on request when the claim or title is
contested or no enforceable title exists yet, «a condizione che l'adozione di
misure cautelari sia consentita, in una situazione analoga, anche dalla
legislazione nazionale e dalle prassi amministrative vigenti nello Stato
membro richiedente». -/
def cautelariAmmesse202 (domanda contestatoOSenzaTitolo consentiteNelloStatoRichiedente : Bool) : Bool :=
  domanda && contestatoOSenzaTitolo && consentiteNelloStatoRichiedente

/-- @fonte tu_versamenti 202 2
The request comes with the enforceable title or the document drawn up for
precautionary measures in that State; «Tale documento ha diretta e immediata
efficacia nell'ordinamento interno.» -/
def documentoCautelareEfficace202 (titoloODocumento : Bool) : Bool := titoloODocumento

/-- @fonte tu_versamenti 202 3
The request «puo' essere corredata di altri documenti relativi al credito». -/
def allegatoAmmesso202 (relativoAlCredito emessoNelloStatoRichiedente : Bool) : Bool :=
  relativoAlCredito && emessoNelloStatoRichiedente

/-- @fonte tu_versamenti 202 4
The offices inform «l'autorita' adita» of the follow-up given to the request. -/
def obbligoSeguitoCautelare202 : Obbligo :=
  { obbligato := .ufficioCollegamento, destinatario := some .autoritaAdita }

/-- @fonte tu_versamenti 202 5
Outgoing requests attach the enforceable title or, if not issued, the
measure or judgment justifying the request. -/
def allegatoRichiestaUscita202 (titoloEsecutivo provvedimentoOSentenza : Bool) : Bool :=
  titoloEsecutivo || provvedimentoOSentenza

/-- @fonte tu_versamenti 202 6
The offices send the requested authority, as soon as known, any useful
information on the case. -/
def obbligoInformazioniUtili202 : Obbligo :=
  { obbligato := .ufficioCollegamento, destinatario := some .autoritaAdita }

/-- @fonte tu_versamenti 202 7
A claim under a precautionary request «e' trattato come un credito
nazionale», and artt. 199 c. 13, 200 and 201 apply as compatible. -/
def trattatoComeNazionale202 (domandaCautelare : Bool) : Bool := domandaCautelare

/-! ## Art. 203 — Esclusione dell'assistenza -/

/-- @fonte tu_versamenti 203 1
No assistance if more than five years passed between the claim becoming due
in the requesting State and the request; if contested, from when it can no
longer be contested. -/
def entroCinqueAnni203 (esigibilita : DataCivile) (incontestabileDal : Option DataCivile) (domanda : Giorno) : Bool :=
  domanda ≤ aggiungiAnni (incontestabileDal.getD esigibilita) 5

/-- @fonte tu_versamenti 203 2
With a deferral or instalment plan the five years run from the end of the
full-payment term, but assistance is excluded anyway beyond ten years from
when the claim became due. -/
def termineAssistenza203 (esigibilita : DataCivile) (incontestabileDal : Option DataCivile)
    (fineDilazione : Option DataCivile) (domanda : Giorno) : Bool :=
  match fineDilazione with
  | some f => domanda ≤ aggiungiAnni f 5 && domanda ≤ aggiungiAnni esigibilita 10
  | none => entroCinqueAnni203 esigibilita incontestabileDal domanda

/-- @fonte tu_versamenti 203 3
No assistance «quando l'importo totale del credito o dei crediti … e'
inferiore a 1.500 euro». -/
def sopraSoglia203 (totaleCrediti : Euro) : Bool := totaleCrediti ≥ euroInteri 1500

/-- @fonte tu_versamenti 203 4
The offices inform the requesting authority of the grounds for refusal. -/
def obbligoMotivazione203 : Obbligo := { obbligato := .ufficioCollegamento, destinatario := some .autoritaRichiedente }

/-! ## Art. 204 — Disposizioni varie -/

/-- @fonte tu_versamenti 204 1
Requests and all communications go electronically with the standard forms
«a meno che cio' risulti impossibile per motivi tecnici»; uniform instrument
and other documents also electronically. -/
def trasmissioneRichiesta204 (impossibilitaTecnica : Bool) (m : MezzoTrasmissione) : Bool :=
  impossibilitaTecnica || perViaElettronica193 m

/-- @fonte tu_versamenti 204 2
Comma 1 does not apply to information obtained through the presence of
foreign officials in national offices. -/
def obbligoElettronico204 (ottenutaTramitePresenzaFunzionari : Bool) : Bool := !ottenutaTramitePresenzaFunzionari

/-- @fonte tu_versamenti 204 3
If communications are not electronic or on standard forms, the information
obtained and measures taken «restano valide». -/
def validitaAtti204 (validoNelMerito _trasmessoElettronicamenteConModuli : Bool) : Bool := validoNelMerito

/-- @fonte tu_versamenti 204 4
Limitation is governed by the law of the State where the claim arose.
Recovery acts in the requested State that suspend or interrupt it there have
the same effect here if domestic law provides the same; if the requested
State has no such rule, acts that would have had that effect if done here are
deemed done here. -/
def effettoInternoAttoEstero204 (effettoNelloStatoAdito previstoInternamente
    statoAditoPrevedeSospInterr : Bool) : Bool :=
  if statoAditoPrevedeSospInterr then effettoNelloStatoAdito && previstoInternamente
  else previstoInternamente

/-- @fonte tu_versamenti 204 5
C. 4 does not prejudice national offices' own acts suspending or
interrupting limitation under domestic law. -/
def attoInternoSospensivo204 (effettoSecondoLeggeInterna : Bool) : Bool := effettoSecondoLeggeInterna

/-- @fonte tu_versamenti 204 6
Requesting and requested authority inform each other of any measure
interrupting or suspending limitation. -/
def obbligoReciprocoPrescrizione204 : Obbligo := { obbligato := .ufficioCollegamento, destinatario := some .autoritaAdita }

/-- @fonte tu_versamenti 204 7
Wider bilateral or multilateral assistance agreements are not prejudiced;
their application uses the procedures of this TU. -/
def accordoPiuAmpioPrevale204 (accordoPiuAmpio : Bool) : Bool := accordoPiuAmpio

/-- Yearly statistics sent to the Commission (art. 204 c. 8). -/
structure Statistiche204 where
  domandeInformazioni : Nat × Nat
  domandeNotifica : Nat × Nat
  domandeRecupero : Nat × Nat
  domandeCautelari : Nat × Nat
  importoCrediti : Euro
  importoRecuperato : Euro

/-- @fonte tu_versamenti 204 8
The Dipartimento delle finanze sends the Commission yearly the numbers of
requests for information, service, recovery and precautionary measures sent
and received, the amount of the claims and of those recovered. -/
def comunicazioneAnnuale204 (anno : Int) : Attore × Attore × Int := (.mef, .commissioneEuropea, anno)

/-! ## Art. 205 — Regime linguistico -/

/-- @fonte tu_versamenti 205 1
Requests, forms and uniform instruments are sent in, or with a translation
into, an official language of the requested State; parts in another language
do not affect validity if the States agreed on it. -/
def linguaValida205 (linguaUfficialeAdito linguaConcordata : Bool) : Bool := linguaUfficialeAdito || linguaConcordata

/-- @fonte tu_versamenti 205 2
Documents to be served under art. 198 «possono essere trasmessi all'autorita'
adita in lingua italiana». -/
def notificaInItaliano205 (documentoPerNotifica198 : Bool) : Bool := documentoPerNotifica198

/-- @fonte tu_versamenti 205 3
For other documents, the offices may if necessary ask for a translation into
Italian or another agreed language. -/
def traduzioneRichiedibile205 (altroDocumento necessaria : Bool) : Bool := altroDocumento && necessaria

/-! ## Art. 206 — Segreto e uso delle informazioni -/

inductive Uso206 | misureEsecutiveOCautelari | contributiPrevidenziali | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 206 1
Information received is covered by official secrecy and used for enforcement
or precautionary measures on 192 c. 1 claims and for assessment and recovery
of compulsory social contributions. -/
def usoConsentito206 (u : Uso206) : Bool := u != .altro

/-- @fonte tu_versamenti 206 2
Persons accredited by the Commission's security accreditation authority may
access it «solo nella misura in cui cio' sia necessario per l'assistenza, la
manutenzione e lo sviluppo della rete CCN». -/
def accessoCommissione206 (accreditato necessarioPerCcn : Bool) : Bool := accreditato && necessarioPerCcn

/-- @fonte tu_versamenti 206 3
The national authority authorizes another use of information sent to
another State when domestic law allows a similar use. -/
def autorizzazioneAltroUso206 (usoAnalogoInterno : Bool) : Bool := usoAnalogoInterno

/-- @fonte tu_versamenti 206 4
Information may be passed on to a third Member State in conformity with this
title, after informing the State of origin, which may object «entro dieci
giorni lavorativi» from receipt of the notice. -/
def trasmissioneTerzoStato206 (lavorativo : Giorno → Bool) (comunicazione oggi : Giorno)
    (opposizione : Option Giorno) (conforme : Bool) : Bool :=
  let termine := giornoLavorativoN lavorativo comunicazione 10
  conforme && oggi > termine &&
  match opposizione with
  | some o => o > termine
  | none => true

/-- @fonte tu_versamenti 206 5
In that case authorization for another use may be granted only by the State
of origin. -/
def autorizzaAltroUsoInTerzoStato206 (autorizzanteEStatoOrigine : Bool) : Bool := autorizzanteEStatoOrigine

/-- @fonte tu_versamenti 206 6
National administrative or judicial authorities may use the information as
they use similar domestic information. -/
def usoNazionale206 (usoAmmessoPerInfoInterne : Bool) : Bool := usoAmmessoPerInfoInterne

/-! ## Art. 207 — Spese -/

/-- @fonte tu_versamenti 207 1
The agent recovers the claims and «trattiene ogni spesa connessa con la
procedura di recupero» under domestic rules. Returns the amount remitted. -/
def importoRimesso207 (recuperato spese : Euro) : Euro := max 0 (recuperato - spese)

/-- @fonte tu_versamenti 207 2
Specific reimbursement arrangements may be agreed case by case when recovery
is particularly difficult, costs are very high, or it concerns the fight
against organized crime. -/
def rimborsoSpecifico207 (difficolta speseElevate criminalitaOrganizzata : Bool) : Bool :=
  difficolta || speseElevate || criminalitaOrganizzata

/-- @fonte tu_versamenti 207 3
The requesting State is liable for costs and losses of actions held
unfounded as to the existence of the claim or the validity of its title; the
DG finanze claims reimbursement. -/
def rimborsoDovutoDaRichiedente207 (azioneInfondata : Bool) (spesePerdite : Euro) : Euro :=
  if azioneInfondata then spesePerdite else 0

end LeanLeggi.Codice.Versamenti.ParteB
