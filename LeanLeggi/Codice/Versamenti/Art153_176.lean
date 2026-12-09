import LeanLeggi.Codice.Versamenti.Art136_152
/-!
# TU versamenti e riscossione: artt. 153–176
(deposito, opposizioni, beni pignorabili, vendita mobiliare, pignoramento
presso terzi)

@nonnormativo tu_versamenti 168 2 pure delegation to a MEF–Justice decree of the procedures and fees of the istituti vendite giudiziarie
@nonnormativo tu_versamenti 176 2 pure delegation to MEF decrees of the technical solutions of c. 1 (with data-protection safeguards)
-/
namespace LeanLeggi.Codice.Versamenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 153 — Deposito degli atti e del prezzo -/

/-- @fonte tu_versamenti 153 1
The acts of the procedure, including proof of art. 498 c.p.c. notices, are
filed by the agent with the court «nel termine di dieci giorni dalla
vendita». -/
def obbligoDepositoAtti153 : Obbligo :=
  { obbligato := .agenteRiscossione, destinatario := some .cancelliere, termineGiorni := some 10 }

/-- Distribution of the proceeds after the sale (art. 153 cc. 2–3):
amounts kept by the agent, deposited with the court, returned to the debtor. -/
structure EsitoRicavato153 where
  trattenutoAgente : Euro
  depositatoCancelleria : Euro
  restituitoDebitore : Euro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 153 2
In the same ten days «la somma ricavata dalla vendita e' consegnata al
cancelliere per essere depositata nella forma dei depositi giudiziari», save
c. 3. -/
def depositoIntegrale153 (ricavato : Euro) : EsitoRicavato153 := ⟨0, ricavato, 0⟩

/-- @fonte tu_versamenti 153 3
If no other creditor with priority or concurrent rank intervened, or the
proceeds satisfy them in full, the judge authorizes the agent to keep its
credit, «depositando in cancelleria l'eventuale eccedenza, ovvero, se non
sono intervenuti altri creditori, restituendola al debitore». Two distinct
facts: `altriConcorrenti` = some intervening creditor ranks before or
equally with the agent; `altriIntervenuti` = any other creditor intervened
at all (e.g. a late unsecured one, art. 151 c. 3). The excess goes back to
the debtor only if nobody else intervened; otherwise it is deposited. -/
def esitoRicavato153 (ricavato creditoAgente : Euro) (altriConcorrenti altriIntervenuti : Bool)
    (pretesaAltri : Euro) : EsitoRicavato153 :=
  let eccedenza := max 0 (ricavato - creditoAgente)
  if !altriConcorrenti || ricavato ≥ creditoAgente + pretesaAltri then
    if altriIntervenuti then ⟨min ricavato creditoAgente, eccedenza, 0⟩
    else ⟨min ricavato creditoAgente, 0, eccedenza⟩
  else depositoIntegrale153 ricavato

/-- A late unsecured creditor intervened (no priority, no concurrence): the
agent keeps its credit but the excess is deposited, not returned. -/
theorem esempio153 : esitoRicavato153 1000 600 false true 0 = ⟨600, 400, 0⟩ := by decide

/-! ## Art. 154 — Opposizione all'esecuzione o agli atti esecutivi -/

inductive OggettoOpposizione154
  /-- art. 615 c.p.c. on the seizability of goods -/
  | esecuzionePignorabilita
  /-- art. 615 c.p.c. on acts after the cartella or the art. 146 avviso -/
  | esecuzioneAttiSuccessiviCartella
  | esecuzioneAltro
  /-- art. 617 c.p.c. on the formal regularity or service of the title -/
  | attiRegolaritaONotificaTitolo
  | attiAltro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 154 1 a
Not admitted: «le opposizioni regolate dall'articolo 615 del codice di
procedura civile, fatta eccezione per quelle concernenti la pignorabilita'
dei beni e per quelle che riguardano gli atti dell'esecuzione forzata
tributaria successivi alla notifica della cartella di pagamento o all'avviso
di cui all'articolo 146». -/
def ammessa154a (o : OggettoOpposizione154) : Bool := o != .esecuzioneAltro

/-- @fonte tu_versamenti 154 1 b
Not admitted: «le opposizioni regolate dall'articolo 617 … relative alla
regolarita' formale e alla notificazione del titolo esecutivo». -/
def ammessa154b (o : OggettoOpposizione154) : Bool := o != .attiRegolaritaONotificaTitolo

/-- Art. 154 c. 1 together with art. 136 c. 2 (the limits only bind tax
revenue). -/
def opposizioneAmmessa (tributaria : Bool) (o : OggettoOpposizione154) : Bool :=
  !limiti154Applicabili tributaria || (ammessa154a o && ammessa154b o)

/-- @fonte tu_versamenti 154 2
The judge fixes the hearing and orders the agent «di depositare in
cancelleria, cinque giorni prima dell'udienza, l'estratto del ruolo e copia
di tutti gli atti di esecuzione». Returns the deposit deadline. -/
def termineDeposito154 (udienza : Giorno) : Giorno := udienza - 5

/-! ## Art. 155 — Opposizione di terzi -/

/-- @fonte tu_versamenti 155 1
«L'opposizione prevista dall'articolo 619 del codice di procedura civile deve
essere promossa prima della data fissata per il primo incanto.» -/
def opposizioneTerzoTempestiva (primoIncanto proposizione : Giorno) : Bool := proposizione < primoIncanto

/-- @fonte tu_versamenti 155 2
Not admissible when the movables seized in the debtor's or co-obliged's home,
business or other places of theirs «hanno formato oggetto di una precedente
vendita nell'ambito di una procedura di espropriazione forzata promossa
dall'agente della riscossione a carico del medesimo debitore». -/
def opposizioneTerzoAmmissibile (beniPressoDebitore giaVendutiInPrecedenteProceduraAgente : Bool) : Bool :=
  !(beniPressoDebitore && giaVendutiInPrecedenteProceduraAgente)

/-- @fonte tu_versamenti 155 3
Reference date for the family members' proof: a) filing of the declaration,
if required and filed; b) the violation, if no declaration is required or it
was not filed; c) otherwise the presupposto of the iscrizione. -/
def dataRiferimento155 (dichiarazionePrevista : Bool) (dichiarazione violazione : Option Giorno)
    (presupposto : Giorno) : Giorno :=
  match dichiarazionePrevista, dichiarazione, violazione with
  | true, some d, _ => d
  | _, _, some v => v
  | _, _, none => presupposto

/-- @fonte tu_versamenti 155 3
Spouse, relatives and in-laws up to the third degree of the debtor or of the
co-obliged, «per quanto riguarda i beni mobili pignorati nella casa di
abitazione o nell'azienda del debitore o del coobbligato, o in altri luoghi a
loro appartenenti» (`mobilePignoratoPressoDebitore`; elsewhere the ordinary
rules of proof apply), «possono dimostrare la proprieta' del bene
esclusivamente con atti pubblici o scritture private di data certa
anteriore» to the reference date. -/
def provaProprietaFamiliare155 (familiareEntroTerzoGrado : Bool)
    (attoPubblicoODataCerta : Option Giorno) (riferimento : Giorno)
    (mobilePignoratoPressoDebitore : Bool := true) : Bool :=
  if familiareEntroTerzoGrado && mobilePignoratoPressoDebitore then
    match attoPubblicoODataCerta with
    | some d => d < riferimento
    | none => false
  else true

/-! ## Art. 156 — Risarcimento -/

/-- @fonte tu_versamenti 156 1
Whoever feels harmed «puo' proporre azione contro l'agente della riscossione
dopo il compimento dell'esecuzione stessa ai fini del risarcimento». -/
def azioneRisarcimentoProponibile (esecuzioneCompiuta : Bool) : Bool := esecuzioneCompiuta

/-- @fonte tu_versamenti 156 2
«L'agente della riscossione risponde dei danni e delle spese del giudizio,
salvi i diritti degli enti creditori.» -/
def responsabileDanni156 : Attore := .agenteRiscossione

/-! ## Art. 157 — Sospensione dell'esecuzione -/

/-- @fonte tu_versamenti 157 1
The judge «non puo' sospendere il processo esecutivo, salvo che ricorrano
gravi motivi e vi sia fondato pericolo di grave e irreparabile danno». -/
def sospensioneEsecuzione157 (graviMotivi pericoloDannoGraveIrreparabile : Bool) : Bool :=
  graviMotivi && pericoloDannoGraveIrreparabile

/-! ## Art. 158 — Estinzione per pagamento -/

/-- @fonte tu_versamenti 158 1
The procedure ends if the debtor or a third party, before the sale, pays the
ufficiale «la somma portata dal ruolo, i relativi accessori e le spese» or
shows proof of payment; «Salvo quanto previsto dall'articolo 143, comma 1»:
court fees booked as debt keep it alive (art. 143 c. 2). -/
def estinto158 (pagamento : Option Giorno) (vendita : Option Giorno) (pagato ruolo accessori spese : Euro)
    (provaPagamento : Bool) (tassePrenotateResidue : Euro) : Bool :=
  let prima := match pagamento, vendita with
    | some p, some v => p < v
    | some _, none => true
    | none, _ => false
  ((prima && pagato ≥ ruolo + accessori + spese) || provaPagamento) && tassePrenotateResidue == 0

/-! ## Art. 159 — Beni pignorabili -/

/-- @fonte tu_versamenti 159 1
Goods of art. 515 c. 3 c.p.c. (also of a company, and in any case when
capital prevails over labour) «possono essere pignorati nei limiti di un
quinto, quando il presumibile valore di realizzo degli altri beni … non
appare sufficiente per la soddisfazione del credito.» Returns the seizable
value. -/
def pignorabile159 (valoreBeni515 valoreRealizzoAltri credito : Euro) : Euro :=
  if valoreRealizzoAltri < credito then valoreBeni515 / 5 else 0

/-- @fonte tu_versamenti 159 2
For those goods custody always goes to the debtor and the first auction
«non puo' aver luogo prima che siano decorsi trecento giorni»; the seizure
lapses after 360 days without a first auction. -/
def primoIncantoAmmesso159 (pignoramento incanto : Giorno) : Bool := decorso pignoramento 300 incanto

/-- @fonte tu_versamenti 159 2 -/
def pignoramentoEfficace159 (esecuzione : Giorno) (primoIncanto : Option Giorno) (oggi : Giorno) : Bool :=
  pignoramentoEfficace 360 esecuzione primoIncanto oggi

/-- @fonte tu_versamenti 159 2 -/
def custode159 : Attore := .debitore

/-- @fonte tu_versamenti 159 3
Fruits of land subject to the privilege of art. 2771 c.c. may be seized as
goods of the debtor «ancorche' i fondi stessi siano affittati». -/
def fruttiPignorabiliPressoDebitore159 (privilegio2771 _affittati : Bool) : Bool := privilegio2771

/-! ## Art. 160 — Astensione dal pignoramento -/

inductive Prova160
  | attoPubblico (data : DataCivile)
  | scritturaAutenticata (data : DataCivile)
  /-- final judgment on a claim filed on `domanda` -/
  | sentenzaGiudicato (domanda : DataCivile)
  | altra
  deriving Repr

/-- @fonte tu_versamenti 160 1
The ufficiale must abstain or desist when it is shown that the goods belong
to someone other than the debtor, the co-obliged or the art. 155 c. 3 family
members «in virtu' di titolo avente data anteriore all'anno cui si riferisce
l'entrata iscritta a ruolo»; the proof only by public deed, authenticated
private writing or final judgment on a claim filed before that year. -/
def astensione160 (proprietarioEstraneo : Bool) (prova : Prova160) (annoEntrata : Int) : Bool :=
  proprietarioEstraneo &&
  match prova with
  | .attoPubblico d | .scritturaAutenticata d | .sentenzaGiudicato d => d.anno < annoEntrata
  | .altra => false

/-! ## Art. 161 — Custodia -/

/-- @fonte tu_versamenti 161 1
Custody of seized movables goes to the debtor or a third party (save art.
520 c. 1 c.p.c. and art. 167); «L'agente della riscossione non puo' essere
nominato custode.» -/
def custodeAmmesso161 (c : Attore) : Bool := c != .agenteRiscossione

/-- @fonte tu_versamenti 161 2
«L'agente della riscossione puo' in ogni tempo disporre la sostituzione del
custode.» -/
def puoSostituireCustode161 (a : Attore) : Bool := a == .agenteRiscossione

/-- @fonte tu_versamenti 161 3
«In mancanza di persone idonee all'affidamento della custodia, i beni
pignorati sono presi in consegna dal comune.» -/
def custode161 (personaIdonea : Option Attore) : Attore :=
  match personaIdonea with
  | some c => if custodeAmmesso161 c then c else .comune
  | none => .comune

/-! ## Art. 162 — Notifica del verbale di pignoramento -/

inductive ModalitaNotifica162 | consegnaCopiaAlPresente | notificaOrdinaria
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 162 1
«Il verbale di pignoramento e' notificato al debitore.» -/
def destinatarioVerbale162 : Attore := .debitore

/-- @fonte tu_versamenti 162 2
If the debtor or a representative attends the seizure, service is «mediante
consegna allo stesso di una copia del verbale». -/
def modalitaNotifica162 (debitoreORappresentantePresente : Bool) : ModalitaNotifica162 :=
  if debitoreORappresentantePresente then .consegnaCopiaAlPresente else .notificaOrdinaria

/-! ## Art. 163 — Avviso di vendita mobiliare -/

/-- @fonte tu_versamenti 163 1
The notice (goods, day, time and place of first and second auction) is
posted at the town hall «per cinque giorni consecutivi anteriori alla data
fissata per il primo incanto». -/
def affissioneConforme163 (inizio : Giorno) (giorniConsecutivi : Nat) (primoIncanto : Giorno)
    (contenutoCompleto : Bool) : Bool :=
  contenutoCompleto && giorniConsecutivi ≥ 5 && inizio + 5 ≤ primoIncanto

/-- @fonte tu_versamenti 163 2
«Il primo incanto non puo' aver luogo prima che siano decorsi dieci giorni
dal pignoramento. Il secondo incanto non puo' aver luogo nello stesso giorno
stabilito per il primo e deve essere fissato non oltre il decimo giorno dalla
data del primo incanto.» -/
def dateIncantiConformi163 (pignoramento primo secondo : Giorno) : Bool :=
  decorso pignoramento 10 primo && secondo > primo && secondo ≤ primo + 10

/-- @fonte tu_versamenti 163 3
On request of the debtor or the agent the judge may order publicity in
newspapers or other forms, auction dates unchanged; «Le spese sono anticipate
dalla parte richiedente.» -/
def anticipaSpesePubblicita163 (richiedente : Attore) : Option Attore :=
  if richiedente == .debitore || richiedente == .agenteRiscossione then some richiedente else none

/-! ## Art. 164 — Incanto anticipato -/

/-- @fonte tu_versamenti 164 1
With risk of deterioration or excessive cost of keeping the goods, the judge
«puo' autorizzare … l'incanto in deroga ai termini previsti dall'articolo
163». -/
def dateIncantiAmmesse164 (pericoloDeterioramento conservazioneOnerosa autorizzazioneGiudice : Bool)
    (pignoramento primo secondo : Giorno) : Bool :=
  ((pericoloDeterioramento || conservazioneOnerosa) && autorizzazioneGiudice)
    || dateIncantiConformi163 pignoramento primo secondo

/-! ## Art. 165 — Prezzo base del primo incanto -/

/-- @fonte tu_versamenti 165 2
An estimator designated by the judge fixes the base price «quando l'agente
della riscossione lo richiede, e in ogni caso per gli oggetti preziosi», and
on the debtor's request if appropriate to the goods (agent heard). -/
def stimatoreNecessario165 (richiestaAgente preziosi richiestaDebitore nominaOpportuna : Bool) : Bool :=
  richiestaAgente || preziosi || (richiestaDebitore && nominaOpportuna)

/-- @fonte tu_versamenti 165 1
«Se il valore dei beni pignorati non risulta da listino di borsa o di
mercato, il prezzo base del primo incanto e' determinato dal valore a essi
attribuito nel verbale di pignoramento.» With an estimator (c. 2) the
estimate prevails; `none` if the estimate is needed but missing. -/
def prezzoBase165 (listino : Option Euro) (valoreVerbale : Euro) (stimatore : Bool)
    (stima : Option Euro) : Option Euro :=
  if stimatore then stima else some (listino.getD valoreVerbale)

/-! ## Art. 166 — Secondo incanto -/

/-- @fonte tu_versamenti 166 1
In the second auction (save art. 539 c.p.c.) the goods go to the best bidder
«a un prezzo non inferiore alla meta' del prezzo base del primo incanto». -/
def offertaValidaSecondo166 (prezzoBasePrimo offerta : Euro) : Bool := 2 * offerta ≥ prezzoBasePrimo

/-! ## Art. 167 — Beni invenduti -/

inductive Esito167 | trattativaPrivata (prezzo : Euro) | terzoIncantoOffertaLibera
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 167 1
If unsold at the second auction the agent «entro tre mesi procede alla
vendita a trattativa privata per un prezzo non inferiore alla meta' del prezzo
base del secondo incanto o a un terzo incanto a offerta libera». -/
def esitoConforme167 (secondoIncanto atto : DataCivile) (prezzoBaseSecondo : Euro) (e : Esito167) : Bool :=
  atto.num ≤ aggiungiMesi secondoIncanto 3 &&
  match e with
  | .trattativaPrivata p => 2 * p ≥ prezzoBaseSecondo
  | .terzoIncantoOffertaLibera => true

/-- @fonte tu_versamenti 167 2
Goods still unsold are put at the debtor's disposal; if removed, he «e'
invitato a ritirarli entro il termine di quindici giorni dalla notificazione
dell'invito». -/
def termineRitiro167 (notificaInvito : Giorno) : Giorno := notificaInvito + 15

/-- @fonte tu_versamenti 167 3
After that term uncollected goods «sono distrutti o donati, senza liberazione
del debitore, a enti di beneficenza e assistenza», with a record by the
agent. Returns whether disposal is allowed; the debt is unaffected. -/
def destinazioneAmmessa167 (notificaInvito oggi : Giorno) (ritirati : Bool) : Bool :=
  !ritirati && oggi > termineRitiro167 notificaInvito

/-- @fonte tu_versamenti 167 3 -/
def debitoDopoDistruzione167 (debito : Euro) : Euro := debito

/-! ## Art. 168 — Istituti vendite giudiziarie -/

/-- @fonte tu_versamenti 168 1
For removal, custody and sale of seized movables, «anche registrati», the
agent «puo' avvalersi degli istituti previsti dall'articolo 159 delle
disposizioni di attuazione del codice di procedura civile». -/
def ivgUtilizzabile168 (beneMobile : Bool) : Bool := beneMobile

/-! ## Art. 169 — Fitti e pigioni -/

/-- @fonte tu_versamenti 169 1
The seizure of rents orders the tenant to pay the agent directly the overdue
rents «nel termine di quindici giorni dalla notifica» and future rents at
their due dates, up to the credit. Returns the payment deadline of a rent
due on `scadenza`. -/
def terminePagamentoFitto169 (notifica scadenza : Giorno) : Giorno :=
  if scadenza ≤ notifica then notifica + 15 else scadenza

/-- @fonte tu_versamenti 169 1 -/
def importoDovutoTerzo169 (canoni credito : Euro) : Euro := min canoni credito

/-- @fonte tu_versamenti 169 2
«Nel caso di inottemperanza all'ordine di pagamento si procede, previa
citazione del terzo intimato e del debitore, secondo le norme del codice di
procedura civile.» -/
def citazioneNecessaria169 (inottemperanza : Bool) : Bool := inottemperanza

/-! ## Art. 170 — Crediti verso terzi -/

/-- @fonte tu_versamenti 170 1
Except pension credits, the garnishment order may require the third party to
pay the agent directly, up to the credit: «a) nel termine di sessanta giorni
dalla notifica …, per le somme per le quali il diritto alla percezione sia
maturato anteriormente alla data di tale notifica; b) alle rispettive
scadenze, per le restanti somme.» `none` = no direct order (pensions). -/
def terminePagamentoTerzo170 (creditoPensionistico : Bool) (notifica maturazione : Giorno) : Option Giorno :=
  if creditoPensionistico then none
  else if maturazione < notifica then some (notifica + 60) else some maturazione

/-- @fonte tu_versamenti 170 2
The act may be drafted by the agent's employees not qualified as ufficiali;
then it bears the agent's printed name and «non e' soggetto all'annotazione
di cui all'articolo 234, comma 1». -/
def annotazioneRegistro170 (redattoDaUfficiale : Bool) : Bool := redattoDaUfficiale

/-- @fonte tu_versamenti 170 3
On non-compliance art. 169 c. 2 applies (summons of third party and debtor). -/
def citazioneNecessaria170 (inottemperanza : Bool) : Bool := citazioneNecessaria169 inottemperanza

/-! ## Art. 171 — Limiti di pignorabilità -/

/-- @fonte tu_versamenti 171 1
Wages may be seized «in misura pari a un decimo per importi fino a 2.500
euro e in misura pari a un settimo per importi superiori a 2.500 euro e non
superiori a 5.000 euro». -/
def quotaPignorabile171_1 (somma : Euro) : Option Euro :=
  if somma ≤ euroInteri 2500 then some (somma / 10)
  else if somma ≤ euroInteri 5000 then some (somma / 7)
  else none

/-- @fonte tu_versamenti 171 2
Above 5,000 euro «Resta ferma la misura di cui all'articolo 545, quarto
comma» c.p.c., given as a fraction (one fifth under that article). -/
def quotaPignorabile171 (misura545 : Int × Int := (1, 5)) (somma : Euro) : Euro :=
  (quotaPignorabile171_1 somma).getD (somma * misura545.1 / misura545.2)

theorem esempio171 : quotaPignorabile171 (1, 5) (euroInteri 3500) = euroInteri 500 := by decide

/-- @fonte tu_versamenti 171 3
When wages are credited to the debtor's account «gli obblighi del terzo
pignorato non si estendono all'ultimo emolumento accreditato allo stesso
titolo.» Returns the balance the bank must hold. -/
def saldoVincolato171 (saldo ultimoEmolumento : Euro) : Euro := max 0 (saldo - ultimoEmolumento)

/-- @fonte tu_versamenti 171 4
For these purposes «l'Agenzia delle entrate acquisisce le informazioni
relative ai rapporti di lavoro o di impiego, accedendo direttamente, in via
telematica, alle specifiche banche dati» of INPS. -/
def accessoBancheDatiInps171 (a : Attore) : Bool := a == .agenziaEntrate

/-! ## Art. 172 — Cose del debitore presso terzi -/

/-- @fonte tu_versamenti 172 1
If the third party is or is declared holder of the debtor's goods, «il
giudice dell'esecuzione ordina la consegna dei beni stessi all'agente della
riscossione, che procede alla vendita». -/
def ordinaConsegna172 (terzoPossessore : Bool) (modalita170 : Bool) : Option Attore :=
  if terzoPossessore && !modalita170 then some .giudiceEsecuzione else none

/-- @fonte tu_versamenti 172 2
With the art. 170 method the agent itself orders delivery to the third
party, «che adempie entro il termine di trenta giorni», then sells. -/
def termineConsegnaTerzo172 (ordine : Giorno) : Giorno := ordine + 30

/-! ## Art. 173 — Crediti assegnati -/

/-- @fonte tu_versamenti 173 1
«L'agente della riscossione, per riscuotere i crediti a lui assegnati, si
avvale della procedura prevista nel presente titolo.» -/
def proceduraTitoloApplicabile173 (creditoAssegnatoAgente : Bool) : Bool := creditoAssegnatoAgente

/-! ## Art. 174 — Pignoramenti presso PA -/

/-- @fonte tu_versamenti 174 1
If garnishment of credits against the State, regions, provinces, comuni or
other bodies under Corte dei conti control failed in whole or part, they
«non possono effettuare pagamenti in favore dell'esecutato per un periodo di
cinque anni dalla data della dichiarazione prevista dall'articolo 547»
c.p.c., unless he proves payment with the agent's attestation. -/
def pagamentoPaBloccato174 (esitoNegativo : Bool) (dichiarazione547 : DataCivile) (oggi : Giorno)
    (attestazionePagamento creditoImpignorabile : Bool) : Bool :=
  esitoNegativo && oggi ≤ aggiungiAnni dichiarazione547 5 && !attestazionePagamento
    && !creditoImpignorabile

/-- @fonte tu_versamenti 174 2
«La disposizione del comma 1 non si applica ai pagamenti corrispondenti a
crediti dichiarati impignorabili per legge.» (the `creditoImpignorabile`
flag of `pagamentoPaBloccato174`) -/
def esclusione174 (creditoImpignorabile : Bool) : Bool := creditoImpignorabile

/-! ## Art. 175 — Dichiarazione stragiudiziale del terzo -/

/-- @fonte tu_versamenti 175 1
After the art. 146 c. 1 term, the agent may ask third-party debtors of the
debtor or co-obliged to state in writing the things and sums owed. -/
def richiestaTerzoAmmessa175 (notificaCartella oggi : Giorno) (dilazioneOSospensione : Bool) : Bool :=
  termineCartellaDecorso notificaCartella oggi dilazioneOSospensione

/-- @fonte tu_versamenti 175 2
The request fixes «un termine per l'adempimento non inferiore a trenta giorni
dalla ricezione»; on default the sanction of art. 69-undecies TU sanzioni is
imposed, on the agent's documented report, by the office of the addressee's
tax domicile. -/
def termineRichiestaValido175 (ricezione termine : Giorno) : Bool := termine ≥ ricezione + 30

/-- @fonte tu_versamenti 175 2 -/
def sanzionabile175 (termine oggi : Giorno) (risposto segnalazioneDocumentata : Bool) : Bool :=
  oggi > termine && !risposto && segnalazioneDocumentata

/-- @fonte tu_versamenti 175 3
The agent may process the data so acquired «senza rendere l'informativa
prevista dall'articolo 13 del regolamento (UE) 2016/679». -/
def informativaGdprDovuta175 (datiAcquisitiAiSensiArt175 : Bool) : Bool := !datiAcquisitiAiSensiArt175

/-! ## Art. 176 — Cooperazione applicativa -/

/-- @fonte tu_versamenti 176 1
Before starting coercive recovery the agent «puo' avvalersi … di modalita'
telematiche di cooperazione applicativa e degli strumenti informatici, per
l'acquisizione di tutte le informazioni necessarie al predetto fine, da
chiunque detenute». -/
def cooperazioneApplicativaAmmessa176 (primaDelRecuperoCoattivo informazioneNecessaria : Bool) : Bool :=
  primaDelRecuperoCoattivo && informazioneNecessaria

end LeanLeggi.Codice.Versamenti.ParteB
