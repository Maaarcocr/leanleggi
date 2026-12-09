import LeanLeggi.Codice.Versamenti.Art153_176
/-!
# TU versamenti e riscossione: artt. 177–191
(espropriazione immobiliare, ipoteca, fermo, procedure concorsuali)

@nonnormativo tu_versamenti 187 6 pure delegation to a MEF decree (with Interior and Transport) of the procedures of art. 187; see art. 238 c. 1 g) for the interim regime
@nonnormativo tu_versamenti 188 2 pure delegation to a MEF–Labour decree of the cases in which the claim in the insolvency may be waived
-/
namespace LeanLeggi.Codice.Versamenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 177 — Espropriazione immobiliare -/

structure Immobile177 where
  /-- the only property owned by the debtor -/
  unicoImmobile : Bool
  /-- luxury dwelling under d.m. 2 August 1969 -/
  lusso : Bool
  /-- cadastral category A/8 or A/9 -/
  categoriaA8oA9 : Bool
  usoAbitativo : Bool
  /-- the debtor has registered residence there -/
  residenzaAnagraficaDebitore : Bool
  /-- part of the «beni essenziali» basket under art. 514 c.p.c. -/
  beneEssenziale : Bool
  /-- value under art. 180 -/
  valore180 : Euro
  /-- mortgages ranking before the agent's credit -/
  passivitaIpotecariePrioritarie : Euro

/-- @fonte tu_versamenti 177 1 a
The agent «non da' corso all'espropriazione se l'unico immobile di proprieta'
del debitore», not a luxury dwelling nor A/8 or A/9, «e' adibito a uso
abitativo e lo stesso vi risiede anagraficamente». -/
def primaCasaImpignorabile177 (i : Immobile177) : Bool :=
  i.unicoImmobile && !i.lusso && !i.categoriaA8oA9 && i.usoAbitativo && i.residenzaAnagraficaDebitore

/-- @fonte tu_versamenti 177 1 b
No expropriation «per uno specifico paniere di beni definiti «beni
essenziali» individuato ai sensi dell'articolo 514» c.p.c. -/
def beneEssenzialeEscluso177 (i : Immobile177) : Bool := i.beneEssenziale

/-- @fonte tu_versamenti 177 1 c
In other cases the agent may expropriate «se l'importo complessivo del
credito per cui procede supera 120.000 euro», and only after registering the
art. 178 mortgage and «sono decorsi almeno sei mesi dall'iscrizione senza che
il debito sia stato estinto». -/
def sogliaECarenza177c (credito : Euro) (iscrizioneIpoteca : Option DataCivile) (debitoEstinto : Bool)
    (oggi : Giorno) : Bool :=
  credito > euroInteri 120000 && !debitoEstinto &&
  match iscrizioneIpoteca with
  | some d => oggi ≥ aggiungiMesi d 6
  | none => false

/-- @fonte tu_versamenti 177 2
No expropriation if the value of the property (art. 180) «diminuito delle
passivita' ipotecarie aventi priorita' sul credito per il quale si procede, e'
inferiore all'importo indicato nel comma 1» (120,000 euro). -/
def valoreSufficiente177 (i : Immobile177) : Bool :=
  i.valore180 - i.passivitaIpotecariePrioritarie ≥ euroInteri 120000

/-- Art. 177 together: real-estate expropriation may proceed. -/
def espropriazioneImmobiliareAmmessa (i : Immobile177) (credito : Euro)
    (iscrizioneIpoteca : Option DataCivile) (debitoEstinto : Bool) (oggi : Giorno) : Bool :=
  !primaCasaImpignorabile177 i && !beneEssenzialeEscluso177 i
    && sogliaECarenza177c credito iscrizioneIpoteca debitoEstinto oggi && valoreSufficiente177 i

/-! ## Art. 178 — Iscrizione di ipoteca -/

/-- @fonte tu_versamenti 178 1
After the art. 146 c. 1 term the roll is title to register a mortgage on the
property of the debtor and co-obliged «per un importo pari al doppio
dell'importo complessivo del credito per cui si procede». -/
def importoIpoteca178 (credito : Euro) : Euro := 2 * credito

/-- @fonte tu_versamenti 178 2
The mortgage may be registered «anche quando non si siano ancora verificate
le condizioni per procedere all'espropriazione di cui all'articolo 177,
commi 1 e 2, purche' l'importo complessivo del credito … non sia inferiore
complessivamente a 20.000 euro». -/
def presuppostoIpoteca178 (credito : Euro) (condizioni177 : Bool) : Bool :=
  condizioni177 || credito ≥ euroInteri 20000

/-- @fonte tu_versamenti 178 3
If the credit «non supera il 5 per cento del valore dell'immobile», the agent
must register a mortgage before executing, and expropriates after six months
without extinction of the debt. -/
def ipotecaPreventivaObbligatoria178 (credito valore180 : Euro) : Bool := 100 * credito ≤ 5 * valore180

/-- @fonte tu_versamenti 178 3 -/
def espropriazioneDopoIpoteca178 (iscrizione : DataCivile) (debitoEstinto : Bool) (oggi : Giorno) : Bool :=
  !debitoEstinto && oggi ≥ aggiungiMesi iscrizione 6

/-- @fonte tu_versamenti 178 4
The agent must notify the owner a prior communication warning that «in
mancanza del pagamento delle somme dovute entro il termine di trenta giorni,
sara' iscritta l'ipoteca». -/
def ipotecaIscrivibile178 (termine146Decorso : Bool) (credito : Euro) (condizioni177 : Bool)
    (comunicazionePreventiva : Option Giorno) (pagato : Bool) (oggi : Giorno) : Bool :=
  termine146Decorso && presuppostoIpoteca178 credito condizioni177 && !pagato &&
  match comunicazionePreventiva with
  | some c => decorso c 30 oggi
  | none => false

/-! ## Art. 179 — Avviso di vendita immobiliare -/

/-- Content of the avviso that, once registered, is the real-estate seizure
(art. 179 c. 1). -/
structure AvvisoVendita179 where
  /-- @fonte tu_versamenti 179 1 a — «le generalita' del soggetto nei confronti del quale si procede» -/
  generalita : Bool
  /-- @fonte tu_versamenti 179 1 b — description with cadastral data and boundaries -/
  descrizioneCatastaleConfini : Bool
  /-- @fonte tu_versamenti 179 1 c — town-planning use from the certificate of art. 30 d.P.R. 380/2001 -/
  destinazioneUrbanistica : Bool
  /-- @fonte tu_versamenti 179 1 d — day, hour and place of the three auctions -/
  incanti : Giorno × Giorno × Giorno
  /-- @fonte tu_versamenti 179 1 e — total credit split by tax, period, interest and expenses -/
  creditoDistinto : Bool
  /-- @fonte tu_versamenti 179 1 f — base price -/
  prezzoBase : Euro
  /-- @fonte tu_versamenti 179 1 g — minimum raise on offers -/
  aumentoMinimo : Euro
  /-- @fonte tu_versamenti 179 1 h — warning that sale costs and transfer taxes are borne by the buyer -/
  avvertenzaSpese : Bool
  /-- @fonte tu_versamenti 179 1 i — amount of the deposit and its deadline -/
  cauzioneETermine : Bool
  /-- @fonte tu_versamenti 179 1 l — deadline for paying the price (art. 183 c. 1) -/
  terminePrezzo : Bool
  /-- @fonte tu_versamenti 179 1 m — injunction not to remove the goods and their fruits from the guarantee -/
  ingiunzioneAstensione : Bool

/-- @fonte tu_versamenti 179 1 d
«il giorno, l'ora e il luogo del primo, del secondo e del terzo incanto, con
intervallo minimo di venti giorni». -/
def intervalliIncanti179 (i : Giorno × Giorno × Giorno) : Bool :=
  let (a, b, c) := i
  b ≥ a + 20 && c ≥ b + 20

/-- @fonte tu_versamenti 179 1
Seizure is made by registering (art. 555 c. 2 c.p.c.) an avviso with all of
a)–m). -/
def avvisoCompleto179 (a : AvvisoVendita179) : Bool :=
  a.generalita && a.descrizioneCatastaleConfini && a.destinazioneUrbanistica
    && intervalliIncanti179 a.incanti && a.creditoDistinto && a.prezzoBase > 0
    && a.aumentoMinimo > 0 && a.avvertenzaSpese && a.cauzioneETermine && a.terminePrezzo && a.ingiunzioneAstensione

/-- @fonte tu_versamenti 179 2
«Entro cinque giorni dalla trascrizione l'avviso di vendita e' notificato
… In mancanza della notificazione non puo' procedersi alla vendita.» -/
def venditaImmobiliarePossibile179 (notifica : Option Giorno) : Bool := notifica.isSome

/-- @fonte tu_versamenti 179 2 -/
def notificaAvvisoTempestiva179 (trascrizione notifica : Giorno) : Bool := entro trascrizione 5 notifica

/-- @fonte tu_versamenti 179 3
If, because of the art. 181 c. 3 appointments, the first auction cannot take
place on the date set, the agent fixes new auctions and notifies an avviso
with the information of c. 1 d). -/
def nuovoAvvisoNecessario179 (nomina181 primoIncantoImpossibile : Bool) : Bool :=
  nomina181 && primoIncantoImpossibile

/-! ## Art. 180 — Prezzo base e cauzione -/

/-- @fonte tu_versamenti 180 1
«Il prezzo base dell'incanto e' pari all'importo stabilito a norma
dell'articolo 299, comma 5, del testo unico … adempimenti e accertamento,
moltiplicato per tre.» -/
def prezzoBase180 (importoArt299c5 : Euro) : Euro := 3 * importoArt299c5

/-- @fonte tu_versamenti 180 2
If c. 1 cannot be applied, the agent asks the office to attribute a
cadastral rent, «che provvede entro centoventi giorni»; for building land the
price is fixed by the office's appraisal. Returns the base price, or `none`
while waiting. -/
def prezzoBaseResiduale180 (importoArt299c5 : Option Euro) (terrenoEdificabile : Bool)
    (periziaUfficio importoDaRenditaAttribuita : Option Euro) : Option Euro :=
  match importoArt299c5 with
  | some v => some (prezzoBase180 v)
  | none => if terrenoEdificabile then periziaUfficio else importoDaRenditaAttribuita.map prezzoBase180

/-- @fonte tu_versamenti 180 2 -/
def termineAttribuzioneRendita180 (richiesta : Giorno) : Giorno := richiesta + 120

/-- @fonte tu_versamenti 180 3
The art. 580 c.p.c. deposit is paid to the agent and fixed, for each
auction, «nella misura del 10 per cento del prezzo base». -/
def cauzione180 (prezzoBase : Euro) : Euro := pct prezzoBase 10 100

/-! ## Art. 181 — Pubblicità dell'avviso -/

/-- @fonte tu_versamenti 181 1
«Almeno venti giorni prima di quello fissato per il primo incanto» the avviso
is published in the provincial legal-notices sheet and posted at the court
registry door and at the comuni's notice board. -/
def pubblicitaTempestiva181 (primoIncanto pubblicazione : Giorno) (fogliAnnunci affissioni : Bool) : Bool :=
  fogliAnnunci && affissioni && pubblicazione + 20 ≤ primoIncanto

/-- @fonte tu_versamenti 181 2
«Entro il termine di cui al comma 1, l'avviso di vendita e' pubblicato sul
sito internet dell'agente della riscossione.» -/
def pubblicazioneSito181 (primoIncanto pubblicazione : Giorno) : Bool := pubblicazione + 20 ≤ primoIncanto

/-- What the judge may order under art. 181 c. 3. -/
inductive Disposizione181
  /-- a) newspaper or commercial publicity, auction dates unchanged -/
  | pubblicitaCommerciale
  /-- b) sale at the value estimated by an expert -/
  | venditaValoreStimato
  /-- b) second period: an auxiliary reporting on the asset (possibly custodian) -/
  | ausiliario
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 181 3 a
On request of the debtor or the agent, publicity «a mezzo di giornali o con
altre idonee forme di pubblicita' commerciale». -/
def pubblicitaDisponibile181 (richiedente : Attore) : Bool :=
  richiedente == .debitore || richiedente == .agenteRiscossione

/-- @fonte tu_versamenti 181 3 b
Sale at the expert-estimated value when the judge holds the art. 180 value
«manifestamente inadeguato»; on the agent's request the judge may appoint an
auxiliary, possibly as custodian. -/
def disposizioneAmmessa181b (d : Disposizione181) (richiedente : Attore) (valoreManifestamenteInadeguato : Bool) : Bool :=
  match d with
  | .pubblicitaCommerciale => pubblicitaDisponibile181 richiedente
  | .venditaValoreStimato => pubblicitaDisponibile181 richiedente && valoreManifestamenteInadeguato
  | .ausiliario => richiedente == .agenteRiscossione

/-- @fonte tu_versamenti 181 4
Costs «sono anticipate dalla parte richiedente e liquidate dal giudice in
prededuzione»; by derogation to art. 150 c. 1 the seizure does not lapse if,
because of the c. 3 appointments, the first auction cannot be held within
200 days. -/
def pignoramentoImmobiliareEfficace181 (nomineComma3 : Bool) (esecuzione : Giorno)
    (primoIncanto : Option Giorno) (oggi : Giorno) : Bool :=
  nomineComma3 || pignoramentoEfficace 200 esecuzione primoIncanto oggi

/-! ## Art. 182 — Secondo e terzo incanto -/

/-- @fonte tu_versamenti 182 1
No valid offers at the first auction: second auction on the day set, «con un
prezzo base inferiore di un terzo a quello precedente». -/
def prezzoSecondoIncanto182 (prezzoPrimo : Euro) : Euro := ridottoDiUnTerzo prezzoPrimo

/-- @fonte tu_versamenti 182 2
No sale at the second either: third auction «con un prezzo base inferiore di
un terzo a quello del precedente incanto». -/
def prezzoTerzoIncanto182 (prezzoPrimo : Euro) : Euro := ridottoDiUnTerzo (prezzoSecondoIncanto182 prezzoPrimo)

theorem esempio182 : prezzoTerzoIncanto182 (euroInteri 90000) = euroInteri 40000 := by decide

/-! ## Art. 183 — Versamento del prezzo -/

/-- @fonte tu_versamenti 183 1
«L'aggiudicatario deve versare il prezzo nel termine di trenta giorni
dall'aggiudicazione.» -/
def obbligoPrezzo183 : Obbligo := { obbligato := .aggiudicatario, destinatario := some .agenteRiscossione, termineGiorni := some 30 }

/-- @fonte tu_versamenti 183 2
On default the judge declares the buyer's decadence and «la perdita della
cauzione a titolo di multa»; a new auction at the last base price follows;
if its price plus the forfeited deposit is lower than the previous award, the
defaulting buyer owes the difference. -/
def differenzaDovuta183 (prezzoAggiudicazionePrecedente nuovoPrezzo cauzioneConfiscata : Euro) : Euro :=
  max 0 (prezzoAggiudicazionePrecedente - (nuovoPrezzo + cauzioneConfiscata))

/-- @fonte tu_versamenti 183 2 -/
def prezzoBaseNuovoIncanto183 (prezzoBaseUltimo : Euro) : Euro := prezzoBaseUltimo

/-! ## Artt. 184–185 — Distribuzione -/

/-- @fonte tu_versamenti 184 1
With other creditors intervening, the agent files with the court, «nel
termine di dieci giorni dal versamento del prezzo», the acts and a
distribution plan. -/
def obbligoProgetto184 (altriCreditori : Bool) : Option Obbligo :=
  if altriCreditori then some { obbligato := .agenteRiscossione, destinatario := some .cancelliere, termineGiorni := some 10 }
  else none

inductive RegolaDistribuzione185 | art510c1cpc | art596cpc
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 185 1
Without intervening creditors the judge provides under art. 510 c. 1 c.p.c. -/
def regolaDistribuzione185 (creditoriIntervenuti : Bool) : RegolaDistribuzione185 :=
  if creditoriIntervenuti then .art596cpc else .art510c1cpc

/-- @fonte tu_versamenti 185 2
With intervening creditors the judge, after amending the agent's plan,
provides under art. 596 c.p.c. -/
def progettoModificabileDalGiudice185 (creditoriIntervenuti : Bool) : Bool := creditoriIntervenuti

/-! ## Art. 186 — Assegnazione allo Stato -/

/-- @fonte tu_versamenti 186 1
After a failed third auction the agent, «nei dieci giorni successivi, chiede
al giudice dell'esecuzione l'assegnazione dell'immobile allo Stato per il
prezzo base del terzo incanto». Returns (deadline, price). -/
def richiestaAssegnazione186 (terzoIncanto : Giorno) (prezzoBaseTerzo : Euro) : Giorno × Euro :=
  (terzoIncanto + 10, prezzoBaseTerzo)

/-- @fonte tu_versamenti 186 2
Assignment under art. 590 c.p.c.; «Il termine per il versamento del prezzo …
non puo' essere inferiore a sei mesi.» -/
def termineVersamentoValido186 (assegnazione : DataCivile) (termine : Giorno) : Bool :=
  termine ≥ aggiungiMesi assegnazione 6

/-- @fonte tu_versamenti 186 3
If the assignment price is not paid, the procedure ends unless within thirty
days the agent declares, on the office's indication, a further auction at a
base price lower by one third; it ends anyway if that fails. -/
def estinto186 (f : DopoIncantoNegativo) : Bool := estintoSenzaUlterioreIncanto 30 f

/-! ## Art. 187 — Fermo di beni mobili registrati -/

/-- @fonte tu_versamenti 187 1
After the art. 146 c. 1 term the agent «puo' disporre il fermo dei beni
mobili del debitore o dei coobbligati iscritti in pubblici registri». -/
def fermoDisponibile187 (termine146Decorso beneIscrittoPubbliciRegistri : Bool) : Bool :=
  termine146Decorso && beneIscrittoPubbliciRegistri

/-- @fonte tu_versamenti 187 2
The procedure starts with a prior communication: unless paid within thirty
days the fermo is registered without further notice, «salvo che il debitore
o i coobbligati, nel predetto termine, dimostrino … che il bene mobile e'
strumentale all'attivita' di impresa o della professione». -/
def fermoIscrivibile187 (comunicazione oggi : Giorno) (pagato : Bool)
    (provaStrumentalitaNelTermine : Bool) : Bool :=
  decorso comunicazione 30 oggi && !pagato && !provaStrumentalitaNelTermine

/-- @fonte tu_versamenti 187 3
The agent earns the reimbursement of the expense of item 16 of table A to
d.m. 21 November 2000 on starting the procedure by sending the c. 2
communication or, if before 20 August 2013, a preavviso di fermo. -/
def rimborsoSpesaMaturato187 (invioComunicazione2 : Bool) (preavviso : Option DataCivile) : Bool :=
  invioComunicazione2 ||
  match preavviso with
  | some d => d.num < (DataCivile.mk 2013 8 20).num
  | none => false

/-- @fonte tu_versamenti 187 4
Whoever drives vehicles, motorboats or aircraft under fermo is liable to the
sanction of art. 214 c. 8 d.lgs. 285/1992 (given as a parameter). -/
def sanzioneCircolazione187 (circolaConBeneSottopostoAFermo : Bool) (sanzioneArt214c8 : Euro) : Euro :=
  if circolaConBeneSottopostoAFermo then sanzioneArt214c8 else 0

/-- @fonte tu_versamenti 187 5
On cancellation of the fermo «il debitore non e' tenuto al pagamento di spese
ne' all'agente della riscossione ne' al pubblico registro automobilistico …
o ai gestori degli altri pubblici registri». -/
def speseCancellazioneFermo187 (cancellazioneFermo : Bool) (speseOrdinarie : Euro) : Euro :=
  if cancellazioneFermo then 0 else speseOrdinarie

/-! ## Art. 188 — Liquidazione giudiziale -/

/-- @fonte tu_versamenti 188 1
For debtors in the procedures of d.lgs. 14/2019 or d.lgs. 270/1999, «l'ufficio
iscrive a ruolo il credito e l'agente della riscossione provvede
all'insinuazione del credito in tali procedure». -/
def insinuazioneDovuta188 (proceduraCciiO270 : Bool) : Option (Attore × Attore) :=
  if proceduraCciiO270 then some (.ufficioRuolo, .agenteRiscossione) else none

/-- @fonte tu_versamenti 188 3
«L'agente della riscossione puo' per conto dell'ufficio, presentare il ricorso
di cui all'articolo 37, comma 2» d.lgs. 14/2019. -/
def legittimatoRicorso37 (a : Attore) : Bool := a == .agenteRiscossione || a == .ufficioRuolo

/-- @fonte tu_versamenti 188 4
If the debtor is put in liquidazione giudiziale or coatta amministrativa, the
agent asks admission to the liabilities «sulla base del ruolo, per conto
dell'Agenzia delle entrate». -/
def domandaAmmissione188 (liquidazioneGiudizialeOLca : Bool) : Bool := liquidazioneGiudizialeOLca

/-- @fonte tu_versamenti 188 5
The agent forwards the concordato proposal to the Agenzia without delay and
approves it, «espressamente od omettendo di esprimere dissenso, solamente in
base a formale autorizzazione»: without authorization it must dissent. -/
def approvazioneLecita188 (approva autorizzazioneAgenzia : Bool) : Bool := !approva || autorizzazioneAgenzia

/-- @fonte tu_versamenti 188 5 -/
def deveEsprimereDissenso188 (autorizzazioneAgenzia : Bool) : Bool := !autorizzazioneAgenzia

/-! ## Art. 189 — Ammissione con riserva -/

/-- @fonte tu_versamenti 189 1
Contested roll sums are admitted «con riserva, anche nel caso in cui la
domanda di ammissione sia presentata in via tardiva» (art. 208 CCII); not when
disputes go to the ordinary judge (art. 138). -/
def ammessoConRiserva189 (contestazioni giurisdizioneGiudiceOrdinario : Bool) : Bool :=
  contestazioni && riservaConcorsualeApplicabile giurisdizioneGiudiceOrdinario

inductive Procedura189 | liquidazioneGiudiziale | liquidazioneCoattaAmministrativa
  deriving DecidableEq, Repr

/-- Grounds for lifting the reserve (art. 189 c. 2). -/
def motivoScioglimento189 (termineControversiaDecorso decisioneIrrevocabile giudizioEstinto : Bool) : Bool :=
  termineControversiaDecorso || decisioneIrrevocabile || giudizioEstinto

/-- @fonte tu_versamenti 189 2
In liquidazione giudiziale the reserve is lifted by the giudice delegato, on
request of the curatore or the agent, when the term to bring the dispute
lapsed or the case was finally decided or otherwise extinguished. -/
def scioglimentoLg189 (istanza : Attore) (termineDecorso irrevocabile estinto : Bool) : Bool :=
  (istanza == .curatore || istanza == .agenteRiscossione) && motivoScioglimento189 termineDecorso irrevocabile estinto

/-- @fonte tu_versamenti 189 3
In LCA the commissario liquidatore lifts it directly or on the agent's
request in the same cases, amending the list of admitted claims. -/
def scioglimentoLca189 (termineDecorso irrevocabile estinto : Bool) : Bool :=
  motivoScioglimento189 termineDecorso irrevocabile estinto

/-- @fonte tu_versamenti 189 2 -/
def organoScioglimento189 : Procedura189 → Attore
  | .liquidazioneGiudiziale => .giudiceDelegato
  | .liquidazioneCoattaAmministrativa => .commissarioLiquidatore

/-- @fonte tu_versamenti 189 4
The measure is communicated to the agent by registered letter with receipt;
the agent may complain to the tribunal «nel termine di dieci giorni dalla
comunicazione». -/
def reclamoTempestivo189 (comunicazione reclamo : Giorno) : Bool := entro comunicazione 10 reclamo

inductive Ripartizione189 | parziale | finale
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 189 5
Reserve still pending at a distribution: art. 227 c. 1 c) CCII for partial
distributions, art. 232 c. 2 second period for the final one. -/
def regolaRiservaPendente189 : Ripartizione189 → Rif
  | .parziale => ⟨227, some 1⟩
  | .finale => ⟨232, some 2⟩

/-! ## Art. 190 — Revocatoria -/

/-- @fonte tu_versamenti 190 1
«I pagamenti di imposte scadute non sono soggetti alla revocatoria prevista
dall'articolo 166» CCII. -/
def revocabile190 (pagamentoImposteScadute revocabileSecondoArt166 : Bool) : Bool :=
  revocabileSecondoArt166 && !pagamentoImposteScadute

/-! ## Art. 191 — Concordato preventivo -/

/-- @fonte tu_versamenti 191 1
In a concordato preventivo the agent does, on the basis of the roll, all
that is needed to insert the credit in the list of claims. -/
def inserimentoDovuto191 (concordatoPreventivo : Bool) : Bool := concordatoPreventivo

/-- @fonte tu_versamenti 191 2
Contested sums are «comunque inserit[e] in via provvisoria nell'elenco ai
fini previsti all'articolo 108, comma 1» CCII (not when the ordinary judge has
jurisdiction, art. 138). -/
def inserimentoProvvisorio191 (contestazioni giurisdizioneGiudiceOrdinario : Bool) : Bool :=
  contestazioni && riservaConcorsualeApplicabile giurisdizioneGiudiceOrdinario

end LeanLeggi.Codice.Versamenti.ParteB
