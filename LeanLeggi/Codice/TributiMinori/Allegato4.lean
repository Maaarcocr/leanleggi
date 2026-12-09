import LeanLeggi.Codice.TributiMinori.Art083_100
/-!
# TU tributi erariali minori, allegato 4: tariffa delle tasse sulle concessioni governative

(ex tariffa allegata al D.P.R. 641/1972, come sostituita dal D.M. 28
dicembre 1995.) Three general rules, then 16 articles in six titles: I
pubblica sicurezza (1–4), II pesca (5), III proprieta' industriale e
intellettuale (6–10), IV radio e televisione (11–14), V professioni (15), VI
altri atti (16).

Items are tagged `<articolo>.<numero>[.<lettera>[.<numero>]]` and notes
`<articolo>.nota<n>`; the three opening paragraphs `premessa.1–3`. Amounts in
euro cents.

Wired to: art. 83 c. 1 (`tassaConcessione`, see `tassaConcessioneAllegato4`),
art. 84 c. 3 (`anniTassaAnnuale`, see `anniTassaAnnualeAllegato4`), art. 85
c. 1 (`ModoPagamentoCG`, see `modiPagamentoAllegato4`), art. 98-bis
(`stazioneRadioelettrica`, see `soggettoArt14`).
-/
namespace LeanLeggi.Codice.TributiMinori.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.TributiMinori

/-! ## Premessa -/

/-- @fonte tu_tributi_minori all.4 premessa.1
«Le tasse devono essere pagate, salva diversa disposizione della tariffa,
mediante versamento sul conto corrente postale intestato a "Agenzia delle
Entrate - tassa di concessione governativa".» -/
def modoPagamentoDefault : ModoPagamentoCG := .ordinario

/-- @fonte tu_tributi_minori all.4 premessa.2
«Le tasse annuali devono essere pagate, salva diversa disposizione della
tariffa, entro il 31 gennaio di ciascuno degli anni solari successivi a
quello di emanazione o di compimento dell'atto.» -/
def termineAnnualeDefault (anno : Nat) : Data := ⟨anno, 1, 31⟩

/-- @fonte tu_tributi_minori all.4 premessa.3
«Gli atti e i provvedimenti elencati nella presente tariffa non sono
soggetti a tassa di concessione governativa se soggetti a tassa di
concessione regionale o comunale sulla base delle disposizioni vigenti in
materia di competenze amministrative.» -/
def esclusoPerTassaLocale (soggettoTassaRegionaleOComunale : Bool) : Bool :=
  soggettoTassaRegionaleOComunale

/-! ## Titolo I — Pubblica sicurezza -/

/-- @fonte tu_tributi_minori all.4 1.1
«Licenza di porto di pistole, rivoltelle o pistole automatiche, armi lunghe
da fuoco e bastoni animati» — «115,00». -/
def t1_1 : Euro := 11500

/-- @fonte tu_tributi_minori all.4 1.nota2
«La tassa puo' essere pagata anche a mezzo marche ed e' ridotta a euro 7,75
per le guardie giurate, forestali e campestri private e comunali e per le
guardie giurate addette ai consorzi di bonifica e di irrigazione.» -/
def t1_ridottaGuardie : Euro := 775

/-- Who applies for a weapons licence (notes 2–3 of art. 1). -/
inductive TitolarePortoArmi
  /-- guardie giurate, forestali e campestri private e comunali, guardie
  giurate dei consorzi di bonifica e di irrigazione (nota 2) -/
  | guardia
  /-- civil State employees under art. 74 reg. P.S. (nota 3) -/
  | dipendenteCivileArt74
  /-- persons of the categories of art. 7 c. 2 L. 36/1990 (nota 3) -/
  | categoriaL36_1990
  /-- financial administration officials, on reasoned request of the
  competent directive bodies (nota 3: «puo' essere rilasciata senza
  pagamento») -/
  | funzionarioFinanziarioSuRichiesta
  /-- foreign diplomatic staff with reciprocity: free permits per the
  conventions and international usage (nota 3) -/
  | diplomaticoReciprocita
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori all.4 1.nota3
«Non sono soggette a tassa le licenze rilasciate a dipendenti civili dello
Stato a norma dell'art. 74 del regolamento di pubblica sicurezza nonche'
alle persone comprese nelle categorie individuate a norma dell'art. 7,
comma 2, della legge 21 febbraio 1990, n. 36. La licenza puo' essere
rilasciata senza pagamento di tassa, su motivata richiesta …, ai funzionari
dell'amministrazione finanziaria …. Per la concessione a titolo di
reciprocita' dei permessi gratuiti … al personale diplomatico degli Stati
esteri, si osservano le convenzioni e gli usi internazionali.» -/
def esentePortoArmi : TitolarePortoArmi → Bool
  | .dipendenteCivileArt74 | .categoriaL36_1990
  | .funzionarioFinanziarioSuRichiesta | .diplomaticoReciprocita => true
  | _ => false

/-- @fonte tu_tributi_minori all.4 1.nota1
«La tassa e' dovuta per ciascun tipo d'arma.» Tax for a licence covering
`tipiArma` kinds of weapon (pistols, long firearms, «bastoni animati"…),
with the reduction of nota 2 and the exemptions of nota 3. -/
def tassaArt1 (t : TitolarePortoArmi) (tipiArma : Nat) : Euro :=
  if esentePortoArmi t then 0
  else (tipiArma : Int) * (if t == .guardia then t1_ridottaGuardie else t1_1)

/-- @fonte tu_tributi_minori all.4 2.1
«Licenza di porto di fucile anche per uso di caccia (legge 11 febbraio 1992,
n. 157, art. 22): tassa di rilascio, di rinnovo e annuale.» — «168,00». -/
def t2_1 : Euro := 16800

/-- @fonte tu_tributi_minori all.4 2.nota2
«Le tasse di cui al comma 1 sono ridotte a euro 7,75 per le guardie di cui
alla nota 2 dell'art. 1.» -/
def t2_ridottaGuardie : Euro := 775

/-- @fonte tu_tributi_minori all.4 2.nota4
«E' dovuta una addizionale di euro 5,16 alle tasse di cui al comma 1 (legge
11 febbraio 1992, n. 157, art. 24).» Added to every tax of 2.1 (issue,
renewal, annual), reduced or not. -/
def t2_addizionale : Euro := 516

/-- @fonte tu_tributi_minori all.4 2.nota1
«Le licenze sono valide per sei anni. Agli effetti delle tasse annuali si
intende per anno il periodo di dodici mesi decorrente dalla data
corrispondente a quella di emanazione della licenza; la tassa deve essere
pagata, per ciascun anno successivo a quello di emanazione, prima dell'uso
dell'arma e non e' dovuta per gli anni nei quali non se ne fa uso.»
Licence year (0 = the year of issue) of a date, counted in 12-month periods
from the issue date; `none` once the six years have run. -/
def annoLicenzaCaccia (emissione d : Data) : Option Nat :=
  if d.lt emissione then none else
  let mesi := d.mAss - emissione.mAss - (if d.giorno < emissione.giorno then 1 else 0)
  if mesi / 12 < 6 then some (mesi / 12) else none

/-- Kind of payment under art. 2. -/
inductive TassaCaccia | rilascio | rinnovo | annuale
  deriving DecidableEq, Repr

/-- Tax under art. 2 (with notes 1, 2, 4). For the annual tax: due only in a
licence year after the first, and only if the weapon is used in it (to be
paid before use). -/
def tassaArt2 (guardia : Bool) (k : TassaCaccia) (emissione usoIl : Data) : Euro :=
  let base := (if guardia then t2_ridottaGuardie else t2_1) + t2_addizionale
  match k with
  | .rilascio | .rinnovo => base
  | .annuale =>
      match annoLicenzaCaccia emissione usoIl with
      | some (_ + 1) => base
      | _ => 0

/-- @fonte tu_tributi_minori all.4 3.1
«Autorizzazione all'esercizio di case da gioco: tassa di rilascio e per ogni
anno di validita'» — «539.200,00». -/
def t3_1 : Euro := 53920000

/-- @fonte tu_tributi_minori all.4 3.nota1
«La tassa si riferisce ad autorizzazioni date tanto con legge quanto con atto
amministrativo: essa e' dovuta dalle regioni, dalle province e dai comuni
titolari della casa da gioco anche quando non la gestiscono direttamente.»
The liable person is the owner body, whoever manages the casino. -/
def debitoreArt3 (titolare _gestore : String) : String := titolare

/-- @fonte tu_tributi_minori all.4 4.1.a
«fabbricati di oggetti preziosi ed esercenti di industrie o arti affini» —
«404,00» (issue and renewal of the licence for precious metals). -/
def t4_1a : Euro := 40400
/-- @fonte tu_tributi_minori all.4 4.1.b
«commercianti e mediatori di oggetti preziosi, nonche' fabbricanti,
commercianti ed esercenti stranieri che intendono esercitare nello Stato il
commercio di oggetti preziosi da essi importati» — «270,00». -/
def t4_1b : Euro := 27000
/-- @fonte tu_tributi_minori all.4 4.1.c
«agenti, rappresentanti, commessi viaggiatori e piazzisti dei fabbricanti,
commercianti ed esercenti stranieri di cui alla lettera b)» — «81,00». -/
def t4_1c : Euro := 8100
/-- @fonte tu_tributi_minori all.4 4.1.d
«cesellatori, orafi e incastratori di pietre preziose» — «81,00». -/
def t4_1d : Euro := 8100
/-- @fonte tu_tributi_minori all.4 4.1.e
«fabbricanti e commercianti di articoli con montature o guarnizioni in
metalli preziosi» — «202,00». -/
def t4_1e : Euro := 20200

/-! ## Titolo II — Pesca -/

/-- @fonte tu_tributi_minori all.4 5.1
«Licenza per la pesca professionale marittima …: per ogni unita' adibita» —
«404,00». -/
def t5_1 : Euro := 40400

def tassaArt5 (unita : Nat) : Euro := (unita : Int) * t5_1

/-! ## Titolo III — Proprietà industriale e intellettuale -/

/-- @fonte tu_tributi_minori all.4 6.1.a
«tassa di domanda, comprensiva della tassa di pubblicazione e di quella per
la protezione provvisoria (prima della concessione)» — «236,00». -/
def t6_1a : Euro := 23600

/-- @fonte tu_tributi_minori all.4 6.1.b
«tassa per il mantenimento in vita della privativa (dalla concessione della
privativa)»: year 1 «101,00», 2 «135,00», 3 «168,00», 4 «202,00», 5 «236,00»,
6 «270,00», 7 «303,00», 8 «337,00», 9 «371,00», 10 «404,00», 11 «438,00», 12
«472,00», 13 «505,00», 14 «539,00», 15 «573,00», 16 «607,00», 17 «640,00», 18
«674,00», 19 «708,00», «20 e successive» «741,00». `anno` counts from 1. -/
def t6_1b (anno : Nat) : Euro :=
  match anno with
  | 0 => 0
  | 1 => 10100 | 2 => 13500 | 3 => 16800 | 4 => 20200 | 5 => 23600
  | 6 => 27000 | 7 => 30300 | 8 => 33700 | 9 => 37100 | 10 => 40400
  | 11 => 43800 | 12 => 47200 | 13 => 50500 | 14 => 53900 | 15 => 57300
  | 16 => 60700 | 17 => 64000 | 18 => 67400 | 19 => 70800
  | _ => 74100

/-- @fonte tu_tributi_minori all.4 6.2.a
«Tasse per le licenze obbligatorie su privative per nuove varieta' vegetali:
a) per la domanda» — «539,00». -/
def t6_2a : Euro := 53900
/-- @fonte tu_tributi_minori all.4 6.2.b
«b) per la concessione» — «1.820,00». -/
def t6_2b : Euro := 182000

/-- @fonte tu_tributi_minori all.4 6.3
«Tasse per le trascrizioni di atti relativi alle privative per nuove
varieta' vegetali: per ogni privativa 81,00; per la lettera di incarico
34,00». -/
def t6_3 (privative : Nat) (letteraIncarico : Bool) : Euro :=
  8100 * (privative : Int) + (if letteraIncarico then 3400 else 0)

/-- @fonte tu_tributi_minori all.4 6.4
«La tassa di domanda per nuova varieta' vegetale, comprensiva della tassa
di pubblicazione e di quella di protezione provvisoria, non e' rimborsabile.»
Amount refundable of the 6.1 a) tax: nothing. -/
def rimborso6_1a (_versato : Euro) : Euro := 0

/-- @fonte tu_tributi_minori all.4 7.1.a
«Registrazione per marchi d'impresa …: a) per la domanda di primo deposito»
— «34,00». -/
def t7_1a : Euro := 3400
/-- @fonte tu_tributi_minori all.4 7.1.b.1
«b) per il rilascio dell'attestato di primo deposito di quello di
rinnovazione: 1) riguardante generi di una sola classe» — «67,00». -/
def t7_1b1 : Euro := 6700
/-- @fonte tu_tributi_minori all.4 7.1.b.2
«2) per ogni classe in piu'» — «34,00». -/
def t7_1b2 : Euro := 3400

/-- Issue of the certificate of first filing or of renewal of a trade mark
for `classi` classes (7.1 b). -/
def t7_1b (classi : Nat) : Euro :=
  if classi = 0 then 0 else t7_1b1 + t7_1b2 * ((classi - 1 : Nat) : Int)

/-- @fonte tu_tributi_minori all.4 7.2.a
«Registrazione per marchi di certificazione e collettivi: a) per la domanda
di primo deposito» — «135,00». -/
def t7_2a : Euro := 13500
/-- @fonte tu_tributi_minori all.4 7.2.b
«b) per il rilascio dell'attestato di primo deposito o di quello di
rinnovazione riguardante generi di una o piu' classi» — «202,00». -/
def t7_2b : Euro := 20200
/-- @fonte tu_tributi_minori all.4 7.3
«Domanda di registrazione internazionale del marchio o di rinnovazione» —
«135,00». -/
def t7_3 : Euro := 13500
/-- @fonte tu_tributi_minori all.4 7.4.a
«Registrazioni per marchi d'impresa, di certificazione o per marchi
collettivi, nazionali o internazionali: a) per lettera di incarico» —
«34,00». -/
def t7_4a : Euro := 3400
/-- @fonte tu_tributi_minori all.4 7.4.b
«b) per il ritardo nella rinnovazione della registrazione (entro il
semestre)» — «34,00». -/
def t7_4b : Euro := 3400
/-- @fonte tu_tributi_minori all.4 7.4.c
«c) per la trascrizione di atto di trasferimento» — «81,00». -/
def t7_4c : Euro := 8100

/-- @fonte tu_tributi_minori all.4 7.nota1
«Per la classificazione dei generi di prodotti o servizi si veda la
classificazione internazionale risultante dall'accordo di Nizza 15 giugno
1957»: the classes of 7.1 b) are Nice classes; number of classes of an
application listing goods in `classiNizza`. -/
def numeroClassi (classiNizza : List Nat) : Nat := classiNizza.eraseDups.length

/-- @fonte tu_tributi_minori all.4 7.nota2
«La registrazione dura dieci anni a partire dalla data di deposito della
domanda.» -/
def scadenzaMarchio (deposito : Data) : Data := deposito.piuMesi 120

/-- Outcome of a renewal application. -/
inductive EsitoRinnovo | tempestivo | tardivoConSovrattassa | inammissibile
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori all.4 7.nota3
«La rinnovazione si effettua per periodi di dieci anni su domanda da
depositarsi entro gli ultimi dodici mesi di scadenza del decennio in corso,
trascorso il quale la registrazione puo' essere rinnovata nei sei mesi
successivi al mese di detta scadenza, con l'applicazione di cui al
controindicato n. 4 b).» -/
def esitoRinnovo (scadenza domanda : Data) : EsitoRinnovo :=
  if domanda.le scadenza &&
      (⟨scadenza.anno - 1, scadenza.mese, scadenza.giorno⟩ : Data).le domanda then .tempestivo
  else if scadenza.lt domanda && domanda.mAss ≤ scadenza.mAss + 6 then .tardivoConSovrattassa
  else .inammissibile

/-- Tax for a renewal of a trade mark for `classi` classes: 7.1 b), plus
7.4 b) when late. -/
def tassaRinnovoMarchio (scadenza domanda : Data) (classi : Nat) : Option Euro :=
  match esitoRinnovo scadenza domanda with
  | .tempestivo => some (t7_1b classi)
  | .tardivoConSovrattassa => some (t7_1b classi + t7_4b)
  | .inammissibile => none

/-- @fonte tu_tributi_minori all.4 7.nota4
«Ogni domanda deve avere per oggetto un solo marchio.» -/
def domandaMarchioRegolare (marchi : Nat) : Bool := marchi == 1

/-- @fonte tu_tributi_minori all.4 7.nota5
«La tassa di domanda e la tassa di rilascio dell'attestato di primo deposito
devono essere pagate prima del deposito della domanda. Del pari la tassa di
rilascio dell'attestato di rinnovazione deve essere pagata prima del
deposito della relativa domanda.» -/
def pagamentoMarchioTempestivo (pagamento deposito : Data) : Bool := pagamento.le deposito

/-- @fonte tu_tributi_minori all.4 7.nota6
«In caso di rigetto della domanda o di rinuncia alla medesima, prima che la
registrazione sia stata effettuata, sono rimborsate le somme versate, ad
eccezione della tassa di domanda.» -/
def rimborsoMarchio (rigettoORinunciaPrimaRegistrazione : Bool) (versato tassaDomanda : Euro) : Euro :=
  if rigettoORinunciaPrimaRegistrazione then versato - tassaDomanda else 0

/-- @fonte tu_tributi_minori all.4 8.1.a
«Registrazione delle topografie dei prodotti a semiconduttori …: a) per la
domanda» — «1.011,00». -/
def t8_1a : Euro := 101100
/-- @fonte tu_tributi_minori all.4 8.1.b
«b) per la registrazione» — «809,00». -/
def t8_1b : Euro := 80900
/-- @fonte tu_tributi_minori all.4 8.1.c
«c) per la trascrizione di atto di trasferimento o di costituzione di
diritti di garanzia» — «81,00». -/
def t8_1c : Euro := 8100

/-- @fonte tu_tributi_minori all.4 8.nota1
«La tassa di cui alla lettera b) deve essere pagata, su richiesta
dell'Ufficio italiano brevetti e marchi, entro sessanta giorni dalla data di
ricezione della stessa: decorso inutilmente il termine, l'ufficio respinge
la domanda.» Whether the application is rejected. -/
def domandaTopografiaRespinta (ricezioneRichiesta : Giorno) (pagamento : Option Giorno) : Bool :=
  match pagamento with
  | some p => p > ricezioneRichiesta + 60
  | none => true

/-- @fonte tu_tributi_minori all.4 9.1.a
«Certificati complementari di protezione di medicinali … e di prodotti
fitosanitari: a) per la domanda» — «404,00». -/
def t9_1a : Euro := 40400
/-- @fonte tu_tributi_minori all.4 9.1.b
«b) per ciascun anno di mantenimento in vita del certificato» — «1.011,00». -/
def t9_1b : Euro := 101100
/-- @fonte tu_tributi_minori all.4 9.1.c
«c) per la trascrizione di atto di trasferimento o di costituzione di
diritti di garanzia» — «67,00». -/
def t9_1c : Euro := 6700

/-- @fonte tu_tributi_minori all.4 9.nota1
«La tassa di cui alla lettera b) deve essere pagata entro il ventesimo anno
di validita' del brevetto al quale il certificato si riferisce.»
`annoBrevetto` = year of validity of the patent in which it is paid. -/
def pagamento9_1bTempestivo (annoBrevetto : Nat) : Bool := annoBrevetto ≤ 20

/-- @fonte tu_tributi_minori all.4 10.1
«Registrazione di atti tra vivi che trasferiscono in tutto o in parte
diritti di autore … nonche' di atti di divisione o di societa' relativi ai
diritti medesimi (art. 104 della legge 22 aprile 1941, n. 633): per ogni
registrazione» — «81,00». -/
def t10_1 : Euro := 8100
/-- @fonte tu_tributi_minori all.4 10.2.a
«Deposito, con dichiarazione di riserva dei diritti … di progetti di lavori
dell'ingegneria o lavori analoghi …: a) per ogni progetto» — «34,00». -/
def t10_2a : Euro := 3400

/-! ## Titolo IV — Radio e televisione -/

/-- @fonte tu_tributi_minori all.4 11.1.a.1
Local terrestrial broadcasting, «a) di programmi televisivi: 1) tassa di
rilascio o di rinnovo» — «4.044,00». -/
def t11_1a1 : Euro := 404400
/-- @fonte tu_tributi_minori all.4 11.1.a.2
«2) tassa annuale» — «2.022,00». -/
def t11_1a2 : Euro := 202200
/-- @fonte tu_tributi_minori all.4 11.1.b.1
«b) di programmi radiofonici: 1) tassa di rilascio o di rinnovo» —
«674,00». -/
def t11_1b1 : Euro := 67400
/-- @fonte tu_tributi_minori all.4 11.1.b.2
«2) tassa annuale» — «337,00». -/
def t11_1b2 : Euro := 33700
/-- @fonte tu_tributi_minori all.4 11.2.a.1
National terrestrial broadcasting, «a) di programmi televisivi: 1) tassa di
rilascio o di rinnovo» — «13.480,00». -/
def t11_2a1 : Euro := 1348000
/-- @fonte tu_tributi_minori all.4 11.2.a.2
«2) tassa annuale» — «6.740,00». -/
def t11_2a2 : Euro := 674000
/-- @fonte tu_tributi_minori all.4 11.2.b.1
«b) di programmi radiofonici: 1) tassa di rilascio o di rinnovo» —
«2.696,00». -/
def t11_2b1 : Euro := 269600
/-- @fonte tu_tributi_minori all.4 11.2.b.2
«2) tassa annuale» — «1.348,00». -/
def t11_2b2 : Euro := 134800
/-- @fonte tu_tributi_minori all.4 11.3.a
«Concessione per la installazione e l'esercizio di reti per la diffusione
via cavo di programmi televisivi …: a) tassa di rilascio o di rinnovo» —
«3.370,00». -/
def t11_3a : Euro := 337000
/-- @fonte tu_tributi_minori all.4 11.3.b
«b) tassa annuale» — «1.685,00». -/
def t11_3b : Euro := 168500

/-- @fonte tu_tributi_minori all.4 11.nota1
«Le tasse sono ridotte al 25% ai concessionari privati per la
radiodiffusione sonora a carattere comunitario.» -/
def riduzione11 (concessionarioComunitario : Bool) (importo : Euro) : Euro :=
  if concessionarioComunitario then pct importo 25 100 else importo

/-- @fonte tu_tributi_minori all.4 12.1.a
«Autorizzazione per la trasmissione di programmi televisivi in contemporanea
via etere o via cavo …: a) tassa di rilascio» — «5.392,00». -/
def t12_1a : Euro := 539200
/-- @fonte tu_tributi_minori all.4 12.1.b
«b) tassa annuale» — «2.696,00». -/
def t12_1b : Euro := 269600

/-- @fonte tu_tributi_minori all.4 13.1.a.1
Repeaters of programmes «a) irradiati da organismi di radiodiffusione esteri
…: 1) tassa di rilascio o di rinnovo» — «4.044,00». -/
def t13_1a1 : Euro := 404400
/-- @fonte tu_tributi_minori all.4 13.1.a.2
«2) tassa annuale» — «2.696,00». -/
def t13_1a2 : Euro := 269600
/-- @fonte tu_tributi_minori all.4 13.1.b.1
«b) irradiati dalle concessionarie del servizio pubblico 1) tassa di
rilascio o di rinnovo» — «404,00». -/
def t13_1b1 : Euro := 40400
/-- @fonte tu_tributi_minori all.4 13.1.b.2
«2) tassa annuale» — «270,00». -/
def t13_1b2 : Euro := 27000

/-- @fonte tu_tributi_minori all.4 13.nota1
«Le tasse sono dovute per ciascun impianto o rete.» -/
def perImpianto (impianti : Nat) (importo : Euro) : Euro := (impianti : Int) * importo

/-- @fonte tu_tributi_minori all.4 14.1.a
«Licenza o documento sostitutivo per l'impiego di apparecchiature terminali
per il servizio radiomobili pubblico terrestre di comunicazione …: per ogni
mese di utenza: a) utenze residenziali» — «5,16». -/
def t14_1a : Euro := 516
/-- @fonte tu_tributi_minori all.4 14.1.b
«b) utenze affari» — «12,91». -/
def t14_1b : Euro := 1291

/-- @fonte tu_tributi_minori all.4 14.nota3
«La tassa non e' dovuta per le licenze o i documenti sostitutivi intestati
ad invalidi a seguito di perdita anatomica o funzionale di entrambi gli arti
inferiori nonche' a non vedenti e a sordi. L'invalidita' deve essere
attestata dalla competente unita' sanitaria locale e la relativa
certificazione prodotta al concessionario del servizio all'atto della
stipulazione dell'abbonamento.» -/
def esente14 (invaliditaQualificata certificazioneASLProdotta : Bool) : Bool :=
  invaliditaQualificata && certificazioneASLProdotta

/-- @fonte tu_tributi_minori all.4 14.nota1
«La tassa e' dovuta, con riferimento al numero di mesi di utenza considerati
in ciascuna bolletta, congiuntamente al canone di abbonamento.» Tax charged
in a bill covering `mesi` months. -/
def tassa14Bolletta (affari : Bool) (mesi : Nat) (invaliditaQualificata certificazione : Bool) : Euro :=
  if esente14 invaliditaQualificata certificazione then 0
  else (mesi : Int) * (if affari then t14_1b else t14_1a)

/-- Art. 98-bis read into art. 14: the licence of art. 160 of the electronic
communications code covers «stazioni radioelettriche», including the
terminals of the mobile service. -/
def soggettoArt14 (stazioneArt160 terminaleRadiomobile : Bool) : Bool :=
  stazioneRadioelettrica stazioneArt160 terminaleRadiomobile

/-! ## Titolo V — Professioni, arti e mestieri -/

/-- Registrations of art. 15. -/
inductive Iscrizione15
  | mediatoriCCIAA | costruttoriEImpreseFSRifiuti | speditoriEdEsportatori
  | agentiMediatoriAssicurazione | peritiAssicurativi | concessionariRiscossione
  | giornaliPeriodici | attivitaIndustrialiCommercialiProfessioni | alboArt31TUF
  deriving DecidableEq, Repr

/-- Art. 15: «Iscrizioni riguardanti le voci della tariffa soppresse dall'art.
3, comma 138, della legge 28 dicembre 1995, n. 549, e precedentemente
iscritte agli articoli sottoindicati della tariffa approvata con il decreto
ministeriale 20 agosto 1992» — «168,00».
@fonte tu_tributi_minori all.4 15.1
@fonte tu_tributi_minori all.4 15.2
@fonte tu_tributi_minori all.4 15.3
@fonte tu_tributi_minori all.4 15.4
@fonte tu_tributi_minori all.4 15.5
@fonte tu_tributi_minori all.4 15.6
@fonte tu_tributi_minori all.4 15.7
@fonte tu_tributi_minori all.4 15.8
1. «Mediatori nel ruolo delle camere di commercio, industria, artigianato e
agricoltura (art. 70)»; 2. «Costruttori, imprese ammesse a gestire in
appalto dell'Ente ferrovie dello Stato e imprese ammesse a gestire servizi
di raccolta, trasporto e smaltimento dei rifiuti urbani (art. 71)»; 3.
«Esercenti imprese di spedizione … ed esportatori dei prodotti
ortofrutticoli (art. 72)»; 4. «Agenti di assicurazione e mediatori di
assicurazione (art. 73)»; 5. «Periti assicurativi … (art. 74)»; 6.
«Concessionari del servizio di riscossione dei tributi e collettori (art.
75)»; 7. «Giornali e periodici (art. 82)»; 8. «Esercizio di attivita'
industriali o commerciali e di professioni arti o mestieri (art. 86)». -/
def t15 (_i : Iscrizione15) : Euro := 16800

/-- @fonte tu_tributi_minori all.4 15.9
«Iscrizione all'albo di cui all'articolo 31, comma 4, del testo unico di cui
al decreto legislativo 24 febbraio 1998, n. 58. La tassa e' dovuta per le
iscrizioni successive alla data di entrata in vigore della presente legge.»
@parziale «presente legge» has no referent in the testo unico (see
`AnomalieAllegati`): its date is an input. -/
def tassa15_9 (dataIscrizione vigenzaPresenteLegge : Data) : Euro :=
  if vigenzaPresenteLegge.lt dataIscrizione then t15 .alboArt31TUF else 0

/-- Tax for a registration of art. 15. -/
def tassaArt15 (i : Iscrizione15) (dataIscrizione vigenzaPresenteLegge : Data) : Euro :=
  if i == .alboArt31TUF then tassa15_9 dataIscrizione vigenzaPresenteLegge else t15 i

/-! ## Titolo VI — Altri atti -/

/-- @fonte tu_tributi_minori all.4 16.1
«Bollatura e numerazione di libri e registri (art. 2215 del codice civile):
per ogni 500 pagine o frazione di 500 pagine» — «67,00». -/
def t16_1 (pagine : Nat) : Euro := 6700 * (((pagine + 499) / 500 : Nat) : Int)

/-- A book or register presented for numbering and stamping. -/
structure Libro where
  pagine : Nat
  /-- a book of art. 2215 c.c., or one stamped by law or voluntarily (art.
  2218 c.c.) -/
  bollatoPerLeggeOVolontariamente : Bool := true
  /-- kept only because tax laws require it -/
  soloLeggiTributarie : Bool := false
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori all.4 16.nota1
«La tassa puo' essere pagata anche a mezzo marche ed e' dovuta per i libri di
cui all'art. 2215 del codice civile e per tutti gli altri libri e registri
che per obbligo di legge o volontariamente (art. 2218 codice civile) sono
fatti bollare nei modi ivi indicati, tranne quelli la cui tenuta e'
prescritta soltanto da leggi tributarie.» -/
def libroSoggetto16 (l : Libro) : Bool := l.bollatoPerLeggeOVolontariamente && !l.soloLeggiTributarie

/-- @fonte tu_tributi_minori all.4 16.nota2
«L'attestazione del versamento della tassa deve essere esibita al pubblico
ufficiale, il quale vi appone la data, la firma e il timbro e ne riporta gli
estremi sul libro o registro.» The stamping is regular when the receipt was
shown and annotated. -/
def bollaturaRegolare (attestazioneEsibita estremiRiportati : Bool) : Bool :=
  attestazioneEsibita && estremiRiportati

/-- An undertaking presenting books for stamping. -/
structure Impresa where
  soggettoIva : Bool
  societaDiCapitali : Bool
  /-- capital or endowment fund at 1 January, in cents -/
  capitaleAl1Gennaio : Euro
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori all.4 16.nota3
«Per la numerazione e bollatura di libri e registri tenuti da esercenti
imprese, soggetti d'imposta agli effetti dell'IVA, la tassa e' dovuta
annualmente per le sole societa' di capitali nella misura forfettaria di
euro 309,86, prescindendo dal numero dei libri o registri tenuti e delle
relative pagine; tale misura e' elevata a euro 516,46 se il capitale o il
fondo di dotazione supera, alla data del 1° gennaio, l'importo di euro
516.456,90.» Annual flat tax, if due. -/
def forfait16 (i : Impresa) : Option Euro :=
  if i.soggettoIva && i.societaDiCapitali then
    some (if i.capitaleAl1Gennaio > 51645690 then 51646 else 30986)
  else none

/-- Art. 16 for one year: the società di capitali subject to VAT pay the flat
annual tax of nota 3 whatever they stamp; anyone else pays 16.1 for each
book subject under nota 1. (Nota 3 is read as replacing the per-page tax for
the società di capitali only; for other VAT undertakings 16.1 applies.) -/
def tassaArt16 (i : Impresa) (libri : List Libro) : Euro :=
  match forfait16 i with
  | some f => f
  | none => somma ((libri.filter libroSoggetto16).map (fun l => t16_1 l.pagine))

/-- Deadline of the nota 3 flat tax: «entro il termine di versamento
dell'imposta sul valore aggiunto dovuta per l'anno precedente» (an input
date); in the start-up year, «in modo ordinario prima della presentazione
della relativa dichiarazione». -/
def termineForfait16 (annoInizio : Bool) (termineSaldoIva presentazioneDichiarazione : Data) : Data :=
  if annoInizio then presentazioneDichiarazione else termineSaldoIva

/-!
@nonnormativo tu_tributi_minori all.4 2.nota3 note suppressed by D.Lgs. 141/2026
@nonnormativo tu_tributi_minori all.4 5.nota1 «Soppressa»
@nonnormativo tu_tributi_minori all.4 9.nota2 note suppressed by D.Lgs. 141/2026
@nonnormativo tu_tributi_minori all.4 10.2.b «LETTERA NON PIU' PREVISTA DAL D.LGS. 5 AGOSTO 2026, N. 141»
@nonnormativo tu_tributi_minori all.4 14.nota2 delegation of the remittance terms to a ministerial decree
-/

/-! ## The tariff as a whole -/

/-- An item of the tariff with a fixed amount. -/
inductive VoceCG
  | a1_1 | a2_1 | a3_1
  | a4_1a | a4_1b | a4_1c | a4_1d | a4_1e
  | a5_1
  | a6_1a | a6_1b (anno : Nat) | a6_2a | a6_2b
  | a7_1a | a7_1b (classi : Nat) | a7_2a | a7_2b | a7_3 | a7_4a | a7_4b | a7_4c
  | a8_1a | a8_1b | a8_1c
  | a9_1a | a9_1b | a9_1c
  | a10_1 | a10_2a
  | a11_1a1 | a11_1a2 | a11_1b1 | a11_1b2 | a11_2a1 | a11_2a2 | a11_2b1 | a11_2b2
  | a11_3a | a11_3b
  | a12_1a | a12_1b
  | a13_1a1 | a13_1a2 | a13_1b1 | a13_1b2
  | a14_1a | a14_1b
  | a15 (i : Iscrizione15)
  | a16_1 (pagine : Nat)
  deriving DecidableEq, Repr

/-- Base amount of an item (before the notes' reductions and multipliers). -/
def importo : VoceCG → Euro
  | .a1_1 => t1_1 | .a2_1 => t2_1 | .a3_1 => t3_1
  | .a4_1a => t4_1a | .a4_1b => t4_1b | .a4_1c => t4_1c | .a4_1d => t4_1d | .a4_1e => t4_1e
  | .a5_1 => t5_1
  | .a6_1a => t6_1a | .a6_1b n => t6_1b n | .a6_2a => t6_2a | .a6_2b => t6_2b
  | .a7_1a => t7_1a | .a7_1b n => t7_1b n | .a7_2a => t7_2a | .a7_2b => t7_2b | .a7_3 => t7_3
  | .a7_4a => t7_4a | .a7_4b => t7_4b | .a7_4c => t7_4c
  | .a8_1a => t8_1a | .a8_1b => t8_1b | .a8_1c => t8_1c
  | .a9_1a => t9_1a | .a9_1b => t9_1b | .a9_1c => t9_1c
  | .a10_1 => t10_1 | .a10_2a => t10_2a
  | .a11_1a1 => t11_1a1 | .a11_1a2 => t11_1a2 | .a11_1b1 => t11_1b1 | .a11_1b2 => t11_1b2
  | .a11_2a1 => t11_2a1 | .a11_2a2 => t11_2a2 | .a11_2b1 => t11_2b1 | .a11_2b2 => t11_2b2
  | .a11_3a => t11_3a | .a11_3b => t11_3b
  | .a12_1a => t12_1a | .a12_1b => t12_1b
  | .a13_1a1 => t13_1a1 | .a13_1a2 => t13_1a2 | .a13_1b1 => t13_1b1 | .a13_1b2 => t13_1b2
  | .a14_1a => t14_1a | .a14_1b => t14_1b
  | .a15 i => t15 i
  | .a16_1 p => t16_1 p

/-- Items whose tariff provides an annual tax (art. 84 c. 3): «tassa
annuale» or a tax «per ogni anno di validita'», «per ciascun anno». -/
def tassaAnnualePrevista : VoceCG → Bool
  | .a2_1 | .a3_1 | .a6_1b _ | .a9_1b
  | .a11_1a2 | .a11_1b2 | .a11_2a2 | .a11_2b2 | .a11_3b
  | .a12_1b | .a13_1a2 | .a13_1b2 => true
  | _ => false

/-- Ways of payment the tariff provides for an item (art. 85 c. 1): ordinary
by default (premessa.1); marche also for arts. 1 (nota 2) and 16 (nota 1);
art. 14 with the bill (nota 1, «negli altri modi»). -/
def modiPagamentoAllegato4 : VoceCG → List ModoPagamentoCG
  | .a1_1 | .a16_1 _ => [.ordinario, .straordinarioMarche]
  | .a14_1a | .a14_1b => [.altroTariffa]
  | _ => [modoPagamentoDefault]

/-- @fonte tu_tributi_minori 83 1
Art. 83 c. 1 with allegato 4 supplied: the tax of a listed act is the
amount of its item, unless the act is subject to a regional or municipal
concession tax (premessa.3). -/
def tassaConcessioneAllegato4 (v : Option VoceCG) (soggettoTassaLocale : Bool) : Euro :=
  if esclusoPerTassaLocale soggettoTassaLocale then 0 else tassaConcessione (v.map importo)

/-- @fonte tu_tributi_minori 84 3
Art. 84 c. 3 with allegato 4 supplied: years in which the annual tax is due
and, for each, its deadline: 31 January (premessa.2, «salva diversa
disposizione della tariffa»), except where the tariff sets its own: art. 2
nota 1 («per ciascun anno successivo a quello di emanazione, prima dell'uso
dell'arma», the year running from the issue date: see `tassaArt2`) and art.
9 nota 1 («entro il ventesimo anno di validita' del brevetto»: see
`pagamento9_1bTempestivo`), for which no calendar deadline is given
(`none`). -/
def anniTassaAnnualeAllegato4 (v : VoceCG) (emissione scadenza : Data) : List (Nat × Option Data) :=
  (anniTassaAnnuale emissione scadenza (tassaAnnualePrevista v)).map
    fun a => (a, match v with
      | .a2_1 | .a9_1b => none
      | _ => some (termineAnnualeDefault a))

/-! ## Checks -/

theorem porto_pistola_due_tipi : tassaArt1 .altro 2 = 23000 := by decide
theorem porto_guardia : tassaArt1 .guardia 1 = 775 := by decide
theorem porto_dipendente : tassaArt1 .dipendenteCivileArt74 1 = 0 := by decide
theorem caccia_rilascio : tassaArt2 false .rilascio ⟨2027, 3, 10⟩ ⟨2027, 3, 10⟩ = 17316 := by decide
/-- The annual tax is not due in the year of issue … -/
theorem caccia_primo_anno : tassaArt2 false .annuale ⟨2027, 3, 10⟩ ⟨2027, 11, 1⟩ = 0 := by decide
/-- … is due in the second licence year if the gun is used … -/
theorem caccia_secondo_anno : tassaArt2 false .annuale ⟨2027, 3, 10⟩ ⟨2028, 9, 1⟩ = 17316 := by decide
/-- … and not after six years. -/
theorem caccia_scaduta : tassaArt2 false .annuale ⟨2027, 3, 10⟩ ⟨2033, 3, 10⟩ = 0 := by decide
theorem casa_gioco : importo .a3_1 = 53920000 := by decide
theorem privativa_anno_25 : t6_1b 25 = 74100 := by decide
theorem marchio_tre_classi : t7_1b 3 = 13500 := by decide
theorem rinnovo_tempestivo : tassaRinnovoMarchio ⟨2030, 5, 10⟩ ⟨2030, 1, 15⟩ 1 = some 6700 := by decide
theorem rinnovo_tardivo : tassaRinnovoMarchio ⟨2030, 5, 10⟩ ⟨2030, 11, 30⟩ 1 = some 10100 := by decide
theorem rinnovo_fuori_termine : tassaRinnovoMarchio ⟨2030, 5, 10⟩ ⟨2030, 12, 1⟩ 1 = none := by decide
theorem rinnovo_troppo_presto : tassaRinnovoMarchio ⟨2030, 5, 10⟩ ⟨2029, 5, 9⟩ 1 = none := by decide
theorem radio_comunitaria : riduzione11 true t11_1b1 = 16850 := by decide
theorem telefonino_affari : tassa14Bolletta true 2 false false = 2582 := by decide
theorem telefonino_invalido : tassa14Bolletta false 2 true true = 0 := by decide
theorem bollatura_501 : t16_1 501 = 13400 := by decide
theorem srl_piccola : tassaArt16 ⟨true, true, 1000000⟩ [] = 30986 := by decide
theorem spa_grande : tassaArt16 ⟨true, true, 100000000⟩ [⟨2000, true, false⟩] = 51646 := by decide
theorem snc_libro_giornale : tassaArt16 ⟨true, false, 0⟩ [⟨600, true, false⟩, ⟨300, true, true⟩] = 13400 := by decide
theorem concessione_locale : tassaConcessioneAllegato4 (some .a4_1a) true = 0 := by decide
theorem annuale_tv :
    anniTassaAnnualeAllegato4 .a11_1a2 ⟨2027, 3, 1⟩ ⟨2029, 3, 1⟩ = [(2028, some ⟨2028, 1, 31⟩), (2029, some ⟨2029, 1, 31⟩)] := by decide
/-- The hunting licence's annual tax has no 31 January deadline: it is paid
before the weapon is used (2.nota1). -/
theorem annuale_caccia_prima_dell_uso :
    (anniTassaAnnualeAllegato4 .a2_1 ⟨2027, 3, 1⟩ ⟨2033, 3, 1⟩).all (·.2 == none) = true := by decide
theorem topografia_respinta : domandaTopografiaRespinta 100 (some 161) = true := by decide

end LeanLeggi.Codice.TributiMinori.Allegati
