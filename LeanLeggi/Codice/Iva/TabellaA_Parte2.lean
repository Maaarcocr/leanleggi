import LeanLeggi.Codice.Iva.TabellaA_Parte1
/-!
# TU IVA (D.Lgs. 10/2026), Tabella A, parte II — beni e servizi al 4 per cento

Each entry is a constructor of `VoceParteII`; where the entry's text carries a
condition or an exclusion that can be checked on facts, the constructor takes
those facts. `aliquotaParteII v = some 4` when the entry applies, `none` when the
facts fall outside it (the good is then not in this entry).
-/
namespace LeanLeggi.Codice.Iva.Allegati
open LeanLeggi.Codice

/-- Cadastral category of a dwelling: the luxury categories A1, A8, A9 are excluded
from the house entries. -/
inductive CategoriaCatastale | A1 | A8 | A9 | altra
  deriving DecidableEq, Repr

def nonDiLusso : CategoriaCatastale → Bool
  | .A1 | .A8 | .A9 => false
  | .altra => true

/-- Cereals of n. 7). -/
inductive CerealeII7
  | frumentoSegala | granturco | riso | risone
  | orzo (destinatoSemina : Bool)
  /-- avena, grano saraceno, miglio, scagliola, sorgo and other minor cereals -/
  | minore (usoZootecnico : Bool)
  deriving DecidableEq, Repr

def cerealeII7Ammesso : CerealeII7 → Bool
  | .orzo s => !s
  | .minore z => z
  | _ => true

/-- Flours of n. 8). -/
inductive FarinaII8
  /-- «farine e semole di frumento, granturco e segala» -/
  | frumentoGranturcoSegala
  | orzo
  /-- avena, rice and other minor cereals -/
  | avenaRisoMinori (usoZootecnico : Bool)
  deriving DecidableEq, Repr

def farinaII8Ammessa : FarinaII8 → Bool
  | .avenaRisoMinori z => z
  | _ => true

/-- Broken or crushed cereals of n. 9). -/
inductive SpezzatoII9
  | frumentoGranturcoSegalaOrzo
  | risoAvenaMinori (usoZootecnico : Bool)
  deriving DecidableEq, Repr

def spezzatoII9Ammesso : SpezzatoII9 → Bool
  | .risoAvenaMinori z => z
  | _ => true

/-- Goods of n. 10), destined to oil extraction. -/
inductive DisoleazioneII10
  | germiMais
  | semiFruttiOleosi (linoORicino frantumati : Bool)
  deriving DecidableEq, Repr

def disoleazioneII10Ammessa : DisoleazioneII10 → Bool
  | .germiMais => true
  | .semiFruttiOleosi l f => !l && !f

/-- Oils of n. 11). -/
inductive OlioII11
  | olioOliva
  /-- vegetable oil destined to human or animal food -/
  | vegetale (greggio destinatoDirettamenteRaffinazioneAlimentare : Bool)
  deriving DecidableEq, Repr

def olioII11Ammesso : OlioII11 → Bool
  | .olioOliva => true
  | .vegetale g r => !g || r

/-- Products of n. 13). -/
inductive ProdottoII13
  | pasteAlimentari | crackersFetteBiscottate
  /-- bread, ship's biscuit and other ordinary bakery products -/
  | panetteriaOrdinaria (aggiuntaZuccheriMieleUovaFormaggio : Bool)
  deriving DecidableEq, Repr

def prodottoII13Ammesso : ProdottoII13 → Bool
  | .panetteriaOrdinaria a => !a
  | _ => true

/-- Publishing products of n. 16). -/
inductive ProdottoEditorialeII16
  /-- «giornali e notiziari quotidiani, dispacci delle agenzie di stampa, libri,
  periodici» (also braille and audio for the blind) -/
  | giornaliLibriPeriodici (pornografico : Bool)
  /-- catalogues: only «di informazione libraria» -/
  | catalogo (informazioneLibraria : Bool)
  | edizioniMusicali
  | carteGeograficheGlobi
  /-- paper for printing them and the acts of the Chambers -/
  | cartaPerStampa
  /-- printed electoral material -/
  | materialeElettorale (commissionatoDaCandidatiListePartitiMovimenti : Bool)
  /-- acts and publications of the Chamber and Senate (n. 27 only) -/
  | attiCamere
  deriving DecidableEq, Repr

def editorialeII16Ammesso : ProdottoEditorialeII16 → Bool
  | .giornaliLibriPeriodici p => !p
  | .catalogo i => i
  | .materialeElettorale c => c
  | .attiCamere => false
  | _ => true

def stampaII27Ammessa : ProdottoEditorialeII16 → Bool
  | .giornaliLibriPeriodici p => !p
  | .catalogo i => i
  | .edizioniMusicali | .carteGeograficheGlobi | .attiCamere => true
  | .cartaPerStampa | .materialeElettorale _ => false

/-- Feedingstuffs of n. 18). -/
inductive MangimeII18
  | sempliceVegetale
  | integratoConCerealiOZucchero
  /-- compound feed: share of cereals of this part, in thousandths -/
  | compostoSemplice (cerealiPerMille : Nat)
  deriving DecidableEq, Repr

def mangimeII18Ammesso : MangimeII18 → Bool
  | .compostoSemplice c => c > 500
  | _ => true

/-- Engine of a vehicle of n. 24). -/
inductive Motore | benzina | diesel | ibridoBenzina | ibridoDiesel | elettrico
  deriving DecidableEq, Repr

/-- «di cilindrata fino a 2.000 centimetri cubici se con motore a benzina o
ibrido, a 2.800 centimetri cubici se con motore diesel o ibrido, e di potenza
non superiore a 150 kW se con motore elettrico». -/
def limitiII24 (m : Motore) (cilindrataCc potenzaKw : Nat) : Bool :=
  match m with
  | .benzina | .ibridoBenzina => cilindrataCc ≤ 2000
  | .diesel | .ibridoDiesel => cilindrataCc ≤ 2800
  | .elettrico => potenzaKw ≤ 150

/-- Goods and services of n. 24). -/
inductive VeicoloII24
  /-- wheelchairs and similar vehicles (8713), stairlifts and similar means -/
  | poltroneServoscala
  /-- motorcycles (art. 53 c. 1 b), c), f) C.d.S.) or cars (art. 54 c. 1 a), c),
  f)) adapted for persons of art. 3 L. 104/1992 with permanently reduced motor
  capacity, sold to them or to the relatives who have them as dependants -/
  | adattatoMotulesi (motore : Motore) (cilindrataCc potenzaKw : Nat)
      (cessionarioDisabileOFamiliareACarico adattamentiInCartaCircolazione : Bool)
  /-- adaptation services by workshops, with accessories, for the same persons -/
  | adattamentoOfficina (perDisabileMotorio : Bool)
  /-- cars sold to the blind and deaf-mute, or to the relatives who have them as
  dependants -/
  | autoNonVedentiSordomuti (motore : Motore) (cilindrataCc potenzaKw : Nat) (cessionarioOFamiliare : Bool)
  deriving DecidableEq, Repr

def veicoloII24Ammesso : VeicoloII24 → Bool
  | .poltroneServoscala => true
  | .adattatoMotulesi m cc kw c a => limitiII24 m cc kw && c && a
  | .adattamentoOfficina d => d
  | .autoNonVedentiSordomuti m cc kw c => limitiII24 m cc kw && c

/-- Broadcasting of n. 28). -/
inductive RadiodiffusioneII28
  | canoneAbbonamento (formaCodificata : Bool)
  /-- services «aventi carattere prevalentemente politico, sindacale, culturale,
  religioso, sportivo, didattico o ricreativo» under art. 19 b), c) L. 103/1975 -/
  | prestazione (formaCodificata carattereQualificato : Bool)
  deriving DecidableEq, Repr

def radiodiffusioneII28Ammessa : RadiodiffusioneII28 → Bool
  | .canoneAbbonamento c => !c
  | .prestazione c q => !c && q

/-- Works contracts of n. 30). -/
inductive AppaltoII30
  /-- construction of buildings of art. 13 L. 408/1949 for builders selling them
  (cooperatives included) or for persons meeting the conditions of n. 19) -/
  | fabbricatoTupini (committenteCostruttoreOCooperativa committenteCondizioniN19 : Bool)
  /-- construction of the rural buildings of n. 20) -/
  | costruzioneRuraleN20
  deriving DecidableEq, Repr

def appaltoII30Ammesso : AppaltoII30 → Bool
  | .fabbricatoTupini c p => c || p
  | .costruzioneRuraleN20 => true


/-- Entries of tabella A, parte II: one constructor per numbered entry. -/
inductive VoceParteII
  /-- @fonte tu_iva tab.A II.1
    «latte fresco, non concentrato ne' zuccherato, destinato al consumo alimentare, confezionato per la vendita al minuto, sottoposto a pastorizzazione o ad altri trattamenti previsti da leggi sanitarie»
    Conditions: retail packaging, pasteurisation or other treatment required by health law. -/
  | n1_latteFresco (confezionatoVenditaMinuto trattamentoSanitario : Bool)
  /-- @fonte tu_iva tab.A II.2
    «burro, formaggi e latticini (v.d. ex 0405 - 0406)» -/
  | n2_burroFormaggiLatticini
  /-- @fonte tu_iva tab.A II.3
    «ortaggi e piante mangerecce, esclusi i tartufi, freschi, refrigerati, presentati immersi in acqua salata, solforata o addizionata di altre sostanze atte ad assicurarne temporaneamente la conservazione, ma non specialmente preparati per il consumo immediato; …» -/
  | n3_ortaggiFreschiOSecchi
  /-- @fonte tu_iva tab.A II.4
    «ortaggi e piante mangerecce, anche cotti, congelati o surgelati (v.d. 0710 - ex 2004)» -/
  | n4_ortaggiCottiCongelati
  /-- @fonte tu_iva tab.A II.5
    «legumi da granella, secchi, sgranati, anche decorticati o spezzati (v.d. 0713)» -/
  | n5_legumiSecchi
  /-- @fonte tu_iva tab.A II.6
    «frutta commestibili, fresche o secche o temporaneamente conservate; frutta, anche cotte, congelate o surgelate senza aggiunta di zuccheri (v.d. da 0801 a 0805 - da 0807 a 0810 - ex 0811 - 0812 - 0813)»
    Cooked or frozen fruit only «senza aggiunta di zuccheri». -/
  | n6_frutta (cottaOCongelata aggiuntaZuccheri : Bool)
  /-- @fonte tu_iva tab.A II.7
    «frumento, compreso quello segalato, segala; granturco; riso; risone; orzo, escluso quello destinato alla semina; avena, grano saraceno, miglio, scagliola, sorgo ed altri cereali minori, destinati ad uso zootecnico (v.d. 1001 - 1002 - ex 1003 - ex 1004 - 1005 …» -/
  | n7_cereali (c : CerealeII7)
  /-- @fonte tu_iva tab.A II.8
    «farine e semole di frumento, granturco e segala; farine di orzo; farine di avena, farine di riso e di altri cereali minori destinate ad uso zootecnico (v.d. ex 1101 - ex 1102 - ex 1103)» -/
  | n8_farine (f : FarinaII8)
  /-- @fonte tu_iva tab.A II.9
    «frumento, granturco, segala e orzo, spezzati o schiacciati; riso, avena ed altri cereali minori, spezzati o schiacciati, destinati ad uso zootecnico (v.d. ex 1006 - ex 1008 - ex 1104)» -/
  | n9_cerealiSpezzati (c : SpezzatoII9)
  /-- @fonte tu_iva tab.A II.10
    «germi di mais destinati alla disoleazione (v.d. ex 1104); semi e frutti oleosi destinati alla disoleazione, esclusi quelli di lino e di ricino e quelli frantumati (v.d. ex 1201 - ex 1202 - ex 1203 - ex 1205 - ex 1206 - ex 1207)» -/
  | n10_perDisoleazione (p : DisoleazioneII10)
  /-- @fonte tu_iva tab.A II.11
    «olio d'oliva, oli vegetali destinati all'alimentazione umana od animale, compresi quelli greggi destinati direttamente alla raffinazione per uso alimentare (v.d. ex 1507 - ex 1508 - 1509 - 1510 - ex 1511 - ex 1512 - ex 1513 - ex 1514 - ex 1515)»
    Read with the «compresi» clause: crude vegetable oils only when «destinati direttamente alla raffinazione per uso alimentare» (other crude edible oils: parte IV n. 50; see AnomalieAllegati). -/
  | n11_oliAlimentari (o : OlioII11)
  /-- @fonte tu_iva tab.A II.12
    «margarina animale o vegetale (v.d. ex 1517)» -/
  | n12_margarina
  /-- @fonte tu_iva tab.A II.13
    «paste alimentari; crackers e fette biscottate; pane, biscotto di mare e altri prodotti della panetteria ordinaria anche contenenti ingredienti e sostanze ammessi dal titolo III della legge 4 luglio 1967, n. 580 , senza aggiunta di zuccheri, miele, uova o …» -/
  | n13_pastePane (p : ProdottoII13)
  /-- @fonte tu_iva tab.A II.14
    «pomidoro pelati e conserve di pomodoro; olive in salamoia (v.d. ex 2002 ex 2005)» -/
  | n14_pomodoriOlive
  /-- @fonte tu_iva tab.A II.15
    «crusche, stacciature ed altri residui della vagliatura, della molitura o di altre lavorazioni dei cereali e dei legumi (v.d. ex 2302)» -/
  | n15_crusche
  /-- @fonte tu_iva tab.A II.16
    «giornali e notiziari quotidiani, dispacci delle agenzie di stampa, libri, periodici, anche in scrittura braille e su supporti audio-magnetici per non vedenti e ipovedenti, ad esclusione dei giornali e periodici pornografici e dei cataloghi diversi da quelli …» -/
  | n16_editoria (p : ProdottoEditorialeII16)
  /-- @fonte tu_iva tab.A II.17
    «fertilizzanti di cui al decreto legislativo 29 aprile 2010, n. 75 ; organismi considerati utili per la lotta biologica in agricoltura» -/
  | n17_fertilizzantiLottaBiologica
  /-- @fonte tu_iva tab.A II.18
    «mangimi semplici di origine vegetale; mangimi integrati contenenti cereali e/o relative farine e/o zucchero; mangimi composti semplici contenenti, in misura superiore al 50 per cento, cereali compresi nella presente parte della tabella» -/
  | n18_mangimi (m : MangimeII18)
  /-- @fonte tu_iva tab.A II.19
    «case di abitazione ad eccezione di quelle di categoria catastale A1, A8 e A9, ancorche' non ultimate, purche' permanga l'originaria destinazione, in presenza delle condizioni di cui alla nota I all'articolo 1 della tariffa, parte I, di cui all'allegato 1 al …»
    Houses other than A1, A8, A9, under the conditions of nota I to art. 1 of the registro tariff, parte I (TU registro, allegato 1); consequences of a false declaration or resale in five years: `recuperoII19`. -/
  | n19_caseAbitazione (cat : CategoriaCatastale) (condizioniNotaI destinazioneOriginaria : Bool)
  /-- @fonte tu_iva tab.A II.20
    «costruzioni rurali destinate ad uso abitativo del proprietario del terreno o di altri addetti alle coltivazioni dello stesso o all'allevamento del bestiame e alle attivita' connesse, cedute da imprese costruttrici, ancorche' non ultimate, purche' permanga …»
    Conditions of art. 9 c. 3 c) and e) D.L. 557/1993 (input). -/
  | n20_costruzioniRurali (cedutaDaImpresaCostruttrice condizioniDL557 destinazioneOriginaria : Bool)
  /-- @fonte tu_iva tab.A II.21
    «beni, escluse le materie prime e semilavorate, forniti per la costruzione, anche in economia, dei fabbricati di cui all' articolo 13 della legge 2 luglio 1949, n. 408 , e successive modificazioni, delle costruzioni rurali di cui al numero 20)» -/
  | n21_beniCostruzioneTupiniRurali (materiaPrimaOSemilavorata : Bool)
  /-- @fonte tu_iva tab.A II.22
    «assegnazioni, anche in godimento, di case di abitazione di cui al numero 19), fatte a soci da cooperative edilizie e loro consorzi»
    Assignments to members of the houses of n. 19), so under the same conditions. -/
  | n22_assegnazioniCooperative (cat : CategoriaCatastale) (condizioniNotaI destinazioneOriginaria : Bool)
  /-- @fonte tu_iva tab.A II.23
    «apparecchi di ortopedia (comprese le cinture medico-chirurgiche); oggetti ed apparecchi per fratture (docce, stecche e simili); oggetti ed apparecchi di protesi dentaria, oculistica ed altre; apparecchi per facilitare l'audizione ai sordi ed altri apparecchi …» -/
  | n23_ortopediaProtesi
  /-- @fonte tu_iva tab.A II.24
    «poltrone e veicoli simili per invalidi anche con motore o altro meccanismo di propulsione (v.d. 8713), intendendosi compresi i servoscala e altri mezzi simili atti al superamento di barriere architettoniche per soggetti con ridotte o impedite capacita' …»
    Cylinder and power limits read as applying to both motorcycles and cars; four-year rule and its exception in `quadriennioII24`; lapse in `differenzaDecadenzaII24`.
    @parziale the criteria of the third and fourth periods are by ministerial decree (art. 35 c. 5); the cylinder limits are read as applying also to the motoveicoli -/
  | n24_veicoliDisabili (v : VeicoloII24)
  /-- @fonte tu_iva tab.A II.25
    «gas per uso terapeutico; reni artificiali» -/
  | n25_gasTerapeuticoReni
  /-- @fonte tu_iva tab.A II.26
    «parti, pezzi staccati ed accessori esclusivamente destinati ai beni indicati ai precedenti numeri 23), 24) e 25)» -/
  | n26_partiAccessoriN23N25 (esclusivamenteDestinati : Bool)
  /-- @fonte tu_iva tab.A II.27
    «prestazioni relative alla composizione, montaggio, duplicazione, legatoria e stampa, anche in scrittura braille e su supporti audio-magnetici per non vedenti e ipovedenti, dei giornali e notiziari quotidiani, libri, periodici, ad esclusione dei giornali e …»
    Same products as n. 16) save electoral material and paper. -/
  | n27_prestazioniStampa (p : ProdottoEditorialeII16)
  /-- @fonte tu_iva tab.A II.28
    «canoni di abbonamento alle radiodiffusioni circolari con esclusione di quelle trasmesse in forma codificata ***; prestazioni di servizi delle radiodiffusioni con esclusione di quelle trasmesse in forma codificata aventi carattere prevalentemente politico, …» -/
  | n28_radiodiffusioni (r : RadiodiffusioneII28)
  /-- @fonte tu_iva tab.A II.29
    «somministrazioni di alimenti e bevande effettuate nelle mense aziendali ed interaziendali, nelle mense delle scuole di ogni ordine e grado, nonche' nelle mense per indigenti anche se le somministrazioni sono eseguite sulla base di contratti di appalto o di …» -/
  | n29_menseAziendaliScolasticheIndigenti
  /-- @fonte tu_iva tab.A II.30
    «prestazioni di servizi dipendenti da contratti di appalto relativi alla costruzione dei fabbricati di cui all' articolo 13 della legge 2 luglio 1949, n. 408 , e successive modificazioni effettuate nei confronti di soggetti che svolgono l'attivita' di …» -/
  | n30_appaltiTupiniRurali (o : AppaltoII30)
  /-- @fonte tu_iva tab.A II.31
    «prestazioni di servizi dipendenti da contratti di appalto aventi ad oggetto la realizzazione delle opere direttamente finalizzate al superamento o alla eliminazione delle barriere architettoniche» -/
  | n31_appaltiBarriereArchitettoniche
  /-- @fonte tu_iva tab.A II.32
    «protesi e ausili inerenti a menomazioni di tipo funzionale permanenti» -/
  | n32_protesiAusili
  /-- @fonte tu_iva tab.A II.33
    «sussidi tecnici ed informatici rivolti a facilitare l'autosufficienza e l'integrazione delle persone con disabilita' di cui all' articolo 3 della legge 5 febbraio 1992, n. 104»
    Art. 35 c. 3: the conditions and modalities are set by ministerial decree (wired in `AliquoteTabelle`). -/
  | n33_sussidiTecniciInformatici
  /-- @fonte tu_iva tab.A II.34
    «materiale tipografico, inclusi carta e inchiostri in esso impiegati, per l'acquisto di spazi d'affissione, di comunicazione politica radiotelevisiva, di messaggi politici ed elettorali su quotidiani, periodici e siti web, per l'affitto dei locali e per gli …»
    «nei novanta giorni precedenti le elezioni» (national, European, and local in the areas concerned). -/
  | n34_materialeElettorale (giorniAlleElezioni : Nat) (commissionatoDaPartitiListeCandidati : Bool)
  deriving DecidableEq, Repr

/-- Customs headings («v.d.») cited by each entry of parte II; `ex` marks a
partial heading. -/
def vociDoganaliII : VoceParteII → List VoceDoganale
  | .n1_latteFresco .. => []
  | .n2_burroFormaggiLatticini => [⟨405, true⟩, ⟨406, false⟩]
  | .n3_ortaggiFreschiOSecchi => [⟨701, false⟩, ⟨702, false⟩, ⟨703, false⟩, ⟨704, false⟩, ⟨705, false⟩, ⟨706, false⟩, ⟨707, false⟩, ⟨708, false⟩, ⟨709, true⟩, ⟨711, true⟩, ⟨712, true⟩]
  | .n4_ortaggiCottiCongelati => [⟨710, false⟩, ⟨2004, true⟩]
  | .n5_legumiSecchi => [⟨713, false⟩]
  | .n6_frutta .. => [⟨801, false⟩, ⟨802, false⟩, ⟨803, false⟩, ⟨804, false⟩, ⟨805, false⟩, ⟨807, false⟩, ⟨808, false⟩, ⟨809, false⟩, ⟨810, false⟩, ⟨811, true⟩, ⟨812, false⟩, ⟨813, false⟩]
  | .n7_cereali .. => [⟨1001, false⟩, ⟨1002, false⟩, ⟨1003, true⟩, ⟨1004, true⟩, ⟨1005, false⟩, ⟨1006, true⟩, ⟨1007, true⟩, ⟨1008, true⟩]
  | .n8_farine .. => [⟨1101, true⟩, ⟨1102, true⟩, ⟨1103, true⟩]
  | .n9_cerealiSpezzati .. => [⟨1006, true⟩, ⟨1008, true⟩, ⟨1104, true⟩]
  | .n10_perDisoleazione .. => [⟨1104, true⟩, ⟨1201, true⟩, ⟨1202, true⟩, ⟨1203, true⟩, ⟨1205, true⟩, ⟨1206, true⟩, ⟨1207, true⟩]
  | .n11_oliAlimentari .. => [⟨1507, true⟩, ⟨1508, true⟩, ⟨1509, false⟩, ⟨1510, false⟩, ⟨1511, true⟩, ⟨1512, true⟩, ⟨1513, true⟩, ⟨1514, true⟩, ⟨1515, true⟩]
  | .n12_margarina => [⟨1517, true⟩]
  | .n13_pastePane .. => []
  | .n14_pomodoriOlive => [⟨2002, true⟩, ⟨2005, true⟩]
  | .n15_crusche => [⟨2302, true⟩]
  | .n16_editoria .. => []
  | .n17_fertilizzantiLottaBiologica => []
  | .n18_mangimi .. => []
  | .n19_caseAbitazione .. => []
  | .n20_costruzioniRurali .. => []
  | .n21_beniCostruzioneTupiniRurali .. => []
  | .n22_assegnazioniCooperative .. => []
  | .n23_ortopediaProtesi => [⟨9021, false⟩]
  | .n24_veicoliDisabili .. => [⟨8713, false⟩]
  | .n25_gasTerapeuticoReni => []
  | .n26_partiAccessoriN23N25 .. => []
  | .n27_prestazioniStampa .. => []
  | .n28_radiodiffusioni .. => []
  | .n29_menseAziendaliScolasticheIndigenti => []
  | .n30_appaltiTupiniRurali .. => []
  | .n31_appaltiBarriereArchitettoniche => []
  | .n32_protesiAusili => []
  | .n33_sussidiTecniciInformatici => []
  | .n34_materialeElettorale .. => []

/-- Rate of an entry of parte II: 4 %, if the entry's conditions hold
(art. 34 c. 2). -/
def aliquotaParteII : VoceParteII → Option Int
  | .n1_latteFresco confezionatoVenditaMinuto trattamentoSanitario => if confezionatoVenditaMinuto && trattamentoSanitario then some 4 else none
  | .n2_burroFormaggiLatticini => some 4
  | .n3_ortaggiFreschiOSecchi => some 4
  | .n4_ortaggiCottiCongelati => some 4
  | .n5_legumiSecchi => some 4
  | .n6_frutta cottaOCongelata aggiuntaZuccheri => if !(cottaOCongelata && aggiuntaZuccheri) then some 4 else none
  | .n7_cereali c => if cerealeII7Ammesso c then some 4 else none
  | .n8_farine f => if farinaII8Ammessa f then some 4 else none
  | .n9_cerealiSpezzati c => if spezzatoII9Ammesso c then some 4 else none
  | .n10_perDisoleazione p => if disoleazioneII10Ammessa p then some 4 else none
  | .n11_oliAlimentari o => if olioII11Ammesso o then some 4 else none
  | .n12_margarina => some 4
  | .n13_pastePane p => if prodottoII13Ammesso p then some 4 else none
  | .n14_pomodoriOlive => some 4
  | .n15_crusche => some 4
  | .n16_editoria p => if editorialeII16Ammesso p then some 4 else none
  | .n17_fertilizzantiLottaBiologica => some 4
  | .n18_mangimi m => if mangimeII18Ammesso m then some 4 else none
  | .n19_caseAbitazione cat condizioniNotaI destinazioneOriginaria => if nonDiLusso cat && condizioniNotaI && destinazioneOriginaria then some 4 else none
  | .n20_costruzioniRurali cedutaDaImpresaCostruttrice condizioniDL557 destinazioneOriginaria => if cedutaDaImpresaCostruttrice && condizioniDL557 && destinazioneOriginaria then some 4 else none
  | .n21_beniCostruzioneTupiniRurali materiaPrimaOSemilavorata => if !materiaPrimaOSemilavorata then some 4 else none
  | .n22_assegnazioniCooperative cat condizioniNotaI destinazioneOriginaria => if nonDiLusso cat && condizioniNotaI && destinazioneOriginaria then some 4 else none
  | .n23_ortopediaProtesi => some 4
  | .n24_veicoliDisabili v => if veicoloII24Ammesso v then some 4 else none
  | .n25_gasTerapeuticoReni => some 4
  | .n26_partiAccessoriN23N25 esclusivamenteDestinati => if esclusivamenteDestinati then some 4 else none
  | .n27_prestazioniStampa p => if stampaII27Ammessa p then some 4 else none
  | .n28_radiodiffusioni r => if radiodiffusioneII28Ammessa r then some 4 else none
  | .n29_menseAziendaliScolasticheIndigenti => some 4
  | .n30_appaltiTupiniRurali o => if appaltoII30Ammesso o then some 4 else none
  | .n31_appaltiBarriereArchitettoniche => some 4
  | .n32_protesiAusili => some 4
  | .n33_sussidiTecniciInformatici => some 4
  | .n34_materialeElettorale giorniAlleElezioni commissionatoDaPartitiListeCandidati => if giorniAlleElezioni ≤ 90 && commissionatoDaPartitiListeCandidati then some 4 else none

/-- @fonte tu_iva tab.A II.19
«In caso di dichiarazione mendace nell'atto di acquisto, ovvero di rivendita nel
quinquennio dalla data dell'atto, si applicano le disposizioni indicate nella
predetta nota»: by nota I c. 4 of the registro tariff, the office recovers from
the buyer the difference between the tax at the rate applicable without the
relief and the tax at the reduced rate, unless within one year the buyer buys
another dwelling as main residence. Returns the difference to recover (the
penalty of art. 44-bis TU sanzioni and interest are outside this table). -/
def recuperoII19 (imponibile : Euro) (aliquotaSenzaAgevolazione : Int)
    (dichiarazioneMendace rivenditaQuinquennio riacquistoEntroAnno : Bool) : Euro :=
  if (dichiarazioneMendace || (rivenditaQuinquennio && !riacquistoEntroAnno)) then
    pct imponibile aliquotaSenzaAgevolazione 100 - pct imponibile 4 100
  else 0

/-- @fonte tu_iva tab.A II.24
«L'aliquota di cui al presente numero si applica anche agli acquisti e alle
importazioni successivi di un veicolo del medesimo tipo ... a condizione che
siano trascorsi almeno quattro anni ... La condizione non opera nel caso in cui
dal Pubblico registro automobilistico risulti che il veicolo ... e' stato
cancellato». `anniDaPrecedente = none`: no previous reduced-rate purchase of a
vehicle of the same type.
@parziale criteria, modalities and procedures of the third and fourth periods are by ministerial decree (art. 35 c. 5) -/
def quadriennioII24 (anniDaPrecedente : Option Nat) (precedenteCancellatoPRA : Bool) : Bool :=
  match anniDaPrecedente with
  | none => true
  | some n => n ≥ 4 || precedenteCancellatoPRA

/-- @fonte tu_iva tab.A II.24
«Il beneficio della riduzione dell'aliquota decade qualora l'invalido non abbia
conseguito la patente di guida delle categorie A, B o C speciali, entro un anno
dalla data dell'acquisto del veicolo. Entro i successivi tre mesi l'invalido
provvede al versamento della differenza». Returns the difference due (tax at the
rate in force for the vehicle minus the tax paid at 4 %).
@parziale criteria, modalities and procedures of the third and fourth periods are by ministerial decree (art. 35 c. 5) -/
def differenzaDecadenzaII24 (imponibile : Euro) (aliquotaInVigore : Int) (patenteEntroAnno : Bool) : Euro :=
  if patenteEntroAnno then 0 else pct imponibile aliquotaInVigore 100 - pct imponibile 4 100

/-- @fonte tu_iva tab.A II.28.nota
«(***) L'imposta con l'aliquota ridotta si applica esclusivamente per i canoni di
abbonamento alle radiodiffusioni circolari e sulla base imponibile costituita
dalla quota spettante ... all'ente concessionario del servizio; si applicano le
disposizioni di cui agli articoli 81 e 87.» Returns the tax on a licence fee:
4 % of the concessionaire's share only. The collection rules (titolo VI TU
tributi erariali minori; sanctions and enforced recovery in the TU sanzioni and
TU versamenti) are cross-references. -/
def impostaCanoneRadiodiffusione (quotaEnteConcessionario : Euro) : Euro :=
  pct quotaEnteConcessionario 4 100

/-- No invoice is mandatory and takings are recorded in the art. 87 register:
which articles the note (***) makes applicable to the licence fees. -/
def articoliApplicabiliCanone : List Nat := [81, 87]

theorem parteII_latte : aliquotaParteII (.n1_latteFresco true true) = some 4 ∧
    aliquotaParteII (.n1_latteFresco true false) = none := by decide
theorem parteII_pane_zucchero :
    aliquotaParteII (.n13_pastePane (.panetteriaOrdinaria true)) = none ∧
    aliquotaParteII (.n13_pastePane .pasteAlimentari) = some 4 := by decide
theorem parteII_prima_casa :
    aliquotaParteII (.n19_caseAbitazione .altra true true) = some 4 ∧
    aliquotaParteII (.n19_caseAbitazione .A8 true true) = none := by decide
theorem parteII_auto_diesel :
    aliquotaParteII (.n24_veicoliDisabili (.adattatoMotulesi .diesel 2800 0 true true)) = some 4 ∧
    aliquotaParteII (.n24_veicoliDisabili (.adattatoMotulesi .benzina 2800 0 true true)) = none := by decide
theorem parteII_elezioni :
    aliquotaParteII (.n34_materialeElettorale 90 true) = some 4 ∧
    aliquotaParteII (.n34_materialeElettorale 91 true) = none := by decide
theorem parteII_mangimi : aliquotaParteII (.n18_mangimi (.compostoSemplice 500)) = none ∧
    aliquotaParteII (.n18_mangimi (.compostoSemplice 501)) = some 4 := by decide
theorem parteII_recupero : recuperoII19 100000 10 false true false = 6000 ∧
    recuperoII19 100000 10 false true true = 0 := by decide
theorem parteII_quadriennio : quadriennioII24 (some 3) false = false ∧ quadriennioII24 (some 3) true = true := by decide

end LeanLeggi.Codice.Iva.Allegati
