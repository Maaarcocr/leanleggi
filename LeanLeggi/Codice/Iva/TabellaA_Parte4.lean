import LeanLeggi.Codice.Iva.TabellaA_Parte3
/-!
# TU IVA (D.Lgs. 10/2026), Tabella A, parte IV — beni e servizi al 10 per cento

N. 114) and n. 115) are printed on one line in the source; they are two
entries.
-/
namespace LeanLeggi.Codice.Iva.Allegati
open LeanLeggi.Codice

/-- Fish products of n. 11). -/
inductive ItticoIV11
  /-- fish, fresh, chilled, frozen, salted, dried or smoked -/
  | pesce
  /-- crustaceans and molluscs, fresh, frozen, dried, salted -/
  | crostaceiMolluschi (asticiAragosteOstriche : Bool)
  /-- unshelled crustaceans simply cooked in water or steam -/
  | crostaceiCotti (asticiAragoste : Bool)
  deriving DecidableEq, Repr

def itticoIV11Ammesso : ItticoIV11 → Bool
  | .pesce => true
  | .crostaceiMolluschi e => !e
  | .crostaceiCotti e => !e

/-- Food preparations of n. 78). -/
inductive PreparazioneIV78
  | preparazione
  /-- syrups: excluded, save food supplements of D.Lgs. 169/2004 classifiable in
  heading 2106 -/
  | sciroppo (integratoreDLgs169Voce2106 : Bool)
  deriving DecidableEq, Repr

def preparazioneIV78Ammessa : PreparazioneIV78 → Bool
  | .preparazione => true
  | .sciroppo i => i

/-- Energy of n. 90). -/
inductive EnergiaIV90
  | elettricaUsoDomestico
  /-- electricity and gas for extractive, agricultural and manufacturing firms,
  printing and publishing included -/
  | elettricaGasImpreseEstrattiveAgricoleManifatturiere
  /-- electricity for irrigation, lifting and drainage plants of reclamation
  consortia -/
  | elettricaConsorziBonifica
  /-- electricity supplied to wholesale customers (art. 2 c. 4 D.Lgs. 79/1999) -/
  | elettricaClientiGrossisti
  /-- gas, methane, LPG fed into distribution networks or for firms producing
  electricity -/
  | gasRetiDistribuzioneOProduzioneElettrica
  deriving DecidableEq, Repr

/-- Mineral oils of n. 91). -/
inductive OlioMineraleIV91
  /-- crude mineral oils, fuel oils, aromatic extracts to generate electricity,
  installed power in watts -/
  | perEnergiaElettrica (potenzaInstallataW : Nat)
  /-- crude mineral oils and fuel oils burnt directly in boilers and furnaces,
  except fluid heating fuel oils -/
  | perCaldaieForni (fluidoPerRiscaldamento : Bool)
  /-- filter earths from lubricant processing, petroleum content in thousandths
  by weight, burnt in boilers and furnaces -/
  | terreDaFiltro (prodottiPetroliciPerMille : Nat)
  /-- fuel oils for motive power with fixed engines in industrial plants, labs,
  building sites -/
  | forzaMotriceMotoriFissi
  /-- fuel oils, other than special ones, to be turned into town gas -/
  | perGasRetiCittadine (speciale : Bool)
  /-- unrefined mineral oils to be turned into town gas: flash point (closed cup)
  and distillation shares, in tenths -/
  | nonRaffinatiPerGas (infiammabilitaDecimiC distillato225DecimiPct distillato300DecimiPct : Nat)
  deriving DecidableEq, Repr

def olioMineraleIV91Ammesso : OlioMineraleIV91 → Bool
  | .perEnergiaElettrica w => w ≥ 1000
  | .perCaldaieForni f => !f
  | .terreDaFiltro p => p ≤ 450
  | .forzaMotriceMotoriFissi => true
  | .perGasRetiCittadine s => !s
  | .nonRaffinatiPerGas i d225 d300 => i < 550 && d225 < 950 && d300 ≥ 900

/-- Lodging and hospital services of n. 101). -/
inductive AlloggioIV101
  /-- services to guests of the accommodation of all. 1 D.Lgs. 79/2011 -/
  | clientiStruttureRicettive
  /-- hospitalisation and care, extra comfort included, not exempt under art. 37
  c. 1 t), u) -/
  | ricoveroCura (esenteArt37tu : Bool)
  /-- lodging of companions of patients, by art. 37 c. 1 u) bodies or
  non-accredited clinics -/
  | alloggioAccompagnatori (presso37uOCasaNonConvenzionata : Bool)
  /-- extra hotel comfort to patients of art. 37 c. 1 u) bodies -/
  | maggiorComfort
  deriving DecidableEq, Repr

def alloggioIV101Ammesso : AlloggioIV101 → Bool
  | .ricoveroCura e => !e
  | .alloggioAccompagnatori p => p
  | _ => true

/-- District heating of n. 103). -/
inductive TeleriscaldamentoIV103
  /-- services and supplies of equipment and materials -/
  | serviziApparecchiature
  /-- supply of the energy itself -/
  | energia (fonteRinnovabileOCogenerazioneAltoRendimento : Bool)
  deriving DecidableEq, Repr

def teleriscaldamentoIV103Ammesso : TeleriscaldamentoIV103 → Bool
  | .serviziApparecchiature => true
  | .energia r => r

/-- Gas of n. 107). -/
inductive GasIV107
  /-- methane burnt for domestic use: the cubic metre's rank in the annual supply
  of the contract (art. 36: per contract) -/
  | metanoDomestico (mcProgressivoAnnuo : Nat)
  /-- LPG through distribution networks for cooking and hot water -/
  | gplReti (cotturaOAcquaCalda : Bool)
  /-- LPG in cylinders, weight in kg -/
  | gplBombole (kg : Nat)
  deriving DecidableEq, Repr

def gasIV107Ammesso : GasIV107 → Bool
  | .metanoDomestico mc => mc ≤ 480
  | .gplReti c => c
  | .gplBombole kg => 10 ≤ kg && kg ≤ 20

/-- Letters of art. 3 c. 1 D.P.R. 380/2001 (building works): a) ordinary and b)
extraordinary maintenance, c) restoration, d) renovation, e) new construction,
f) urban renovation. -/
inductive LetteraArt3DPR380 | a | b | c | d | e | f
  deriving DecidableEq, Repr

/-- «interventi di recupero di cui all'articolo 3, comma 1 ... esclusi quelli di
cui alle lettere a), b) ed e)». -/
def recuperoAmmesso (l : LetteraArt3DPR380) : Bool := !(l ∈ [.a, .b, .e])

/-- Dwellings and buildings of n. 114). -/
inductive ImmobileIV114
  /-- houses (also assigned by cooperatives), not A1, A8, A9, without the
  conditions of parte II n. 19) -/
  | casa (cat : CategoriaCatastale) (condizioniII19 destinazioneOriginaria : Bool)
  /-- other buildings of art. 13 L. 408/1949, sold by the builders -/
  | fabbricatoTupini (cedutoDaImpresaCostruttrice destinazioneOriginaria : Bool)
  deriving DecidableEq, Repr

def immobileIV114Ammesso : ImmobileIV114 → Bool
  | .casa c n d => nonDiLusso c && !n && d
  | .fabbricatoTupini i d => i && d

/-- Works contracts of n. 117). -/
inductive AppaltoIV117
  /-- construction of the «case di abitazione di cui al numero 114)»: houses
  other than A1, A8, A9 -/
  | costruzioneCaseN114 (cat : CategoriaCatastale)
  | recupero (l : LetteraArt3DPR380)
  deriving DecidableEq, Repr

def appaltoIV117Ammesso : AppaltoIV117 → Bool
  | .costruzioneCaseN114 cat => nonDiLusso cat
  | .recupero l => recuperoAmmesso l

/-- Leases of n. 120). -/
inductive LocazioneIV120
  /-- by the firm that built the dwellings -/
  | impresaCostruttrice
  /-- by a firm that carried out the works of art. 3 c. 1 c), d), f) -/
  | impresaInterventi (l : LetteraArt3DPR380)
  /-- dwellings for social housing (D.M. 22 April 2008) -/
  | alloggiSociali
  deriving DecidableEq, Repr

def locazioneIV120Ammessa : LocazioneIV120 → Bool
  | .impresaInterventi l => l ∈ [.c, .d, .f]
  | _ => true


/-- Entries of tabella A, parte IV: one constructor per numbered entry. -/
inductive VoceParteIV
  /-- @fonte tu_iva tab.A IV.1
    «Cavalli, asini, muli e bardotti, vivi, destinati ad essere utilizzati nella preparazione di prodotti alimentari» -/
  | n1_cavalliPerAlimentazione
  /-- @fonte tu_iva tab.A IV.2
    «animali vivi della specie bovina, compresi gli animali del genere bufalo, suina, ovina e caprina (v. d. 0102, 0103; 0104)» -/
  | n2_boviniSuiniOviniCaprini
  /-- @fonte tu_iva tab.A IV.3
    «carni e parti commestibili degli animali della specie equina, asinina, mulesca, bovina (compreso il genere bufalo), suina, ovina e caprina, fresche, refrigerate, congelate o surgelate, salate o in salamoia, secche o affumicate (v. d. ex 0201 - 0202 - 0203 - …» -/
  | n3_carniEquineBovineSuine
  /-- @fonte tu_iva tab.A IV.4
    «frattaglie commestibili degli animali della specie equina, asinina, mulesca, bovina (compreso il genere bufalo), suina, ovina e caprina, fresche, refrigerate, congelate o surgelate, salate o in salamoia, secche o affumicate (v. d. 0206 - ex 0210)» -/
  | n4_frattaglieEquineBovineSuine
  /-- @fonte tu_iva tab.A IV.5
    «volatili da cortile vivi; volatili da cortile morti commestibili, freschi, refrigerati, congelati o surgelati (v. d. 0105 - ex 0207)» -/
  | n5_volatiliCortile
  /-- @fonte tu_iva tab.A IV.6
    «carni, frattaglie e parti di animali di cui al numero 5, fresche, refrigerate, salate o in salamoia, secche o affumicate, congelate o surgelate (v. d. ex 0207 - ex 0210)» -/
  | n6_carniVolatili
  /-- @fonte tu_iva tab.A IV.7
    «conigli domestici, piccioni, lepri, pernici, fagiani, rane ed altri animali vivi destinati all'alimentazione umana; loro carni, parti e frattaglie, fresche, refrigerate, salate o in salamoia, secche o affumicate; api e bachi da seta (v.d. ex 0106 - ex 0208 - …» -/
  | n7_conigliAltriAnimaliViviCarni
  /-- @fonte tu_iva tab.A IV.8
    «carni, frattaglie e parti commestibili, congelate o surgelate di conigli domestici, piccioni, lepri, pernici e fagiani (v. d. ex 0208)» -/
  | n8_carniConigliCongelate
  /-- @fonte tu_iva tab.A IV.9
    «grasso di volatili non pressato ne' fuso, fresco, refrigerato, salato o in salamoia, secco, affumicato, congelato o surgelato (v. d. ex 0209 - ex 1501)» -/
  | n9_grassoVolatili
  /-- @fonte tu_iva tab.A IV.10
    «lardo, compreso il grasso di maiale non pressato ne' fuso, fresco, refrigerato, congelato o surgelato, salato o in salamoia, secco o affumicato (v. d. ex 0209)» -/
  | n10_lardo
  /-- @fonte tu_iva tab.A IV.11
    «pesci freschi (vivi o morti), refrigerati, congelati o surgelati, destinati all'alimentazione; semplicemente salati o in salamoia, secchi o affumicati (v.d. ex 0301 - 0302 - ex 0303 - ex 0304 - ex 0305 - ex 0306 - ex 0307). Crostacei e molluschi compresi i …» -/
  | n11_pesciCrostaceiMolluschi (p : ItticoIV11)
  /-- @fonte tu_iva tab.A IV.12
    «yogurt, kephir, latte fresco, latte cagliato, siero di latte, latticello (o latte battuto) e altri tipi di latte fermentati o acidificati (v. d. ex 0401 - 0403)» -/
  | n12_yogurtLatteFresco
  /-- @fonte tu_iva tab.A IV.13
    «latte conservato, concentrato o zuccherato (v. d. ex 0401 ex 0402)» -/
  | n13_latteConservato
  /-- @fonte tu_iva tab.A IV.14
    «crema di latte fresca, conservata, concentrata o non, zuccherata o non (v. d. ex 0401 - ex 0402)» -/
  | n14_cremaLatte
  /-- @fonte tu_iva tab.A IV.15
    «uova di volatili in guscio, fresche o conservate (v. d. ex 0405 ex 0407)» -/
  | n15_uovaInGuscio
  /-- @fonte tu_iva tab.A IV.16
    «uova di volatili e giallo di uova, essiccati o altrimenti conservati, zuccherati o non, destinati ad uso alimentare (v. d. ex 0408)» -/
  | n16_uovaEssiccate
  /-- @fonte tu_iva tab.A IV.17
    «miele naturale (v. d. 0409)» -/
  | n17_mieleNaturale
  /-- @fonte tu_iva tab.A IV.18
    «budella, vesciche e stomachi di animali, interi o in pezzi, esclusi quelli di pesci, destinati all'alimentazione umana od animale (v. d. ex 0504)» -/
  | n18_budellaVesciche
  /-- @fonte tu_iva tab.A IV.19
    «ossa gregge, sgrassate o semplicemente preparate, acidulate o degelatinate, loro polveri e cascami, destinati all'alimentazione degli animali (v. d. ex 0506)» -/
  | n19_ossaAlimentazioneAnimali
  /-- @fonte tu_iva tab.A IV.20
    «prodotti di origine animale, non nominati ne' compresi altrove, esclusi tendini, nervi, ritagli ed altri simili cascami di pelli non conciate (v. d. ex 0511)» -/
  | n20_prodottiOrigineAnimale
  /-- @fonte tu_iva tab.A IV.21
    «bulbi, tuberi, radici tuberose, zampe e rizomi, allo stato di riposo vegetativo, in vegetazione o fioriti, altre piante e radici vive, comprese le talee e le marze, fiori e boccioli di fiori recisi, per mazzi o per ornamenti, freschi, fogliami, foglie, rami …» -/
  | n21_pianteFiori
  /-- @fonte tu_iva tab.A IV.22
    «tartufi congelati, essiccati o preservati immersi in acqua salata, solforata o addizionata di altre sostanze atte ad assicurare temporaneamente la conservazione, ma non preparati per il consumo immediato» -/
  | n22_tartufiConservati
  /-- @fonte tu_iva tab.A IV.23
    «ortaggi e piante mangerecce macinati o polverizzati, ma non altrimenti preparati; radici di manioca, d'arrow-root e di salep, topinambur, patate dolci ed altre simili radici e tuberi ad alto tenore di amido o di inulina, anche secchi o tagliati in pezzi; …» -/
  | n23_ortaggiMacinatiManioca
  /-- @fonte tu_iva tab.A IV.24
    «uva da vino (v. d. ex 0806)» -/
  | n24_uvaDaVino
  /-- @fonte tu_iva tab.A IV.25
    «scorze di agrumi e di meloni, fresche, escluse quelle congelate, presentate immerse nell'acqua salata, solforata o addizionata di altre sostanze atte ad assicurarne temporaneamente la conservazione, oppure secche (v. d. ex 0814)» -/
  | n25_scorzeAgrumiMeloni (congelate : Bool)
  /-- @fonte tu_iva tab.A IV.26
    «te', mate (v.d. 0902 - 0903)» -/
  | n26_teMate
  /-- @fonte tu_iva tab.A IV.27
    «spezie (v. d. da 0904 a 0910)» -/
  | n27_spezie
  /-- @fonte tu_iva tab.A IV.28
    «orzo destinato alla semina; avena, grano saraceno, miglio, scagliola, sorgo ed altri cereali minori, destinati ad usi diversi da quello zootecnico (v.d. ex 1003 - ex 1004 - ex 1007 - ex 1008)» -/
  | n28_orzoSeminaCerealiMinoriNonZootecnici
  /-- @fonte tu_iva tab.A IV.29
    «farine di avena e di altri cereali minori destinate ad usi diversi da quello zootecnico (v. d. ex 1102)» -/
  | n29_farineCerealiMinoriNonZootecniche
  /-- @fonte tu_iva tab.A IV.30
    «semole e semolini di orzo, avena e di altri cereali minori; cereali mondati, perlati, in fiocchi; germi di cereali anche sfarinati (v.d. ex 1103 - ex 1104)» -/
  | n30_semoleCerealiMondatiGermi
  /-- @fonte tu_iva tab.A IV.31
    «riso, avena, altri cereali minori, spezzati o schiacciati, destinati ad usi diversi da quello zootecnico (v.d. ex 10.06 - ex 1104)» -/
  | n31_cerealiSpezzatiNonZootecnici
  /-- @fonte tu_iva tab.A IV.32
    «farine dei legumi da granella secchi compresi nella v.d. 0713 o della frutta comprese nel capitolo 8 della Tariffa Doganale; farine e semolini di sago e di radici e tuberi compresi nella v. d. 0714; farina, semolino e fiocchi di patate (v. d. - ex 11.05 - …» -/
  | n32_farineLegumiFruttaPatate
  /-- @fonte tu_iva tab.A IV.33
    «malto, anche torrefatto (v. d. 1107)» -/
  | n33_malto
  /-- @fonte tu_iva tab.A IV.34
    «amidi e fecole; inulina (v. d. 1108)» -/
  | n34_amidiFecoleInulina
  /-- @fonte tu_iva tab.A IV.35
    «glutine e farina di glutine, anche torrefatti (v. d. 1109 - ex 2303)» -/
  | n35_glutine
  /-- @fonte tu_iva tab.A IV.36
    «semi di lino e di ricino; altri semi e frutti oleosi non destinati alla disoleazione, esclusi quelli frantumati (v. d. 1204 - ex 1205 - ex 1206 - ex 1207)» -/
  | n36_semiLinoRicinoOleosiNonDisoleazione
  /-- @fonte tu_iva tab.A IV.37
    «farine di semi e di frutti oleosi, non disoleate, esclusa la farina di senapa (v. d. ex 1208)» -/
  | n37_farineSemiOleosi (senapa : Bool)
  /-- @fonte tu_iva tab.A IV.38
    «semi, spore e frutti da sementa (v. d. 1209)» -/
  | n38_semiSporeSementa
  /-- @fonte tu_iva tab.A IV.39
    «barbabietole da zucchero, anche tagliate in fettucce, fresche o disseccate (v. d. ex 1212)» -/
  | n39_barbabietoleZucchero
  /-- @fonte tu_iva tab.A IV.40
    «coni di luppolo (v. d. ex 1210)» -/
  | n40_coniLuppolo
  /-- @fonte tu_iva tab.A IV.41
    «radici di cicoria, fresche o disseccate, anche tagliate, non torrefatte; carrube fresche o secche; noccioli di frutta e prodotti vegetali impiegati principalmente nell'alimentazione umana, non nominati ne' compresi altrove (v. d. ex 1212)» -/
  | n41_cicoriaCarrubeNoccioli
  /-- @fonte tu_iva tab.A IV.42
    «paglia e lolla di cereali, gregge, anche trinciate (v. d. ex 1213)» -/
  | n42_pagliaLolla
  /-- @fonte tu_iva tab.A IV.43
    «barbabietole da foraggio, navoni-rutabaga, radici da foraggio; fieno, erba medica, lupinella, trifoglio, cavoli da foraggio, lupino, veccia ed altri simili prodotti da foraggio (v. d. 1214)» -/
  | n43_foraggi
  /-- @fonte tu_iva tab.A IV.44
    «succhi ed estratti vegetali di luppolo; manna (v. d. ex 1302)» -/
  | n44_succhiLuppoloManna
  /-- @fonte tu_iva tab.A IV.45
    «alghe (v. d. ex 1212)» -/
  | n45_alghe
  /-- @fonte tu_iva tab.A IV.46
    «strutto ed altri grassi di maiale pressati o fusi, grasso di oca e di altri volatili, pressato o fuso (v. d. ex 1501)» -/
  | n46_struttoGrassiMaialeVolatili
  /-- @fonte tu_iva tab.A IV.47
    «sevi (delle specie bovina, ovina e caprina), greggi o fusi, compresi i sevi detti «primo sugo», destinati all'alimentazione umana od animale (v. d. ex 1502)» -/
  | n47_sevi
  /-- @fonte tu_iva tab.A IV.48
    «stearina solare, oleostearina, olio di strutto e oleomargarina non emulsionata, non mescolati ne' altrimenti preparati, destinati all'alimentazione umana od animale (v. d. ex 1503)» -/
  | n48_stearinaOleomargarina
  /-- @fonte tu_iva tab.A IV.49
    «grassi ed oli di pesci e di mammiferi marini, anche raffinati, destinati all'alimentazione umana od animale (v. d. ex 1504)» -/
  | n49_grassiOliPesciMammiferiMarini
  /-- @fonte tu_iva tab.A IV.50
    «altri grassi ed oli animali destinati alla nutrizione degli animali; oli vegetali greggi destinati all'alimentazione umana od animale (v. d. ex 1506 - da ex 1507 a ex 1518)» -/
  | n50_grassiAnimaliOliVegetaliGreggi
  /-- @fonte tu_iva tab.A IV.51
    «oli e grassi animali o vegetali parzialmente o totalmente idrogenati e oli e grassi animali o vegetali solidificati o induriti mediante qualsiasi altro processo, anche raffinati, ma non preparati, destinati all'alimentazione umana od animale (v. d. ex 1516)» -/
  | n51_grassiIdrogenati
  /-- @fonte tu_iva tab.A IV.52
    «imitazioni dello strutto e altri grassi alimentari preparati (v.d. ex 1517)» -/
  | n52_imitazioniStrutto
  /-- @fonte tu_iva tab.A IV.53
    «cera d'api greggia (v. d. ex 1521)» -/
  | n53_ceraApiGreggia
  /-- @fonte tu_iva tab.A IV.54
    «salsicce, salami e simili di carni, di frattaglie o di sangue (v.d. ex 1601)» -/
  | n54_salsicceSalami
  /-- @fonte tu_iva tab.A IV.55
    «altre preparazioni e conserve di carni o di frattaglie ad esclusione di quelle di fegato di oca o di anatra e di quelle di selvaggina (v. d. ex 16.02)» -/
  | n55_preparazioniCarni (fegatoOcaAnatraOSelvaggina : Bool)
  /-- @fonte tu_iva tab.A IV.56
    «estratti e sughi di carne ed estratti di pesce (v. d. 1603)» -/
  | n56_estrattiCarnePesce
  /-- @fonte tu_iva tab.A IV.57
    «preparazioni e conserve di pesci, escluso il caviale e i suoi succedanei; crostacei e molluschi (compresi i testacei), esclusi astici, aragoste ed ostriche, preparati o conservati (v. d. ex 1604 - ex 1605)» -/
  | n57_preparazioniPesci (cavialeOSuccedanei asticiAragosteOstriche : Bool)
  /-- @fonte tu_iva tab.A IV.58
    «zuccheri di barbabietola e di canna allo stato solido, esclusi quelli aromatizzati o colorati (v. d. ex 1701)» -/
  | n58_zuccheriBarbabietolaCanna (aromatizzatiOColorati : Bool)
  /-- @fonte tu_iva tab.A IV.59
    «altri zuccheri allo stato solido, esclusi quelli aromatizzati o colorati; sciroppi di zuccheri non aromatizzati ne' colorati; succedanei del miele, anche misti con miele naturale; zuccheri e melassi caramellati, destinati all'alimentazione umana od animale …» -/
  | n59_altriZuccheriSciroppi (aromatizzatiOColorati : Bool)
  /-- @fonte tu_iva tab.A IV.60
    «melassi destinati all'alimentazione umana od animale, esclusi quelli aromatizzati o colorati (v. d. ex 1703)» -/
  | n60_melassi (aromatizzatiOColorati : Bool)
  /-- @fonte tu_iva tab.A IV.61
    «prodotti a base di zucchero non contenenti cacao (caramelle, boli di gomma, pastigliaggi, torrone e simili) in confezione non di pregio, quali carta, cartone, plastica, banda stagnata, alluminio o vetro comune (v. d. ex 1704)»
    «in confezione non di pregio, quali carta, cartone, plastica, banda stagnata, alluminio o vetro comune». -/
  | n61_prodottiZuccheroSenzaCacao (confezioneDiPregio : Bool)
  /-- @fonte tu_iva tab.A IV.62
    «cacao in polvere non zuccherato (v. d. 1805)» -/
  | n62_cacaoPolvereNonZuccherato
  /-- @fonte tu_iva tab.A IV.63
    «cioccolato ed altre preparazioni alimentari contenenti cacao in confezioni non di pregio, quali carta, cartone, plastica, banda stagnata, alluminio o vetro comune (v.d. ex 1806 - ex 2105)» -/
  | n63_cioccolato (confezioneDiPregio : Bool)
  /-- @fonte tu_iva tab.A IV.64
    «latte in polvere o liquido per l'alimentazione dei lattanti o dei bambini nella prima infanzia, condizionato per la vendita al minuto; estratti di malto; preparazioni per l'alimentazione dei fanciulli, per usi dietetici o di cucina, a base di farine, …»
    Cocoa «in misura inferiore al 50 per cento in peso», in thousandths. -/
  | n64_alimentiInfanziaDietetici (cacaoPerMillePeso : Nat)
  /-- @fonte tu_iva tab.A IV.65
    «tapioca, compresa quella di fecola di patate (v. d. ex 1903)» -/
  | n65_tapioca
  /-- @fonte tu_iva tab.A IV.66
    «prodotti a base di cereali; ottenuti per soffiatura o tostatura: ''puffed-rice'', ''corn-flakes'' e simili (v.d. ex 1904)» -/
  | n66_cerealiSoffiatiTostati
  /-- @fonte tu_iva tab.A IV.67
    «prodotti della panetteria fine, della pasticceria e della biscotteria, anche addizionati di cacao in qualsiasi proporzione (v.d. ex 1905)» -/
  | n67_panetteriaFinePasticceria
  /-- @fonte tu_iva tab.A IV.68
    «ortaggi, piante mangerecce e frutta, preparati o conservati nell'aceto o nell'acido acetico, con o senza sale, spezie, mostarda o zuccheri (v. d. 2001)» -/
  | n68_ortaggiFruttaSottaceto
  /-- @fonte tu_iva tab.A IV.69
    «ortaggi e piante mangerecce preparati o conservati senza aceto o acido acetico (v. d. ex 2002 - 2003 - ex 2004 - 2005)» -/
  | n69_ortaggiConservati
  /-- @fonte tu_iva tab.A IV.70
    «frutta congelate, con aggiunta di zuccheri (v. d. ex 0811)» -/
  | n70_fruttaCongelataZuccherata
  /-- @fonte tu_iva tab.A IV.71
    «frutta, scorze di frutta, piante e parti di piante, cotte negli zuccheri o candite (sgocciolate, diacciate, cristallizzate) (v. d. ex 2006 - ex 2008)» -/
  | n71_fruttaCandita
  /-- @fonte tu_iva tab.A IV.72
    «puree e paste di frutta, gelatine, marmellate, ottenute mediante cottura, anche con aggiunta di zuccheri (v. d. 2007)» -/
  | n72_pureeMarmellate
  /-- @fonte tu_iva tab.A IV.73
    «frutta altrimenti preparate o conservate, anche con aggiunta di zuccheri (v. d. ex 2006 - ex 2008)» -/
  | n73_fruttaPreparata
  /-- @fonte tu_iva tab.A IV.74
    «cicoria torrefatta e altri succedanei torrefatti del caffe' e loro estratti; estratti o essenze di caffe', di te', di mate e di camomilla; preparazioni a base di questi estratti o essenze (v. d. 2101 - ex 3004)» -/
  | n74_succedaneiCaffeEstratti
  /-- @fonte tu_iva tab.A IV.75
    «farina di senape e senape preparate (v. d. ex 2103)» -/
  | n75_senape
  /-- @fonte tu_iva tab.A IV.76
    «salse; condimenti composti; preparazioni per zuppe, minestre, brodi; zuppe, minestre, brodi, preparati; preparazioni alimentari composte omogeneizzate (v.d. ex 2103 2104)» -/
  | n76_salseZuppe
  /-- @fonte tu_iva tab.A IV.77
    «lieviti naturali, vivi o morti, lieviti artificiali preparati (v. d. ex 2102)» -/
  | n77_lieviti
  /-- @fonte tu_iva tab.A IV.78
    «preparazioni alimentari non nominate ne' comprese altrove (v.d. ex 2105 - ex 2106), esclusi gli sciroppi di qualsiasi natura ad eccezione degli integratori alimentari di cui al decreto legislativo 21 maggio 2004, n. 169 , ai quali risulti applicabile, …» -/
  | n78_preparazioniAlimentari (p : PreparazioneIV78)
  /-- @fonte tu_iva tab.A IV.79
    «acqua (v. d. ex 2201)» -/
  | n79_acqua
  /-- @fonte tu_iva tab.A IV.80
    «aceto di vino; aceti commestibili non di vino e loro succedanei (v. d. 2209)» -/
  | n80_aceti
  /-- @fonte tu_iva tab.A IV.81
    «farine e polveri di carne e di frattaglie, di pesci, di crostacei, di molluschi, non adatte all'alimentazione umana e destinate esclusivamente alla nutrizione degli animali; ciccioli destinati all'alimentazione umana od animale (v. d. ex 2301)» -/
  | n81_farineCarnePesceCiccioli
  /-- @fonte tu_iva tab.A IV.82
    «polpe di barbabietole, cascami di canne da zucchero esaurite ed altri cascami della fabbricazione dello zucchero; avanzi della fabbricazione della birra e della distillazione degli alcoli; avanzi della fabbricazione degli amidi ed altri avanzi e residui …» -/
  | n82_cascamiZuccheroBirraAmidi
  /-- @fonte tu_iva tab.A IV.83
    «panelli, sansa di olive ed altri residui dell'estrazione dell'olio di oliva, escluse le morchie; panelli ed altri residui della disoleazione di semi e frutti oleosi (v. d. ex 2304 - ex 2305 - ex 2306)» -/
  | n83_panelliSansaResidui
  /-- @fonte tu_iva tab.A IV.84
    «fecce di vino, tartaro greggio (v. d. 2307)» -/
  | n84_fecceVinoTartaro
  /-- @fonte tu_iva tab.A IV.85
    «prodotti di origine vegetale del genere di quelli utilizzati per la nutrizione degli animali, non nominati ne' compresi altrove (v. d. ex 2308)» -/
  | n85_prodottiVegetaliNutrizioneAnimali
  /-- @fonte tu_iva tab.A IV.86
    «foraggi melassati o zuccherati; altre preparazioni del genere di quelle utilizzate nell'alimentazione degli animali, esclusi gli alimenti per cani o gatti condizionati per la vendita al minuto (v.d. ex 2309)» -/
  | n86_foraggiMelassatiPreparazioni (alimentoCaniGattiVenditaMinuto : Bool)
  /-- @fonte tu_iva tab.A IV.87
    «tabacchi greggi o non lavorati; cascami di tabacco (v. d. 2401)» -/
  | n87_tabacchiGreggi
  /-- @fonte tu_iva tab.A IV.88
    «lecitine destinate all'alimentazione umana od animale (v. d. ex 2923)» -/
  | n88_lecitine
  /-- @fonte tu_iva tab.A IV.89
    «legna da ardere in tondelli, ceppi, ramaglie o fascine; cascami di legno, compresa la segatura, esclusi i pellet (v. d. ex 4401)» -/
  | n89_legnaArdere (pellet : Bool)
  /-- @fonte tu_iva tab.A IV.90
    «energia elettrica per uso domestico; energia elettrica e gas per uso di imprese estrattive, agricole e manifatturiere comprese le imprese poligrafiche, editoriali e simili; energia elettrica per il funzionamento degli impianti irrigui, di sollevamento e di …» -/
  | n90_energiaElettricaGas (e : EnergiaIV90)
  /-- @fonte tu_iva tab.A IV.91
    «oli minerali greggi, oli combustibili ed estratti aromatici impiegati per generare, direttamente o indirettamente, energia elettrica, purche' la potenza installata non sia inferiore ad 1 Kw; oli minerali greggi, oli combustibili (ad eccezione degli oli …» -/
  | n91_oliMinerali (o : OlioMineraleIV91)
  /-- @fonte tu_iva tab.A IV.92
    «prodotti petroliferi per uso agricolo e per la pesca in acque interne» -/
  | n92_prodottiPetroliferiAgricolturaPesca
  /-- @fonte tu_iva tab.A IV.93
    «prodotti fitosanitari» -/
  | n93_fitosanitari
  /-- @fonte tu_iva tab.A IV.94
    «seme per la fecondazione artificiale del bestiame» -/
  | n94_semeFecondazioneArtificiale
  /-- @fonte tu_iva tab.A IV.95
    «principi attivi per la preparazione ed integratori per mangimi» -/
  | n95_principiAttiviIntegratoriMangimi
  /-- @fonte tu_iva tab.A IV.96
    «prodotti di origine minerale e chimico-industriale ed additivi per la nutrizione degli animali» -/
  | n96_additiviMinerali
  /-- @fonte tu_iva tab.A IV.97
    «medicinali pronti per l'uso umano o veterinario, compresi i prodotti omeopatici; sostanze farmaceutiche ed articoli di medicazione di cui le farmacie devono obbligatoriamente essere dotate secondo la farmacopea ufficiale» -/
  | n97_medicinali
  /-- @fonte tu_iva tab.A IV.98
    «prodotti assorbenti e tamponi destinati alla protezione dell'igiene femminile; coppette mestruali» -/
  | n98_igieneFemminile
  /-- @fonte tu_iva tab.A IV.99
    «pannolini per bambini» -/
  | n99_pannolini
  /-- @fonte tu_iva tab.A IV.100
    «contratti di scrittura connessi con gli spettacoli di cui al numero 104), nonche' le relative prestazioni, rese da intermediari» -/
  | n100_scrittureSpettacoliN104
  /-- @fonte tu_iva tab.A IV.101
    «prestazioni rese ai clienti alloggiati nelle strutture ricettive di cui all'allegato 1 del decreto legislativo 23 maggio 2011 , n. 79 ; prestazioni di ricovero e cura, comprese le prestazioni di maggiore comfort alberghiero, diverse da quelle esenti ai sensi …» -/
  | n101_alloggioRicovero (p : AlloggioIV101)
  /-- @fonte tu_iva tab.A IV.102
    «somministrazioni di alimenti e bevande, effettuate anche mediante distributori automatici; prestazioni di servizi dipendenti da contratti di appalto aventi ad oggetto forniture o somministrazioni di alimenti e bevande; somministrazioni di alimenti e bevande …» -/
  | n102_somministrazioniAlimentiBevande
  /-- @fonte tu_iva tab.A IV.103
    «prestazioni di servizi e forniture di apparecchiature e materiali relativi alla fornitura di energia termica per uso domestico attraverso reti pubbliche di teleriscaldamento o nell'ambito del contratto servizio energia, come definito dall' articolo 1, comma …»
    Energy from other sources «si applica l'aliquota ordinaria» (`none` here: the entry does not apply). -/
  | n103_teleriscaldamento (p : TeleriscaldamentoIV103)
  /-- @fonte tu_iva tab.A IV.104
    «spettacoli teatrali di qualsiasi tipo, compresi opere liriche, balletto, prosa, operetta, commedia musicale, rivista; concerti vocali e strumentali; attivita' circensi e dello spettacolo viaggiante, spettacoli di burattini, marionette e maschere, compresi …» -/
  | n104_spettacoliTeatraliConcertiCirco
  /-- @fonte tu_iva tab.A IV.105
    «prestazioni di servizi mediante macchine agricole o aeromobili rese a imprese agricole singole o associate» -/
  | n105_macchineAgricoleAeromobili
  /-- @fonte tu_iva tab.A IV.106
    «prestazioni di trasporto eseguite con i mezzi di cui alla legge 23 giugno 1927, n. 1110 , e al regio decreto-legge 7 settembre 1938, n. 1696 , convertito nella legge 5 gennaio 1939, n. 8» -/
  | n106_trasportoMezziL1110
  /-- @fonte tu_iva tab.A IV.107
    «somministrazione di gas metano usato per combustione per usi domestici limitatamente a 480 metri cubi annui; somministrazione, tramite reti di distribuzione, di gas di petrolio liquefatti per usi domestici di cottura cibi e per produzione di acqua calda, gas …» -/
  | n107_gas (g : GasIV107)
  /-- @fonte tu_iva tab.A IV.108
    «prestazioni di allacciamento alle reti di teleriscaldamento realizzate in conformita' alla vigente normativa in materia di risparmio energetico» -/
  | n108_allacciamentoTeleriscaldamento
  /-- @fonte tu_iva tab.A IV.109
    «opere di urbanizzazione primaria e secondaria elencate nell' art. 16, commi 7 , 7-bis e 8, del testo unico delle disposizioni legislative e regolamentari in materia edilizia , di cui al decreto del Presidente della Repubblica 6 giugno 2001, n. 380 ; linee di …» -/
  | n109_urbanizzazioneImpianti
  /-- @fonte tu_iva tab.A IV.110
    «beni, escluse materie prime e semilavorate, forniti per la costruzione delle opere e degli impianti di cui al n. 109)» -/
  | n110_beniPerOpereN109 (materiaPrimaOSemilavorata : Bool)
  /-- @fonte tu_iva tab.A IV.111
    «prestazioni di servizi dipendenti da contratti di appalto relativi alla costruzione delle opere e degli impianti di cui al n. 109)» -/
  | n111_appaltiOpereN109
  /-- @fonte tu_iva tab.A IV.112
    «prestazioni di trasporto di persone e dei rispettivi bagagli al seguito, escluse quelle di cui alla tabella A, parte III, numero 3), e quelle esenti a norma dell'articolo 37, comma 1, lettera q), del presente testo unico» -/
  | n112_trasportoPersone (urbanoViaAcquaIII3 esenteArt37q : Bool)
  /-- @fonte tu_iva tab.A IV.113
    «francobolli da collezione e collezioni di francobolli» -/
  | n113_francobolliCollezione
  /-- @fonte tu_iva tab.A IV.114
    «case di abitazione ad eccezione di quelle di categoria catastale A1, A8 e A9, anche se assegnate in proprieta' o in godimento a soci da cooperative edilizie e loro consorzi, ancorche' non ultimate, purche' permanga l'originaria destinazione, qualora non …» -/
  | n114_caseFabbricati (i : ImmobileIV114)
  /-- @fonte tu_iva tab.A IV.115
    «prestazioni di servizi aventi ad oggetto la realizzazione di interventi di manutenzione straordinaria di cui all' articolo 3, comma 1, lettera b), del testo unico delle disposizioni legislative e regolamentari in materia edilizia , di cui al decreto del …» -/
  | n115_manutenzioneStraordinariaERP
  /-- @fonte tu_iva tab.A IV.116
    «beni, escluse le materie prime e semilavorate, forniti per la realizzazione degli interventi di recupero di cui all' articolo 3, comma 1, del testo unico delle disposizioni legislative e regolamentari in materia edilizia , di cui al decreto del Presidente …» -/
  | n116_beniRecupero (l : LetteraArt3DPR380) (materiaPrimaOSemilavorata : Bool)
  /-- @fonte tu_iva tab.A IV.117
    «prestazioni di servizi dipendenti da contratti di appalto relativi alla costruzione di case di abitazione di cui al numero 114) e alla realizzazione degli interventi di recupero di cui all' articolo 3, comma 1, del testo unico delle disposizioni legislative e …» -/
  | n117_appaltiCaseN114Recupero (a : AppaltoIV117)
  /-- @fonte tu_iva tab.A IV.118
    «fabbricati o porzioni di fabbricati sui quali sono stati eseguiti interventi di recupero di cui all' articolo 3, comma 1, del testo unico delle disposizioni legislative e regolamentari in materia edilizia , di cui al decreto del Presidente della Repubblica 6 …» -/
  | n118_fabbricatiRecuperati (l : LetteraArt3DPR380) (cedutoDaImpresaEsecutrice : Bool)
  /-- @fonte tu_iva tab.A IV.119
    «prestazioni di gestione, stoccaggio e deposito temporaneo, esclusi il conferimento in discarica e l'incenerimento senza recupero efficiente di energia, come definite dall'articolo 183, comma 1, lettere n), aa), bb), del decreto legislativo 3 aprile 2006, n. …» -/
  | n119_rifiutiFognature (discaricaOIncenerimentoSenzaRecupero : Bool)
  /-- @fonte tu_iva tab.A IV.120
    «locazioni di fabbricati abitativi effettuate dalle imprese costruttrici degli stessi o dalle imprese che vi hanno eseguito gli interventi di cui all' articolo 3, comma 1, lettere c) , d) ed f), del testo unico dell'edilizia di cui al decreto del Presidente …» -/
  | n120_locazioniAbitative (l : LocazioneIV120)
  /-- @fonte tu_iva tab.A IV.121
    «prestazioni aventi per oggetto interventi di recupero del patrimonio edilizio di cui all' articolo 3, comma 1, lettere a) , b) , c) e d), del testo unico delle disposizioni legislative e regolamentari in materia edilizia , di cui al decreto del Presidente …»
    «ferme restando le disposizioni piu' favorevoli»; significant goods: art. 35 c. 4 (wired in `AliquoteTabelle`). -/
  | n121_recuperoPatrimonioEdilizio (l : LetteraArt3DPR380) (prevalenteAbitativoPrivato : Bool)
  /-- @fonte tu_iva tab.A IV.122
    «le cessioni e le importazioni dei farmaci appartenenti alla classe c) di cui all' articolo 8, comma 10, della legge 24 dicembre 1993, n. 537» -/
  | n122_farmaciClasseC
  /-- @fonte tu_iva tab.A IV.123
    «tutti gli spettacoli cinematografici e gli spettacoli sportivi per ingressi di prezzo fino a euro 12,91 netti.»
    «per ingressi di prezzo fino a euro 12,91 netti» (cents). -/
  | n123_cinemaSportIngressi (prezzoNettoIngresso : Euro)
  deriving DecidableEq, Repr

/-- Customs headings («v.d.») cited by each entry of parte IV; `ex` marks a
partial heading. -/
def vociDoganaliIV : VoceParteIV → List VoceDoganale
  | .n1_cavalliPerAlimentazione => []
  | .n2_boviniSuiniOviniCaprini => [⟨102, false⟩, ⟨103, false⟩, ⟨104, false⟩]
  | .n3_carniEquineBovineSuine => [⟨201, true⟩, ⟨202, false⟩, ⟨203, false⟩, ⟨204, false⟩, ⟨205, false⟩, ⟨210, true⟩]
  | .n4_frattaglieEquineBovineSuine => [⟨206, false⟩, ⟨210, true⟩]
  | .n5_volatiliCortile => [⟨105, false⟩, ⟨207, true⟩]
  | .n6_carniVolatili => [⟨207, true⟩, ⟨210, true⟩]
  | .n7_conigliAltriAnimaliViviCarni => [⟨106, true⟩, ⟨208, true⟩, ⟨210, true⟩]
  | .n8_carniConigliCongelate => [⟨208, true⟩]
  | .n9_grassoVolatili => [⟨209, true⟩, ⟨1501, true⟩]
  | .n10_lardo => [⟨209, true⟩]
  | .n11_pesciCrostaceiMolluschi .. => [⟨301, true⟩, ⟨302, false⟩, ⟨303, true⟩, ⟨304, true⟩, ⟨305, true⟩, ⟨306, true⟩, ⟨307, true⟩]
  | .n12_yogurtLatteFresco => [⟨401, true⟩, ⟨403, false⟩]
  | .n13_latteConservato => [⟨401, true⟩, ⟨402, true⟩]
  | .n14_cremaLatte => [⟨401, true⟩, ⟨402, true⟩]
  | .n15_uovaInGuscio => [⟨405, true⟩, ⟨407, true⟩]
  | .n16_uovaEssiccate => [⟨408, true⟩]
  | .n17_mieleNaturale => [⟨409, false⟩]
  | .n18_budellaVesciche => [⟨504, true⟩]
  | .n19_ossaAlimentazioneAnimali => [⟨506, true⟩]
  | .n20_prodottiOrigineAnimale => [⟨511, true⟩]
  | .n21_pianteFiori => [⟨601, true⟩, ⟨602, false⟩, ⟨603, true⟩, ⟨604, true⟩]
  | .n22_tartufiConservati => []
  | .n23_ortaggiMacinatiManioca => [⟨712, true⟩, ⟨714, false⟩]
  | .n24_uvaDaVino => [⟨806, true⟩]
  | .n25_scorzeAgrumiMeloni .. => [⟨814, true⟩]
  | .n26_teMate => [⟨902, false⟩, ⟨903, false⟩]
  | .n27_spezie => [⟨904, false⟩, ⟨905, false⟩, ⟨906, false⟩, ⟨907, false⟩, ⟨908, false⟩, ⟨909, false⟩, ⟨910, false⟩]
  | .n28_orzoSeminaCerealiMinoriNonZootecnici => [⟨1003, true⟩, ⟨1004, true⟩, ⟨1007, true⟩, ⟨1008, true⟩]
  | .n29_farineCerealiMinoriNonZootecniche => [⟨1102, true⟩]
  | .n30_semoleCerealiMondatiGermi => [⟨1103, true⟩, ⟨1104, true⟩]
  | .n31_cerealiSpezzatiNonZootecnici => [⟨1006, true⟩, ⟨1104, true⟩]
  | .n32_farineLegumiFruttaPatate => [⟨1105, true⟩, ⟨1106, false⟩]
  | .n33_malto => [⟨1107, false⟩]
  | .n34_amidiFecoleInulina => [⟨1108, false⟩]
  | .n35_glutine => [⟨1109, false⟩, ⟨2303, true⟩]
  | .n36_semiLinoRicinoOleosiNonDisoleazione => [⟨1204, false⟩, ⟨1205, true⟩, ⟨1206, true⟩, ⟨1207, true⟩]
  | .n37_farineSemiOleosi .. => [⟨1208, true⟩]
  | .n38_semiSporeSementa => [⟨1209, false⟩]
  | .n39_barbabietoleZucchero => [⟨1212, true⟩]
  | .n40_coniLuppolo => [⟨1210, true⟩]
  | .n41_cicoriaCarrubeNoccioli => [⟨1212, true⟩]
  | .n42_pagliaLolla => [⟨1213, true⟩]
  | .n43_foraggi => [⟨1214, false⟩]
  | .n44_succhiLuppoloManna => [⟨1302, true⟩]
  | .n45_alghe => [⟨1212, true⟩]
  | .n46_struttoGrassiMaialeVolatili => [⟨1501, true⟩]
  | .n47_sevi => [⟨1502, true⟩]
  | .n48_stearinaOleomargarina => [⟨1503, true⟩]
  | .n49_grassiOliPesciMammiferiMarini => [⟨1504, true⟩]
  | .n50_grassiAnimaliOliVegetaliGreggi => [⟨1506, true⟩, ⟨1507, true⟩, ⟨1508, true⟩, ⟨1509, true⟩, ⟨1510, true⟩, ⟨1511, true⟩, ⟨1512, true⟩, ⟨1513, true⟩, ⟨1514, true⟩, ⟨1515, true⟩, ⟨1516, true⟩, ⟨1517, true⟩, ⟨1518, true⟩]
  | .n51_grassiIdrogenati => [⟨1516, true⟩]
  | .n52_imitazioniStrutto => [⟨1517, true⟩]
  | .n53_ceraApiGreggia => [⟨1521, true⟩]
  | .n54_salsicceSalami => [⟨1601, true⟩]
  | .n55_preparazioniCarni .. => [⟨1602, true⟩]
  | .n56_estrattiCarnePesce => [⟨1603, false⟩]
  | .n57_preparazioniPesci .. => [⟨1604, true⟩, ⟨1605, true⟩]
  | .n58_zuccheriBarbabietolaCanna .. => [⟨1701, true⟩]
  | .n59_altriZuccheriSciroppi .. => [⟨1701, true⟩, ⟨1702, true⟩]
  | .n60_melassi .. => [⟨1703, true⟩]
  | .n61_prodottiZuccheroSenzaCacao .. => [⟨1704, true⟩]
  | .n62_cacaoPolvereNonZuccherato => [⟨1805, false⟩]
  | .n63_cioccolato .. => [⟨1806, true⟩, ⟨2105, true⟩]
  | .n64_alimentiInfanziaDietetici .. => [⟨1901, true⟩]
  | .n65_tapioca => [⟨1903, true⟩]
  | .n66_cerealiSoffiatiTostati => [⟨1904, true⟩]
  | .n67_panetteriaFinePasticceria => [⟨1905, true⟩]
  | .n68_ortaggiFruttaSottaceto => [⟨2001, false⟩]
  | .n69_ortaggiConservati => [⟨2002, true⟩, ⟨2003, false⟩, ⟨2004, true⟩, ⟨2005, false⟩]
  | .n70_fruttaCongelataZuccherata => [⟨811, true⟩]
  | .n71_fruttaCandita => [⟨2006, true⟩, ⟨2008, true⟩]
  | .n72_pureeMarmellate => [⟨2007, false⟩]
  | .n73_fruttaPreparata => [⟨2006, true⟩, ⟨2008, true⟩]
  | .n74_succedaneiCaffeEstratti => [⟨2101, false⟩, ⟨3004, true⟩]
  | .n75_senape => [⟨2103, true⟩]
  | .n76_salseZuppe => [⟨2103, true⟩, ⟨2104, false⟩]
  | .n77_lieviti => [⟨2102, true⟩]
  | .n78_preparazioniAlimentari .. => [⟨2105, true⟩, ⟨2106, true⟩]
  | .n79_acqua => [⟨2201, true⟩]
  | .n80_aceti => [⟨2209, false⟩]
  | .n81_farineCarnePesceCiccioli => [⟨2301, true⟩]
  | .n82_cascamiZuccheroBirraAmidi => [⟨2303, true⟩]
  | .n83_panelliSansaResidui => [⟨2304, true⟩, ⟨2305, true⟩, ⟨2306, true⟩]
  | .n84_fecceVinoTartaro => [⟨2307, false⟩]
  | .n85_prodottiVegetaliNutrizioneAnimali => [⟨2308, true⟩]
  | .n86_foraggiMelassatiPreparazioni .. => [⟨2309, true⟩]
  | .n87_tabacchiGreggi => [⟨2401, false⟩]
  | .n88_lecitine => [⟨2923, true⟩]
  | .n89_legnaArdere .. => [⟨4401, true⟩]
  | .n90_energiaElettricaGas .. => []
  | .n91_oliMinerali .. => []
  | .n92_prodottiPetroliferiAgricolturaPesca => []
  | .n93_fitosanitari => []
  | .n94_semeFecondazioneArtificiale => []
  | .n95_principiAttiviIntegratoriMangimi => []
  | .n96_additiviMinerali => []
  | .n97_medicinali => []
  | .n98_igieneFemminile => []
  | .n99_pannolini => []
  | .n100_scrittureSpettacoliN104 => []
  | .n101_alloggioRicovero .. => []
  | .n102_somministrazioniAlimentiBevande => []
  | .n103_teleriscaldamento .. => []
  | .n104_spettacoliTeatraliConcertiCirco => []
  | .n105_macchineAgricoleAeromobili => []
  | .n106_trasportoMezziL1110 => []
  | .n107_gas .. => []
  | .n108_allacciamentoTeleriscaldamento => []
  | .n109_urbanizzazioneImpianti => []
  | .n110_beniPerOpereN109 .. => []
  | .n111_appaltiOpereN109 => []
  | .n112_trasportoPersone .. => []
  | .n113_francobolliCollezione => []
  | .n114_caseFabbricati .. => []
  | .n115_manutenzioneStraordinariaERP => []
  | .n116_beniRecupero .. => []
  | .n117_appaltiCaseN114Recupero .. => []
  | .n118_fabbricatiRecuperati .. => []
  | .n119_rifiutiFognature .. => []
  | .n120_locazioniAbitative .. => []
  | .n121_recuperoPatrimonioEdilizio .. => []
  | .n122_farmaciClasseC => []
  | .n123_cinemaSportIngressi .. => []

/-- Rate of an entry of parte IV: 10 %, if the entry's conditions hold
(art. 34 c. 2). -/
def aliquotaParteIV : VoceParteIV → Option Int
  | .n1_cavalliPerAlimentazione => some 10
  | .n2_boviniSuiniOviniCaprini => some 10
  | .n3_carniEquineBovineSuine => some 10
  | .n4_frattaglieEquineBovineSuine => some 10
  | .n5_volatiliCortile => some 10
  | .n6_carniVolatili => some 10
  | .n7_conigliAltriAnimaliViviCarni => some 10
  | .n8_carniConigliCongelate => some 10
  | .n9_grassoVolatili => some 10
  | .n10_lardo => some 10
  | .n11_pesciCrostaceiMolluschi p => if itticoIV11Ammesso p then some 10 else none
  | .n12_yogurtLatteFresco => some 10
  | .n13_latteConservato => some 10
  | .n14_cremaLatte => some 10
  | .n15_uovaInGuscio => some 10
  | .n16_uovaEssiccate => some 10
  | .n17_mieleNaturale => some 10
  | .n18_budellaVesciche => some 10
  | .n19_ossaAlimentazioneAnimali => some 10
  | .n20_prodottiOrigineAnimale => some 10
  | .n21_pianteFiori => some 10
  | .n22_tartufiConservati => some 10
  | .n23_ortaggiMacinatiManioca => some 10
  | .n24_uvaDaVino => some 10
  | .n25_scorzeAgrumiMeloni congelate => if !congelate then some 10 else none
  | .n26_teMate => some 10
  | .n27_spezie => some 10
  | .n28_orzoSeminaCerealiMinoriNonZootecnici => some 10
  | .n29_farineCerealiMinoriNonZootecniche => some 10
  | .n30_semoleCerealiMondatiGermi => some 10
  | .n31_cerealiSpezzatiNonZootecnici => some 10
  | .n32_farineLegumiFruttaPatate => some 10
  | .n33_malto => some 10
  | .n34_amidiFecoleInulina => some 10
  | .n35_glutine => some 10
  | .n36_semiLinoRicinoOleosiNonDisoleazione => some 10
  | .n37_farineSemiOleosi senapa => if !senapa then some 10 else none
  | .n38_semiSporeSementa => some 10
  | .n39_barbabietoleZucchero => some 10
  | .n40_coniLuppolo => some 10
  | .n41_cicoriaCarrubeNoccioli => some 10
  | .n42_pagliaLolla => some 10
  | .n43_foraggi => some 10
  | .n44_succhiLuppoloManna => some 10
  | .n45_alghe => some 10
  | .n46_struttoGrassiMaialeVolatili => some 10
  | .n47_sevi => some 10
  | .n48_stearinaOleomargarina => some 10
  | .n49_grassiOliPesciMammiferiMarini => some 10
  | .n50_grassiAnimaliOliVegetaliGreggi => some 10
  | .n51_grassiIdrogenati => some 10
  | .n52_imitazioniStrutto => some 10
  | .n53_ceraApiGreggia => some 10
  | .n54_salsicceSalami => some 10
  | .n55_preparazioniCarni fegatoOcaAnatraOSelvaggina => if !fegatoOcaAnatraOSelvaggina then some 10 else none
  | .n56_estrattiCarnePesce => some 10
  | .n57_preparazioniPesci cavialeOSuccedanei asticiAragosteOstriche => if !cavialeOSuccedanei && !asticiAragosteOstriche then some 10 else none
  | .n58_zuccheriBarbabietolaCanna aromatizzatiOColorati => if !aromatizzatiOColorati then some 10 else none
  | .n59_altriZuccheriSciroppi aromatizzatiOColorati => if !aromatizzatiOColorati then some 10 else none
  | .n60_melassi aromatizzatiOColorati => if !aromatizzatiOColorati then some 10 else none
  | .n61_prodottiZuccheroSenzaCacao confezioneDiPregio => if !confezioneDiPregio then some 10 else none
  | .n62_cacaoPolvereNonZuccherato => some 10
  | .n63_cioccolato confezioneDiPregio => if !confezioneDiPregio then some 10 else none
  | .n64_alimentiInfanziaDietetici cacaoPerMillePeso => if cacaoPerMillePeso < 500 then some 10 else none
  | .n65_tapioca => some 10
  | .n66_cerealiSoffiatiTostati => some 10
  | .n67_panetteriaFinePasticceria => some 10
  | .n68_ortaggiFruttaSottaceto => some 10
  | .n69_ortaggiConservati => some 10
  | .n70_fruttaCongelataZuccherata => some 10
  | .n71_fruttaCandita => some 10
  | .n72_pureeMarmellate => some 10
  | .n73_fruttaPreparata => some 10
  | .n74_succedaneiCaffeEstratti => some 10
  | .n75_senape => some 10
  | .n76_salseZuppe => some 10
  | .n77_lieviti => some 10
  | .n78_preparazioniAlimentari p => if preparazioneIV78Ammessa p then some 10 else none
  | .n79_acqua => some 10
  | .n80_aceti => some 10
  | .n81_farineCarnePesceCiccioli => some 10
  | .n82_cascamiZuccheroBirraAmidi => some 10
  | .n83_panelliSansaResidui => some 10
  | .n84_fecceVinoTartaro => some 10
  | .n85_prodottiVegetaliNutrizioneAnimali => some 10
  | .n86_foraggiMelassatiPreparazioni alimentoCaniGattiVenditaMinuto => if !alimentoCaniGattiVenditaMinuto then some 10 else none
  | .n87_tabacchiGreggi => some 10
  | .n88_lecitine => some 10
  | .n89_legnaArdere pellet => if !pellet then some 10 else none
  | .n90_energiaElettricaGas _ => some 10
  | .n91_oliMinerali o => if olioMineraleIV91Ammesso o then some 10 else none
  | .n92_prodottiPetroliferiAgricolturaPesca => some 10
  | .n93_fitosanitari => some 10
  | .n94_semeFecondazioneArtificiale => some 10
  | .n95_principiAttiviIntegratoriMangimi => some 10
  | .n96_additiviMinerali => some 10
  | .n97_medicinali => some 10
  | .n98_igieneFemminile => some 10
  | .n99_pannolini => some 10
  | .n100_scrittureSpettacoliN104 => some 10
  | .n101_alloggioRicovero p => if alloggioIV101Ammesso p then some 10 else none
  | .n102_somministrazioniAlimentiBevande => some 10
  | .n103_teleriscaldamento p => if teleriscaldamentoIV103Ammesso p then some 10 else none
  | .n104_spettacoliTeatraliConcertiCirco => some 10
  | .n105_macchineAgricoleAeromobili => some 10
  | .n106_trasportoMezziL1110 => some 10
  | .n107_gas g => if gasIV107Ammesso g then some 10 else none
  | .n108_allacciamentoTeleriscaldamento => some 10
  | .n109_urbanizzazioneImpianti => some 10
  | .n110_beniPerOpereN109 materiaPrimaOSemilavorata => if !materiaPrimaOSemilavorata then some 10 else none
  | .n111_appaltiOpereN109 => some 10
  | .n112_trasportoPersone urbanoViaAcquaIII3 esenteArt37q => if !urbanoViaAcquaIII3 && !esenteArt37q then some 10 else none
  | .n113_francobolliCollezione => some 10
  | .n114_caseFabbricati i => if immobileIV114Ammesso i then some 10 else none
  | .n115_manutenzioneStraordinariaERP => some 10
  | .n116_beniRecupero l materiaPrimaOSemilavorata => if recuperoAmmesso l && !materiaPrimaOSemilavorata then some 10 else none
  | .n117_appaltiCaseN114Recupero a => if appaltoIV117Ammesso a then some 10 else none
  | .n118_fabbricatiRecuperati l cedutoDaImpresaEsecutrice => if recuperoAmmesso l && cedutoDaImpresaEsecutrice then some 10 else none
  | .n119_rifiutiFognature discaricaOIncenerimentoSenzaRecupero => if !discaricaOIncenerimentoSenzaRecupero then some 10 else none
  | .n120_locazioniAbitative l => if locazioneIV120Ammessa l then some 10 else none
  | .n121_recuperoPatrimonioEdilizio l prevalenteAbitativoPrivato => if l ∈ [.a, .b, .c, .d] && prevalenteAbitativoPrivato then some 10 else none
  | .n122_farmaciClasseC => some 10
  | .n123_cinemaSportIngressi prezzoNettoIngresso => if prezzoNettoIngresso ≤ 1291 then some 10 else none

/-- @fonte tu_iva tab.A IV.107
Split of a contract's annual domestic methane supply: the first 480 m³ at the
reduced rate, the rest outside the entry (art. 36: per contract). Returns
(m³ at 10 %, m³ outside). -/
def ripartizioneMetano (consumoAnnuoMc : Nat) : Nat × Nat :=
  (min consumoAnnuoMc 480, consumoAnnuoMc - min consumoAnnuoMc 480)

theorem parteIV_metano : aliquotaParteIV (.n107_gas (.metanoDomestico 480)) = some 10 ∧
    aliquotaParteIV (.n107_gas (.metanoDomestico 481)) = none ∧ ripartizioneMetano 600 = (480, 120) := by decide
theorem parteIV_cinema : aliquotaParteIV (.n123_cinemaSportIngressi 1291) = some 10 ∧
    aliquotaParteIV (.n123_cinemaSportIngressi 1292) = none := by decide
theorem parteIV_pellet : aliquotaParteIV (.n89_legnaArdere true) = none ∧
    aliquotaParteIV (.n89_legnaArdere false) = some 10 := by decide
theorem parteIV_recupero : aliquotaParteIV (.n116_beniRecupero .b false) = none ∧
    aliquotaParteIV (.n116_beniRecupero .c false) = some 10 := by decide
theorem parteIV_casa_non_prima : aliquotaParteIV (.n114_caseFabbricati (.casa .altra false true)) = some 10 ∧
    aliquotaParteIV (.n114_caseFabbricati (.casa .altra true true)) = none := by decide
theorem parteIV_appalto_lusso : aliquotaParteIV (.n117_appaltiCaseN114Recupero (.costruzioneCaseN114 .A1)) = none ∧
    aliquotaParteIV (.n117_appaltiCaseN114Recupero (.costruzioneCaseN114 .altra)) = some 10 := by decide
theorem parteIV_ostriche : aliquotaParteIV (.n11_pesciCrostaceiMolluschi (.crostaceiMolluschi true)) = none := by decide
theorem parteIV_medicinali_voce : vociDoganaliIV .n97_medicinali = [] := by decide

end LeanLeggi.Codice.Iva.Allegati
