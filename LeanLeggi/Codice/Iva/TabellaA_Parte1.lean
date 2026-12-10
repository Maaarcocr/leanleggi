import LeanLeggi.Codice.Base
/-!
# TU IVA (D.Lgs. 10/2026), Tabella A, parte I — prodotti agricoli e ittici

Part I lists the agricultural and fishery products of the special regime of
art. 133 (lump-sum deduction). It sets no rate of its own: by note (**) the
producers of art. 133 apply the compensation percentages of the ministerial
decree. `inParteI` says whether a product (with the entry's exclusions) is
listed.
-/
namespace LeanLeggi.Codice.Iva.Allegati
open LeanLeggi.Codice

/-- A heading of the customs nomenclature cited by an entry as «v.d.» (voce
doganale): the four-digit heading, and whether it is cited «ex» (only the
goods of the heading that match the entry's description). -/
structure VoceDoganale where
  codice : Nat
  ex : Bool
  deriving DecidableEq, Repr

/-- @fonte tu_iva tab.A nota
«(*) Per l'applicazione della presente tabella si osservano le norme delle leggi
doganali per le voci corrispondenti alla nomenclatura tariffaria e statistica ed
alla tariffa doganale comune.»
A good classified by customs law under heading `codiceDoganale` falls under a
cited heading `v` when the headings coincide and, for an «ex» heading, the good
also matches the entry's description (`corrispondeDescrizione`, a fact). -/
def rientraNellaVoce (codiceDoganale : Nat) (corrispondeDescrizione : Bool) (v : VoceDoganale) : Bool :=
  codiceDoganale == v.codice && (!v.ex || corrispondeDescrizione)


/-- Entries of tabella A, parte I: one constructor per numbered entry. -/
inductive VoceParteI
  /-- @fonte tu_iva tab.A I.1
    «Cavalli, asini, muli e bardotti, vivi (v.d. 0101)» -/
  | n1_cavalliAsiniMuli
  /-- @fonte tu_iva tab.A I.2
    «animali vivi della specie bovina, compresi gli animali del genere bufalo, suina, ovina e caprina (v.d. 0102 - 0103 - 0104)» -/
  | n2_boviniSuiniOviniCaprini
  /-- @fonte tu_iva tab.A I.3
    «volatili da cortile vivi, volatili da cortile morti, commestibili, freschi e refrigerati (v.d. 0105 - ex 0207)» -/
  | n3_volatiliCortile
  /-- @fonte tu_iva tab.A I.4
    «conigli domestici, piccioni, lepri, pernici, fagiani, rane ed altri animali vivi destinati all'alimentazione umana, api e bachi da seta (v.d. ex 0106)» -/
  | n4_conigliAltriAnimaliViviApiBachi
  /-- @fonte tu_iva tab.A I.5
    «carni, frattaglie e parti di animali di cui ai numeri 3) e 4), fresche, refrigerate, salate o in salamoia, secche o affumicate (v.d. ex 0207 - ex 0208 - ex 0210)» -/
  | n5_carniAnimaliN3N4
  /-- @fonte tu_iva tab.A I.6
    «grasso di volatili non pressato ne' fuso, fresco o refrigerato, salato o in salamoia, secco o affumicato (v.d. ex 0209 - ex 1501)» -/
  | n6_grassoVolatili
  /-- @fonte tu_iva tab.A I.7
    «pesci freschi (vivi o morti), refrigerati, semplicemente salati o in salamoia, secchi o affumicati, esclusi il salmone e lo storione affumicati (v.d. ex 0304 - ex 0305), derivanti dalla pesca in acque dolci e dalla piscicoltura»
    Excluded: smoked salmon and sturgeon. Only fish from freshwater fishing or
    fish farming (`acqueDolciOPiscicoltura`): sea fish are not listed. -/
  | n7_pesciAcqueDolci (salmoneOStorioneAffumicato : Bool) (acqueDolciOPiscicoltura : Bool)
  /-- @fonte tu_iva tab.A I.8
    «crostacei o molluschi, compresi i testacei (anche separati dal loro guscio o dalla loro conchiglia), freschi, refrigerati, secchi, salati o in salamoia, crostacei non sgusciati semplicemente cotti in acqua (v.d. ex 0306 - ex 0307), derivanti dalla pesca in acque dolci e da allevamento»
    Only from freshwater fishing or farming (`acqueDolciOAllevamento`). -/
  | n8_crostaceiMolluschiAcqueDolci (acqueDolciOAllevamento : Bool)
  /-- @fonte tu_iva tab.A I.9
    «latte e crema di latte freschi non concentrati ne' zuccherati (v.d. 0401)» -/
  | n9_latteCremaFreschi
  /-- @fonte tu_iva tab.A I.10
    «burro, formaggi e latticini (v.d. ex 0405 - 0406)» -/
  | n10_burroFormaggiLatticini
  /-- @fonte tu_iva tab.A I.11
    «uova di volatili in guscio, fresche o conservate (v.d. ex 0407)» -/
  | n11_uovaInGuscio
  /-- @fonte tu_iva tab.A I.12
    «miele naturale (v.d. 0409)» -/
  | n12_mieleNaturale
  /-- @fonte tu_iva tab.A I.13
    «bulbi, tuberi, radici tuberose, zampe e rizomi, allo stato di riposo vegetativo, in vegetazione o fioriti; altre piante e radici vive, comprese le talee e le marze (v.d. 0601 - 0602)» -/
  | n13_bulbiPianteVive
  /-- @fonte tu_iva tab.A I.14
    «fiori e boccioli di fiori, recisi, per mazzi o per ornamenti, freschi, fogliami, foglie, rami ed altre parti di piante, erbe, muschi e licheni, per mazzi o per ornamenti, freschi (v.d. ex 0603 - ex 0604)» -/
  | n14_fioriFogliame
  /-- @fonte tu_iva tab.A I.15
    «ortaggi e piante mangerecce, esclusi i tartufi, freschi, refrigerati o presentati immersi in acqua salata, solforata o addizionata di altre sostanze atte ad assicurarne temporaneamente la conservazione, ma non specialmente preparati per il consumo immediato …» -/
  | n15_ortaggiFreschi
  /-- @fonte tu_iva tab.A I.16
    «tartufi, nei limiti delle quantita' standard di produzione determinate con decreto del Ministero dell'agricoltura, della sovranita' alimentare e delle foreste, emanato di concerto con il Ministero dell'economia e delle finanze»
    The standard production quantities are set by ministerial decree (input). -/
  | n16_tartufi (entroQuantitaStandardDM : Bool)
  /-- @fonte tu_iva tab.A I.17
    «legumi da granella, secchi, sgranati, anche decorticati o spezzati (v.d. 0713)» -/
  | n17_legumiSecchi
  /-- @fonte tu_iva tab.A I.18
    «radici di manioca, d'arrow-root e di salep, topinambur, patate dolci ed altre simili radici e tuberi ad alto tenore di amido o d'inulina, anche secchi o tagliati in pezzi; midollo della palma a sago (v.d. 0714)» -/
  | n18_radiciManiocaTuberi
  /-- @fonte tu_iva tab.A I.19
    «frutta commestibili, fresche o secche, o temporaneamente conservate (v.d. da 0801 a 0812 - 0813)» -/
  | n19_fruttaCommestibili
  /-- @fonte tu_iva tab.A I.20
    «scorze di agrumi e di meloni, fresche, escluse quelle congelate, presentate immerse nell'acqua salata, solforata o addizionata di altre sostanze atte ad assicurarne temporaneamente la conservazione, oppure secche (v.d. ex 0814)» -/
  | n20_scorzeAgrumiMeloni (congelate : Bool)
  /-- @fonte tu_iva tab.A I.21
    «spezie (v.d. da 0904 a 0910)» -/
  | n21_spezie
  /-- @fonte tu_iva tab.A I.22
    «cereali (escluso il riso pilato, brillato, lucidato e spezzato) (v.d. da 1001 a 1005 - ex 1006 - 1007 - 1008)» -/
  | n22_cereali (risoPilatoBrillatoLucidatoSpezzato : Bool)
  /-- @fonte tu_iva tab.A I.23
    «semi e frutti oleosi, esclusi quelli frantumati (v.d. da ex 1201 a ex 1207)» -/
  | n23_semiFruttiOleosi (frantumati : Bool)
  /-- @fonte tu_iva tab.A I.24
    «semi, spore e frutti da sementa (v.d. 1209)» -/
  | n24_semiSporeSementa
  /-- @fonte tu_iva tab.A I.25
    «barbabietole da zucchero, anche tagliate in fettucce, fresche o disseccate (v.d. ex 1212)» -/
  | n25_barbabietoleZucchero
  /-- @fonte tu_iva tab.A I.26
    «radici di cicoria, fresche o disseccate, anche tagliate non torrefatte (v.d. ex 1212)» -/
  | n26_radiciCicoria
  /-- @fonte tu_iva tab.A I.27
    «coni di luppolo (v.d. 1210)» -/
  | n27_coniLuppolo
  /-- @fonte tu_iva tab.A I.28
    «piante, parti di piante, semi e frutti, delle specie utilizzate principalmente in profumeria, in medicina o nella preparazione di insetticidi, antiparassitari e simili, freschi o secchi anche tagliati, frantumati o polverizzati (v.d. 1211)» -/
  | n28_pianteProfumeriaMedicina
  /-- @fonte tu_iva tab.A I.29
    «carrube fresche o secche; noccioli di frutta e prodotti vegetali impiegati principalmente nell'alimentazione umana, non nominati ne' compresi altrove (v.d. ex 1212)» -/
  | n29_carrubeNoccioli
  /-- @fonte tu_iva tab.A I.30
    «paglia e lolla di cereali, gregge, anche trinciate (v.d. ex 1213)» -/
  | n30_pagliaLolla
  /-- @fonte tu_iva tab.A I.31
    «barbabietole da foraggio, navoni-rutabaga, radici da foraggio, fieno, erba medica, lupinella, trifoglio, cavoli da foraggio, lupino, veccia ed altri simili prodotti da foraggio (v.d. 1214)» -/
  | n31_foraggi
  /-- @fonte tu_iva tab.A I.32
    «vimini, canne comuni, canne palustri e giunchi, greggi, non pelati, ne' spaccati, ne' altrimenti preparati; saggina e trebbia (v.d. ex 1401 - ex 1404)» -/
  | n32_viminiCanneGiunchi
  /-- @fonte tu_iva tab.A I.33
    «alghe (v.d. ex 1212)» -/
  | n33_alghe
  /-- @fonte tu_iva tab.A I.34
    «olio d'oliva, morchie e fecce d'olio d'oliva (v.d. 1509 - 1510 - ex 1522)» -/
  | n34_olioOlivaMorchie
  /-- @fonte tu_iva tab.A I.35
    «cera d'api greggia (v.d. ex 1521)» -/
  | n35_ceraApiGreggia
  /-- @fonte tu_iva tab.A I.36
    «mosti di uve parzialmente fermentati anche mutizzati con metodi diversi dalla aggiunta di alcole; mosti di uve fresche anche mutizzati con alcole (v.d. ex 2009 ex 2204)» -/
  | n36_mostiUve
  /-- @fonte tu_iva tab.A I.37
    «vini di uve fresche con esclusione di quelli liquorosi ed alcoolizzati e di quelli contenenti piu' del ventidue per cento in volume di alcole (v.d. ex 2204)»
    Alcohol in tenths of a percent by volume: «più del ventidue per cento» excluded. -/
  | n37_vini (liquorosoOAlcolizzato : Bool) (alcoleDecimiPctVol : Nat)
  /-- @fonte tu_iva tab.A I.38
    «sidro, sidro di pere e idromele (v.d. ex 2206)» -/
  | n38_sidroIdromele
  /-- @fonte tu_iva tab.A I.39
    «aceto di vino (v.d. ex 2209)» -/
  | n39_acetoVino
  /-- @fonte tu_iva tab.A I.40
    «panelli, sansa di olive ed altri residui dell'estrazione dell'olio di oliva, escluse le morchie (v.d. ex 2306)» -/
  | n40_panelliSansa (morchie : Bool)
  /-- @fonte tu_iva tab.A I.41
    «fecce di vino, tartaro greggio (v.d. 2307)» -/
  | n41_fecceVinoTartaro
  /-- @fonte tu_iva tab.A I.42
    «prodotti di origine vegetale del genere di quelli utilizzati per la nutrizione degli animali, non nominati ne' compresi altrove (v.d. ex 2308)» -/
  | n42_prodottiVegetaliNutrizioneAnimali
  /-- @fonte tu_iva tab.A I.43
    «tabacchi greggi o non lavorati; cascami di tabacco (v.d. 2401)» -/
  | n43_tabacchiGreggi
  /-- @fonte tu_iva tab.A I.44
    «legna da ardere in tondelli, ceppi, ramaglie o fascine; cascami di legno compresa la segatura (v.d. ex 4401)» -/
  | n44_legnaArdere
  /-- @fonte tu_iva tab.A I.45
    «legno rozzo anche scortecciato o semplicemente sgrossato (v.d. ex 4403)» -/
  | n45_legnoRozzo
  /-- @fonte tu_iva tab.A I.46
    «legno semplicemente squadrato, escluso il legno tropicale (v.d. ex 4403)» -/
  | n46_legnoSquadrato (tropicale : Bool)
  /-- @fonte tu_iva tab.A I.47
    «sughero naturale greggio e cascami di sughero, sughero frantumato, granulato o polverizzato (v.d. ex 4501)» -/
  | n47_sughero
  /-- @fonte tu_iva tab.A I.48
    «bozzoli di bachi da seta atti alla trattura (v.d. 5001)» -/
  | n48_bozzoliBachi
  /-- @fonte tu_iva tab.A I.49
    «lane in massa sudice o semplicemente lavate; cascami di lana e di peli (v.d. ex 5101 - ex 5103)» -/
  | n49_lane
  /-- @fonte tu_iva tab.A I.50
    «peli fini o grossolani, in massa, greggi (v.d. ex 5102)» -/
  | n50_peli
  /-- @fonte tu_iva tab.A I.51
    «lino greggio, macerato, stigliato; stoppe e cascami di lino (v.d. ex 5301)» -/
  | n51_lino
  /-- @fonte tu_iva tab.A I.52
    «ramie' greggio (v.d. ex 5305)» -/
  | n52_ramie
  /-- @fonte tu_iva tab.A I.53
    «cotone in massa; cascami di cotone non pettinati ne' cardati (v.d. 5201 - 5202)» -/
  | n53_cotone
  /-- @fonte tu_iva tab.A I.54
    «canapa (cannabis sativa) greggia, macerata, stigliata, stoppa e cascami di canapa (v.d. ex 5302)» -/
  | n54_canapa
  /-- @fonte tu_iva tab.A I.55
    «abaca greggia; stoppa e cascami di abaca (v.d. ex 5305)» -/
  | n55_abaca
  /-- @fonte tu_iva tab.A I.56
    «sisal greggia (v.d. ex 5305)» -/
  | n56_sisal
  /-- @fonte tu_iva tab.A I.57
    «olio essenziale non deterpenato di mentha piperita (v.d. ex 3301).» -/
  | n57_olioMentaPiperita
  deriving DecidableEq, Repr

/-- Customs headings («v.d.») cited by each entry of parte I; `ex` marks a
partial heading. -/
def vociDoganaliI : VoceParteI → List VoceDoganale
  | .n1_cavalliAsiniMuli => [⟨101, false⟩]
  | .n2_boviniSuiniOviniCaprini => [⟨102, false⟩, ⟨103, false⟩, ⟨104, false⟩]
  | .n3_volatiliCortile => [⟨105, false⟩, ⟨207, true⟩]
  | .n4_conigliAltriAnimaliViviApiBachi => [⟨106, true⟩]
  | .n5_carniAnimaliN3N4 => [⟨207, true⟩, ⟨208, true⟩, ⟨210, true⟩]
  | .n6_grassoVolatili => [⟨209, true⟩, ⟨1501, true⟩]
  | .n7_pesciAcqueDolci .. => [⟨304, true⟩, ⟨305, true⟩]
  | .n8_crostaceiMolluschiAcqueDolci .. => [⟨306, true⟩, ⟨307, true⟩]
  | .n9_latteCremaFreschi => [⟨401, false⟩]
  | .n10_burroFormaggiLatticini => [⟨405, true⟩, ⟨406, false⟩]
  | .n11_uovaInGuscio => [⟨407, true⟩]
  | .n12_mieleNaturale => [⟨409, false⟩]
  | .n13_bulbiPianteVive => [⟨601, false⟩, ⟨602, false⟩]
  | .n14_fioriFogliame => [⟨603, true⟩, ⟨604, true⟩]
  | .n15_ortaggiFreschi => [⟨701, false⟩, ⟨702, false⟩, ⟨703, false⟩, ⟨704, false⟩, ⟨705, false⟩, ⟨706, false⟩, ⟨707, false⟩, ⟨708, false⟩, ⟨709, true⟩, ⟨711, true⟩]
  | .n16_tartufi .. => []
  | .n17_legumiSecchi => [⟨713, false⟩]
  | .n18_radiciManiocaTuberi => [⟨714, false⟩]
  | .n19_fruttaCommestibili => [⟨801, false⟩, ⟨802, false⟩, ⟨803, false⟩, ⟨804, false⟩, ⟨805, false⟩, ⟨806, false⟩, ⟨807, false⟩, ⟨808, false⟩, ⟨809, false⟩, ⟨810, false⟩, ⟨811, false⟩, ⟨812, false⟩, ⟨813, false⟩]
  | .n20_scorzeAgrumiMeloni .. => [⟨814, true⟩]
  | .n21_spezie => [⟨904, false⟩, ⟨905, false⟩, ⟨906, false⟩, ⟨907, false⟩, ⟨908, false⟩, ⟨909, false⟩, ⟨910, false⟩]
  | .n22_cereali .. => [⟨1001, false⟩, ⟨1002, false⟩, ⟨1003, false⟩, ⟨1004, false⟩, ⟨1005, false⟩, ⟨1006, true⟩, ⟨1007, false⟩, ⟨1008, false⟩]
  | .n23_semiFruttiOleosi .. => [⟨1201, true⟩, ⟨1202, true⟩, ⟨1203, true⟩, ⟨1204, true⟩, ⟨1205, true⟩, ⟨1206, true⟩, ⟨1207, true⟩]
  | .n24_semiSporeSementa => [⟨1209, false⟩]
  | .n25_barbabietoleZucchero => [⟨1212, true⟩]
  | .n26_radiciCicoria => [⟨1212, true⟩]
  | .n27_coniLuppolo => [⟨1210, false⟩]
  | .n28_pianteProfumeriaMedicina => [⟨1211, false⟩]
  | .n29_carrubeNoccioli => [⟨1212, true⟩]
  | .n30_pagliaLolla => [⟨1213, true⟩]
  | .n31_foraggi => [⟨1214, false⟩]
  | .n32_viminiCanneGiunchi => [⟨1401, true⟩, ⟨1404, true⟩]
  | .n33_alghe => [⟨1212, true⟩]
  | .n34_olioOlivaMorchie => [⟨1509, false⟩, ⟨1510, false⟩, ⟨1522, true⟩]
  | .n35_ceraApiGreggia => [⟨1521, true⟩]
  | .n36_mostiUve => [⟨2009, true⟩, ⟨2204, true⟩]
  | .n37_vini .. => [⟨2204, true⟩]
  | .n38_sidroIdromele => [⟨2206, true⟩]
  | .n39_acetoVino => [⟨2209, true⟩]
  | .n40_panelliSansa .. => [⟨2306, true⟩]
  | .n41_fecceVinoTartaro => [⟨2307, false⟩]
  | .n42_prodottiVegetaliNutrizioneAnimali => [⟨2308, true⟩]
  | .n43_tabacchiGreggi => [⟨2401, false⟩]
  | .n44_legnaArdere => [⟨4401, true⟩]
  | .n45_legnoRozzo => [⟨4403, true⟩]
  | .n46_legnoSquadrato .. => [⟨4403, true⟩]
  | .n47_sughero => [⟨4501, true⟩]
  | .n48_bozzoliBachi => [⟨5001, false⟩]
  | .n49_lane => [⟨5101, true⟩, ⟨5103, true⟩]
  | .n50_peli => [⟨5102, true⟩]
  | .n51_lino => [⟨5301, true⟩]
  | .n52_ramie => [⟨5305, true⟩]
  | .n53_cotone => [⟨5201, false⟩, ⟨5202, false⟩]
  | .n54_canapa => [⟨5302, true⟩]
  | .n55_abaca => [⟨5305, true⟩]
  | .n56_sisal => [⟨5305, true⟩]
  | .n57_olioMentaPiperita => [⟨3301, true⟩]

/-- Whether a product is listed in part I (entry conditions and exclusions
included). -/
def inParteI : VoceParteI → Bool
  | .n1_cavalliAsiniMuli => true
  | .n2_boviniSuiniOviniCaprini => true
  | .n3_volatiliCortile => true
  | .n4_conigliAltriAnimaliViviApiBachi => true
  | .n5_carniAnimaliN3N4 => true
  | .n6_grassoVolatili => true
  | .n7_pesciAcqueDolci salmoneOStorioneAffumicato acqueDolciOPiscicoltura =>
      !salmoneOStorioneAffumicato && acqueDolciOPiscicoltura
  | .n8_crostaceiMolluschiAcqueDolci acqueDolciOAllevamento => acqueDolciOAllevamento
  | .n9_latteCremaFreschi => true
  | .n10_burroFormaggiLatticini => true
  | .n11_uovaInGuscio => true
  | .n12_mieleNaturale => true
  | .n13_bulbiPianteVive => true
  | .n14_fioriFogliame => true
  | .n15_ortaggiFreschi => true
  | .n16_tartufi entroQuantitaStandardDM => entroQuantitaStandardDM
  | .n17_legumiSecchi => true
  | .n18_radiciManiocaTuberi => true
  | .n19_fruttaCommestibili => true
  | .n20_scorzeAgrumiMeloni congelate => !congelate
  | .n21_spezie => true
  | .n22_cereali risoPilatoBrillatoLucidatoSpezzato => !risoPilatoBrillatoLucidatoSpezzato
  | .n23_semiFruttiOleosi frantumati => !frantumati
  | .n24_semiSporeSementa => true
  | .n25_barbabietoleZucchero => true
  | .n26_radiciCicoria => true
  | .n27_coniLuppolo => true
  | .n28_pianteProfumeriaMedicina => true
  | .n29_carrubeNoccioli => true
  | .n30_pagliaLolla => true
  | .n31_foraggi => true
  | .n32_viminiCanneGiunchi => true
  | .n33_alghe => true
  | .n34_olioOlivaMorchie => true
  | .n35_ceraApiGreggia => true
  | .n36_mostiUve => true
  | .n37_vini liquorosoOAlcolizzato alcoleDecimiPctVol => !liquorosoOAlcolizzato && alcoleDecimiPctVol ≤ 220
  | .n38_sidroIdromele => true
  | .n39_acetoVino => true
  | .n40_panelliSansa morchie => !morchie
  | .n41_fecceVinoTartaro => true
  | .n42_prodottiVegetaliNutrizioneAnimali => true
  | .n43_tabacchiGreggi => true
  | .n44_legnaArdere => true
  | .n45_legnoRozzo => true
  | .n46_legnoSquadrato tropicale => !tropicale
  | .n47_sughero => true
  | .n48_bozzoliBachi => true
  | .n49_lane => true
  | .n50_peli => true
  | .n51_lino => true
  | .n52_ramie => true
  | .n53_cotone => true
  | .n54_canapa => true
  | .n55_abaca => true
  | .n56_sisal => true
  | .n57_olioMentaPiperita => true

/-- @fonte tu_iva tab.A I.nota
«(**) Per le cessioni dei prodotti agricoli e ittici indicati in tale parte della
tabella, effettuate dai produttori agricoli e ittici di cui all'articolo 133, si
applicano le aliquote corrispondenti a quelle di compensazione forfettaria
stabilite dal decreto ministeriale emanato a norma del comma 1 del citato
articolo.»
Rate on a sale of a part I product by an art. 133 producer: the compensation
percentage of the product's group (set by decree, an input); `none` when the
note does not apply (not a part I product, or not an art. 133 producer). -/
def aliquotaProduttoreAgricolo (v : VoceParteI) (produttoreArt133 : Bool)
    (percentualeCompensazione : Int) : Option Int :=
  if inParteI v && produttoreArt133 then some percentualeCompensazione else none

theorem parteI_vino_22 : inParteI (.n37_vini false 220) = true ∧ inParteI (.n37_vini false 221) = false := by decide
theorem parteI_pesci_mare : inParteI (.n7_pesciAcqueDolci false false) = false ∧
    inParteI (.n7_pesciAcqueDolci false true) = true := by decide
theorem parteI_tartufi : inParteI (.n16_tartufi false) = false := by decide
theorem parteI_cavalli_voce : vociDoganaliI .n1_cavalliAsiniMuli = [⟨101, false⟩] := by decide
theorem parteI_nota : aliquotaProduttoreAgricolo .n12_mieleNaturale true 10 = some 10 ∧
    aliquotaProduttoreAgricolo .n12_mieleNaturale false 10 = none := by decide

end LeanLeggi.Codice.Iva.Allegati
