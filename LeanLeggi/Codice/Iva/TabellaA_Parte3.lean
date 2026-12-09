import LeanLeggi.Codice.Iva.TabelleBCD
/-!
# TU IVA (D.Lgs. 10/2026), Tabella A, parte III — beni e servizi al 5 per cento
-/
namespace LeanLeggi.Codice.Iva.Allegati
open LeanLeggi.Codice

/-- The letters of art. 37 c. 1 named by parte III, n. 1). -/
inductive LetteraArt37III1 | t | u | v | z | ee
  deriving DecidableEq, Repr

/-- Who renders the service of parte III, n. 1). -/
inductive PrestatoreIII1
  /-- cooperative sociali e loro consorzi -/
  | cooperativaSociale
  /-- imprese sociali costituite nelle forme di cui al libro V, titolo V, c.c. -/
  | impresaSocialeSocietaria
  | altro
  deriving DecidableEq, Repr

/-- Health goods listed in parte III, n. 4). -/
inductive DispositivoIII4
  | ventilatoriPolmonari | monitorMultiparametrico | pompeInfusionaliPeristaltiche | tubiEndotracheali
  | caschiCPAP | mascherineVentilazioneNonInvasiva | sistemiAspirazione | umidificatori | laringoscopi
  | strumentazioneAccessoVascolare | aspiratoreElettrico | centraleMonitoraggio | ecotomografoPortatile
  | elettrocardiografo | tomografoComputerizzato | mascherineChirurgiche | mascherineFfp2Ffp3
  /-- gloves (latex, vinyl, nitrile), visors and goggles, suits, overshoes, caps,
  waterproof and surgical gowns -/
  | abbigliamentoProtettivo
  | termometri | detergentiDisinfettantiMani | dispenserDisinfettanti | soluzioneIdroalcolica
  | perossido3PerCento | carrelliEmergenza | estrattoriRNA | diagnosticaCovid19 | tamponi | provetteSterili
  | attrezzatureOspedaliCampo
  deriving DecidableEq, Repr


/-- Entries of tabella A, parte III: one constructor per numbered entry. -/
inductive VoceParteIII
  /-- @fonte tu_iva tab.A III.1
    «Le prestazioni di cui all'articolo 37, comma 1, lettere t), u), v), z) ed ee) rese in favore dei soggetti indicati nella stessa lettera ee) da cooperative sociali e loro consorzi e dalle imprese sociali costituite nelle forme di cui al libro V, titolo V, del …»
    Services of art. 37 c. 1 t), u), v), z), ee) (the constructor fixes the letter), for the persons of letter ee), by social cooperatives and their consortia or by social enterprises in company form. -/
  | n1_prestazioniSocioSanitarieCoop (lettera : LetteraArt37III1) (inFavoreSoggettiLetteraEE : Bool) (prestatore : PrestatoreIII1)
  /-- @fonte tu_iva tab.A III.2
    «basilico, rosmarino e salvia, freschi, origano a rametti o sgranato, destinati all'alimentazione; piante allo stato vegetativo di basilico, rosmarino e salvia (v. d. ex 1211)» -/
  | n2_basilicoRosmarinoSalviaOrigano
  /-- @fonte tu_iva tab.A III.3
    «prestazioni di trasporto urbano di persone effettuate mediante mezzi di trasporto abilitati ad eseguire servizi di trasporto marittimo, lacuale, fluviale e lagunare» -/
  | n3_trasportoUrbanoViaAcqua
  /-- @fonte tu_iva tab.A III.4
    «Ventilatori polmonari per terapia intensiva e subintensiva; monitor multiparametrico anche da trasporto; pompe infusionali per farmaci e pompe peristaltiche per nutrizione enterale; tubi endotracheali; caschi per ventilazione a pressione positiva continua; …»
    The listed devices are enumerated in `DispositivoIII4`. -/
  | n4_dispositiviSanitariCovid (d : DispositivoIII4)
  /-- @fonte tu_iva tab.A III.5
    «tartufi freschi o refrigerati» -/
  | n5_tartufiFreschiRefrigerati
  /-- @fonte tu_iva tab.A III.6
    «erogazione di corsi di attivita' sportiva invernale e alpinistica, come individuate, rispettivamente, dalle Federazioni di sport invernali riconosciute dal Comitato Olimpico Nazionale Italiano e dall' articolo 2, comma 1, lettera c), della legge 2 gennaio …»
    «nella misura in cui tali corsi non siano esenti»; art. 169 c. 1 ddd) adds a transitional limit. -/
  | n6_corsiSportInvernaliAlpinismo (impartitiDaIscrittiAlbi esente : Bool)
  /-- @fonte tu_iva tab.A III.7
    «cavalli vivi destinati a finalita' diverse da quelle alimentari per cessioni che avvengono entro il 31 dicembre dell'anno successivo a quello della nascita.»
    Sale «entro il 31 dicembre dell'anno successivo a quello della nascita». -/
  | n7_cavalliNonAlimentari (annoNascita annoCessione : Nat)
  /-- @fonte tu_iva tab.A III.8
    «oggetti d'arte, di antiquariato, da collezione di cui alle lettere a), b) e c) della tabella D, a condizione che non si applichi il regime speciale per i rivenditori di beni usati, di oggetti d'arte, di antiquariato o da collezione di cui all'articolo 143 del …» -/
  | n8_oggettiArteAntiquariatoCollezione (o : OggettoTabellaD) (regimeMargineArt143 : Bool)
  deriving DecidableEq, Repr

/-- Customs headings («v.d.») cited by each entry of parte III; `ex` marks a
partial heading. -/
def vociDoganaliIII : VoceParteIII → List VoceDoganale
  | .n1_prestazioniSocioSanitarieCoop .. => []
  | .n2_basilicoRosmarinoSalviaOrigano => [⟨1211, true⟩]
  | .n3_trasportoUrbanoViaAcqua => []
  | .n4_dispositiviSanitariCovid .. => []
  | .n5_tartufiFreschiRefrigerati => []
  | .n6_corsiSportInvernaliAlpinismo .. => []
  | .n7_cavalliNonAlimentari .. => []
  | .n8_oggettiArteAntiquariatoCollezione .. => []

/-- Rate of an entry of parte III: 5 %, if the entry's conditions hold
(art. 34 c. 2). -/
def aliquotaParteIII : VoceParteIII → Option Int
  | .n1_prestazioniSocioSanitarieCoop _ inFavoreSoggettiLetteraEE prestatore => if inFavoreSoggettiLetteraEE && prestatore != .altro then some 5 else none
  | .n2_basilicoRosmarinoSalviaOrigano => some 5
  | .n3_trasportoUrbanoViaAcqua => some 5
  | .n4_dispositiviSanitariCovid _ => some 5
  | .n5_tartufiFreschiRefrigerati => some 5
  | .n6_corsiSportInvernaliAlpinismo impartitiDaIscrittiAlbi esente => if impartitiDaIscrittiAlbi && !esente then some 5 else none
  | .n7_cavalliNonAlimentari annoNascita annoCessione => if annoCessione ≤ annoNascita + 1 then some 5 else none
  | .n8_oggettiArteAntiquariatoCollezione o regimeMargineArt143 => if inTabellaD o && !regimeMargineArt143 then some 5 else none

theorem parteIII_cavalli : aliquotaParteIII (.n7_cavalliNonAlimentari 2025 2026) = some 5 ∧
    aliquotaParteIII (.n7_cavalliNonAlimentari 2025 2027) = none := by decide
theorem parteIII_arte : aliquotaParteIII (.n8_oggettiArteAntiquariatoCollezione (.c_antiquariato 150) false) = some 5 ∧
    aliquotaParteIII (.n8_oggettiArteAntiquariatoCollezione (.c_antiquariato 150) true) = none := by decide
theorem parteIII_coop : aliquotaParteIII (.n1_prestazioniSocioSanitarieCoop .ee true .cooperativaSociale) = some 5 ∧
    aliquotaParteIII (.n1_prestazioniSocioSanitarieCoop .ee true .altro) = none := by decide

end LeanLeggi.Codice.Iva.Allegati
