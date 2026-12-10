import LeanLeggi.Codice.Base
/-!
# TU imposte sui redditi — Allegato F (art. 364 c. 3 a))
«Beni immateriali (software, sistemi, piattaforme, applicazioni, algoritmi e
modelli digitali) funzionali alla trasformazione digitale delle imprese».

Item numbering: the lettere of the text (a … gg), and `dd.1`… for the
numbered sub-entries of dd), ee), ff). The descriptions cannot be structured
further: each entry is a constructor, quoted (abridged) in its docstring.
-/
namespace LeanLeggi.Codice.ImposteRedditi.Allegati

/-- The entries of Allegato F. -/
inductive VoceF
  /-- @fonte tu_imposte_redditi all.F a
  «software, sistemi, piattaforme e applicazioni per la progettazione,
  definizione/qualificazione dei requisiti, delle funzionalita', delle
  prestazioni e produzione di manufatti, in grado di permettere la
  progettazione, la modellazione 3D, la simulazione, la sperimentazione, la
  prototipazione e la verifica simultanea del processo …» -/
  | a
  /-- @fonte tu_imposte_redditi all.F b
  «software, sistemi, piattaforme e applicazioni per la progettazione e la ri-
  progettazione dei sistemi produttivi che tengano conto dei flussi dei
  materiali e delle informazioni;» -/
  | b
  /-- @fonte tu_imposte_redditi all.F c
  «software, sistemi, piattaforme e applicazioni di supporto alle decisioni in
  grado di acquisire e interpretare dati e/o immagini, sfruttando capacita'
  computazionali on premise, su cloud e su dispositivi edge, anche da fonti
  eterogenee, analizzati dal campo e visualizzare agli operatori …» -/
  | c
  /-- @fonte tu_imposte_redditi all.F d
  «software, sistemi, piattaforme e applicazioni per la gestione e il
  coordinamento della produzione con elevate caratteristiche di integrazione
  delle attivita' di servizio, come la logistica di fabbrica e la manutenzione
  (quali ad esempio sistemi di comunicazione intrafabbrica, bus di
  campo/fieldbus, …» -/
  | d
  /-- @fonte tu_imposte_redditi all.F e
  «software, sistemi, piattaforme e applicazioni per il monitoraggio e
  controllo delle condizioni di lavoro delle macchine e dei sistemi di
  produzione interfacciati con i sistemi informativi di fabbrica e/o con
  soluzioni cloud;» -/
  | e
  /-- @fonte tu_imposte_redditi all.F f
  «software, sistemi, piattaforme e applicazioni di realta' estesa
  (AR/VR/MR/XR) per lo studio realistico di componenti e operazioni (ad
  esempio di assemblaggio), sia in contesti immersivi o solo visuali;» -/
  | f
  /-- @fonte tu_imposte_redditi all.F g
  «software, sistemi, piattaforme e applicazioni di reverse modeling and
  engineering per la ricostruzione virtuale di contesti reali;» -/
  | g
  /-- @fonte tu_imposte_redditi all.F h
  «software, sistemi, piattaforme e applicazioni in grado di comunicare e
  condividere dati e informazioni sia tra loro che con l'ambiente e gli attori
  circostanti (Industrial Internet of Things) grazie ad una rete di sensori
  intelligenti interconnessi, incluse soluzioni di Edge …» -/
  | h
  /-- @fonte tu_imposte_redditi all.F i
  «software, sistemi, piattaforme e applicazioni per il dispatching delle
  attivita' e l'instradamento dei prodotti nei sistemi produttivi;» -/
  | i
  /-- @fonte tu_imposte_redditi all.F l
  «software, sistemi, piattaforme e applicazioni per la gestione della qualita'
  a livello di sistema produttivo e dei relativi processi;» -/
  | l
  /-- @fonte tu_imposte_redditi all.F m
  «software, sistemi, piattaforme e applicazioni per l'accesso a un insieme
  virtualizzato, condiviso e configurabile di risorse a supporto di processi
  produttivi e di gestione della produzione e/o della supply chain (cloud
  computing);» -/
  | m
  /-- @fonte tu_imposte_redditi all.F n
  «software, sistemi, piattaforme e applicazioni per industrial analytics
  dedicati al trattamento ed all'elaborazione dei big data provenienti dalla
  sensoristica IoT applicata in ambito industriale (Data Analytics &
  Visualization, Simulation e Forecasting);» -/
  | n
  /-- @fonte tu_imposte_redditi all.F o
  «software, sistemi, piattaforme e applicazioni di artificial intelligence &
  machine learning che consentono alle macchine di mostrare un'abilita' e/o
  attivita' intelligente in campi specifici a garanzia della qualita' del
  processo produttivo e del funzionamento affidabile del macchinario e/o
  dell'impianto;» -/
  | o
  /-- @fonte tu_imposte_redditi all.F p
  «software, sistemi, piattaforme e applicazioni per la produzione
  automatizzata e intelligente, caratterizzata da elevata capacita' cognitiva,
  interazione e adattamento al contesto, autoapprendimento e
  riconfigurabilita' (cybersystem);» -/
  | p
  /-- @fonte tu_imposte_redditi all.F q
  «software, sistemi, piattaforme e applicazioni per l'utilizzo lungo le linee
  produttive di robot, robot collaborativi e macchine intelligenti per la
  sicurezza e la salute dei lavoratori, la qualita' dei prodotti finali e la
  manutenzione predittiva;» -/
  | q
  /-- @fonte tu_imposte_redditi all.F r
  «software, sistemi, piattaforme e applicazioni per la gestione della realta'
  estesa tramite device, wearable e sensori;» -/
  | r
  /-- @fonte tu_imposte_redditi all.F s
  «software, sistemi, piattaforme e applicazioni per dispositivi e nuove
  interfacce tra uomo e macchina che consentano l'acquisizione, la
  veicolazione e l'elaborazione di informazioni in formato vocale, visuale e
  tattile;» -/
  | s
  /-- @fonte tu_imposte_redditi all.F t
  «software, sistemi, piattaforme e applicazioni per l'intelligenza degli
  impianti per la gestione intelligente dell'energia a livello di unita'
  operativa, inclusi: ottimizzazione dei consumi, integrazione di impianti di
  produzione e accumulo, bilanciamento dei carichi, energy dashboarding,
  monitoraggio della qualita' dell'energia (power …» -/
  | t
  /-- @fonte tu_imposte_redditi all.F u
  «software, sistemi, piattaforme e applicazioni per la protezione di reti,
  dati, programmi, macchine e impianti da attacchi, danni e accessi non
  autorizzati (cybersecurity), incluse funzionalita' di monitoraggio continuo,
  rilevamento anomalie (observability), risposta automatizzata (detection and
  response) e gestione del ciclo …» -/
  | u
  /-- @fonte tu_imposte_redditi all.F v
  «software, sistemi, piattaforme e applicazioni di virtual industrialization e
  Digital Twin che, simulando virtualmente il nuovo ambiente e caricando le
  informazioni sui sistemi cyberfisici al termine di tutte le verifiche,
  consentono di evitare ore di test e di fermi macchina …» -/
  | v
  /-- @fonte tu_imposte_redditi all.F z
  «sistemi di gestione della supply chain finalizzata anche al drop-shipping
  per e-commerce;» -/
  | z
  /-- @fonte tu_imposte_redditi all.F aa
  «software e servizi digitali per fruizioni immersive, interattive o
  partecipative, ricostruzioni 3D, realta' estesa;» -/
  | aa
  /-- @fonte tu_imposte_redditi all.F bb
  «software, piattaforme e applicazioni per la gestione e coordinamento della
  logistica con elevata integrazione dei servizi (ad esempio logistica di
  fabbrica, movimentazione, spedizione, catena di fornitura);» -/
  | bb
  /-- @fonte tu_imposte_redditi all.F cc
  «sistemi EMS per gestione energetica di sito, microgrid e integrazione
  FER/accumuli (efficienza, peak-shaving, demand-response);» -/
  | cc
  /-- @fonte tu_imposte_redditi all.F dd.1
  «software, sistemi, piattaforme e applicazioni di intelligenza artificiale
  generativa, inclusi modelli linguistici di grandi dimensioni (Large Language
  Models), per la generazione automatizzata di contenuti, documentazione
  tecnica, codice e supporto ai processi decisionali;»
  @fonte tu_imposte_redditi all.F dd
  «dd) software, sistemi, piattaforme, applicazioni, algoritmi e modelli
  digitali di intelligenza artificiale avanzata:» -/
  | dd1
  /-- @fonte tu_imposte_redditi all.F dd.2
  «software, sistemi e piattaforme di intelligenza artificiale autonoma
  (Agentic AI) in grado di eseguire task complessi, orchestrare flussi di
  lavoro e operare con capacita' decisionale automatizzata nei processi
  operativi;» -/
  | dd2
  /-- @fonte tu_imposte_redditi all.F dd.3
  «piattaforme per la gestione del ciclo di vita dei modelli di intelligenza
  artificiale (MLOps), inclusi sistemi di versionamento, monitoraggio delle
  prestazioni, aggiornamento continuo e deployment in ambiente operativo;» -/
  | dd3
  /-- @fonte tu_imposte_redditi all.F dd.4
  «software e algoritmi di intelligenza artificiale per la manutenzione
  predittiva, in grado di anticipare guasti, ottimizzare gli interventi
  manutentivi e prevedere il ciclo di vita dei componenti;» -/
  | dd4
  /-- @fonte tu_imposte_redditi all.F dd.5
  «software e piattaforme di Process Mining per l'analisi automatica, la
  mappatura e l'ottimizzazione dei processi aziendali a partire dai dati di
  sistema.» -/
  | dd5
  /-- @fonte tu_imposte_redditi all.F ee.1
  «software, sistemi e piattaforme per il calcolo, il monitoraggio e
  l'ottimizzazione dell'impronta carbonica di prodotti e processi (Carbon
  Footprint), per l'analisi del ciclo di vita (LCA - Life Cycle Assessment) e
  per la gestione delle prestazioni ESG;»
  @fonte tu_imposte_redditi all.F ee
  «ee) software, sistemi, piattaforme e applicazioni per la sostenibilita' e la
  transizione ecologica:» -/
  | ee1
  /-- @fonte tu_imposte_redditi all.F ee.2
  «piattaforme per la realizzazione e gestione del Passaporto Digitale del
  Prodotto (Digital Product Passport) per la tracciabilita', la circolarita' e
  la conformita' ai requisiti di sostenibilita' di filiera, integrate con i
  sistemi PLM, ERP e MES;» -/
  | ee2
  /-- @fonte tu_imposte_redditi all.F ee.3
  «software e piattaforme per la gestione dei rifiuti, l'economia circolare e
  l'ottimizzazione del fine vita di prodotti e materiali (End of Line).» -/
  | ee3
  /-- @fonte tu_imposte_redditi all.F ff.1
  «software, sistemi e piattaforme per la realizzazione di ecosistemi basati
  sui dati (data spaces), conformi agli standard europei (es. IDS-RAM), per lo
  scambio sicuro e sovrano di informazioni tra partner di filiera;»
  @fonte tu_imposte_redditi all.F ff
  «ff) software, sistemi, piattaforme e applicazioni per l'interoperabilita' e
  la gestione dei dati:» -/
  | ff1
  /-- @fonte tu_imposte_redditi all.F ff.2
  «software, sistemi e piattaforme per la convergenza e l'integrazione dei
  sistemi IT (Information Technology) e OT (Operational Technology);» -/
  | ff2
  /-- @fonte tu_imposte_redditi all.F gg
  «piattaforme low-code e no-code per lo sviluppo rapido di applicazioni
  industriali, dashboard operative e automazioni di processo.» -/
  | gg
  deriving DecidableEq, Repr

/-- All entries, in the order of the annex. -/
def vociF : List VoceF := [.a, .b, .c, .d, .e, .f, .g, .h, .i, .l, .m, .n, .o, .p, .q, .r, .s, .t, .u, .v, .z, .aa, .bb, .cc, .dd1, .dd2, .dd3, .dd4, .dd5, .ee1, .ee2, .ee3, .ff1, .ff2, .gg]

theorem vociF_numero : vociF.length = 35 := by decide

/-- An intangible good: the Allegato F entry it corresponds to, if any. -/
structure BeneImmateriale where
  voce : Option VoceF
  deriving DecidableEq, Repr

/-- Inclusion in the list of Allegato F. -/
def inAllegatoF (b : BeneImmateriale) : Bool := b.voce.isSome

end LeanLeggi.Codice.ImposteRedditi.Allegati
