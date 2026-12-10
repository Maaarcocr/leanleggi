import LeanLeggi.Codice.ImposteRedditi.AllegatoF
import LeanLeggi.Codice.ImposteRedditi.Art361_370
/-!
# TU imposte sui redditi — Allegato E (art. 364 c. 3 a))
«Beni funzionali alla trasformazione tecnologica e digitale delle imprese
secondo il paradigma «4.0»»: tangible goods in four groups.

Item numbering: `I.a` … `IV.3.c` for the lettere; `I.componentistica` for the
paragraph «Costituiscono, inoltre, …» of group I; `I.caratteristiche` and
`I.cyberfisici` for the two lists of required characteristics of the group I
machines; `IV.destinazione` and `IV.esclusioni` for the two closing paragraphs
of group IV. The descriptions of the goods cannot be structured further: each
entry is a constructor, quoted (abridged) in its docstring.

The art. 364 c. 3 wiring (Allegati E and F) is at the end of this file.
-/
namespace LeanLeggi.Codice.ImposteRedditi.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.ParteD

/-- The entries of Allegato E (groups I–IV). -/
inductive VoceE
  /-- @fonte tu_imposte_redditi all.E I.a
  «macchine utensili per asportazione;» -/
  | I_a
  /-- @fonte tu_imposte_redditi all.E I.b
  «macchine utensili operanti con laser e altri processi a flusso di energia
  (ad esempio, plasma, waterjet, fascio di elettroni), elettroerosione,
  processi elettrochimici;» -/
  | I_b
  /-- @fonte tu_imposte_redditi all.E I.c
  «macchine e impianti per la realizzazione di prodotti mediante la
  trasformazione dei materiali e delle materie prime;» -/
  | I_c
  /-- @fonte tu_imposte_redditi all.E I.d
  «macchine utensili per la deformazione plastica dei metalli e altri
  materiali;» -/
  | I_d
  /-- @fonte tu_imposte_redditi all.E I.e
  «macchine utensili per l'assemblaggio, la giunzione e la saldatura;» -/
  | I_e
  /-- @fonte tu_imposte_redditi all.E I.f
  «macchine per il confezionamento e l'imballaggio;» -/
  | I_f
  /-- @fonte tu_imposte_redditi all.E I.g
  «macchine utensili di de-produzione e riconfezionamento per recuperare
  materiali e funzioni da scarti industriali e prodotti di ritorno a fine vita
  (ad esempio macchine per il disassemblaggio, la separazione, la
  frantumazione, il recupero chimico);» -/
  | I_g
  /-- @fonte tu_imposte_redditi all.E I.h
  «robot, robot collaborativi e sistemi multi-robo;» -/
  | I_h
  /-- @fonte tu_imposte_redditi all.E I.i
  «macchine utensili e sistemi per il conferimento o la modifica delle
  caratteristiche superficiali dei prodotti o la funzionalizzazione delle
  superfici;» -/
  | I_i
  /-- @fonte tu_imposte_redditi all.E I.l
  «macchine per la manifattura additiva utilizzate in ambito industriale;» -/
  | I_l
  /-- @fonte tu_imposte_redditi all.E I.m
  «macchine, anche motrici e operatrici, strumenti e dispositivi per il carico
  e lo scarico, la movimentazione, la pesatura e la cernita automatica dei
  pezzi, dispositivi di sollevamento e manipolazione automatizzati, AGV e
  sistemi di convogliamento e movimentazione flessibili, e/o dotati …» -/
  | I_m
  /-- @fonte tu_imposte_redditi all.E I.n
  «impianti tecnologici necessari a garantire le condizioni ambientali e
  operative dei processi produttivi (sistemi HVAC, ventilazione, sistemi di
  umidificazione/deumidificazione);» -/
  | I_n
  /-- @fonte tu_imposte_redditi all.E I.o
  «magazzini automatizzati interconnessi ai sistemi gestionali di fabbrica.» -/
  | I_o
  /-- @fonte tu_imposte_redditi all.E I.componentistica
  «Costituiscono, inoltre, beni funzionali alla trasformazione tecnologica e/o
  digitale delle imprese secondo il paradigma «4.0» i dispositivi, la
  strumentazione e la componentistica intelligente per l'integrazione, la
  sensorizzazione e/o l'interconnessione e il controllo automatico dei
  processi utilizzati anche nell'ammodernamento o nel …» -/
  | I_componentistica
  /-- @fonte tu_imposte_redditi all.E II.a
  «sistemi di misura a coordinate e no (a contatto, non a contatto, multi-
  sensore o basati su tomografia computerizzata tridimensionale) e relativa
  strumentazione per la verifica dei requisiti micro e macro geometrici di
  prodotto per qualunque livello di scala dimensionale (dalla …» -/
  | II_a
  /-- @fonte tu_imposte_redditi all.E II.b
  «altri sistemi di monitoraggio in process per assicurare e tracciare la
  qualita' del prodotto o del processo produttivo e che consentono di
  qualificare i processi di produzione in maniera documentabile e connessa al
  sistema informativo di fabbrica;» -/
  | II_b
  /-- @fonte tu_imposte_redditi all.E II.c
  «sistemi per l'ispezione e la caratterizzazione dei materiali (ad esempio
  macchine di prova materiali, macchine per il collaudo dei prodotti
  realizzati, sistemi per prove o collaudi non distruttivi, tomografia) in
  grado di verificare le caratteristiche dei materiali in ingresso o …» -/
  | II_c
  /-- @fonte tu_imposte_redditi all.E II.d
  «dispositivi intelligenti per il test delle polveri metalliche e sistemi di
  monitoraggio in continuo che consentono di qualificare i processi di
  produzione mediante tecnologie additive;» -/
  | II_d
  /-- @fonte tu_imposte_redditi all.E II.e
  «sistemi intelligenti e connessi di marcatura e tracciabilita' dei lotti
  produttivi e/o dei singoli prodotti (ad esempio RFID - Radio Frequency
  Identification);» -/
  | II_e
  /-- @fonte tu_imposte_redditi all.E II.f
  «sistemi di monitoraggio e controllo delle condizioni di lavoro delle
  macchine (ad esempio, forze, coppia e potenza di lavorazione; usura
  tridimensionale degli utensili a bordo macchina; stato di componenti o
  sotto-insiemi delle macchine) e dei sistemi di produzione interfacciati con
  …» -/
  | II_f
  /-- @fonte tu_imposte_redditi all.E II.g
  «strumenti e dispositivi per l'etichettatura, l'identificazione o la
  marcatura automatica dei prodotti, con collegamento con il codice e la
  matricola del prodotto stesso in modo da consentire ai manutentori di
  monitorare la costanza delle prestazioni dei prodotti nel tempo e …» -/
  | II_g
  /-- @fonte tu_imposte_redditi all.E II.h
  «componenti, sistemi e soluzioni intelligenti per la gestione dell'energia
  (compresa la produzione di energia esclusivamente asservita al processo
  produttivo), l'utilizzo efficiente e il monitoraggio dei consumi energetici
  e idrici e per la riduzione delle emissioni;» -/
  | II_h
  /-- @fonte tu_imposte_redditi all.E II.i
  «filtri e sistemi di trattamento e recupero di acqua, aria, olio, sostanze
  chimiche, polveri con sistemi di segnalazione dell'efficienza filtrante e
  della presenza di anomalie o sostanze aliene al processo o pericolose,
  integrate con il sistema di fabbrica e in …» -/
  | II_i
  /-- @fonte tu_imposte_redditi all.E II.l
  «sistemi basati sull'acquisizione di immagini e/o di altri elementi
  diagnostici, anche mediante algoritmi di intelligenza artificiale, per
  l'identificazione automatica di non conformita' rispetto alle specifiche di
  prodotto o di processo.» -/
  | II_l
  /-- @fonte tu_imposte_redditi all.E III.a
  «banchi e postazioni di lavoro dotati di soluzioni ergonomiche in grado di
  adattarli in maniera automatizzata alle caratteristiche fisiche degli
  operatori (ad esempio caratteristiche biometriche, eta', presenza di
  disabilita');» -/
  | III_a
  /-- @fonte tu_imposte_redditi all.E III.b
  «sistemi per il sollevamento/traslazione di parti pesanti o oggetti esposti
  ad alte temperature in grado di agevolare in maniera
  intelligente/robotizzata/interattiva il compito dell'operatore inclusi
  esoscheletri e ausili per il supporto ergonomico;» -/
  | III_b
  /-- @fonte tu_imposte_redditi all.E III.c
  «dispositivi wearable, apparecchiature di comunicazione tra
  operatore/operatori e sistema produttivo, dispositivi di realta' estesa
  (AR/VR/MR/XR);» -/
  | III_c
  /-- @fonte tu_imposte_redditi all.E III.d
  «interfacce uomo-macchina (HMI) intelligenti che coadiuvano l'operatore a
  fini di sicurezza ed efficienza delle operazioni di lavorazione,
  manutenzione, logistica;» -/
  | III_d
  /-- @fonte tu_imposte_redditi all.E III.e
  «sistemi intelligenti per l'interazione con il cliente, quali totem
  interattivi, camerini digitali, sistemi di selfcheckout e vetrine
  interconnesse, dotati di capacita' di acquisizione, elaborazione dati e
  integrazione con i sistemi gestionali.» -/
  | III_e
  /-- @fonte tu_imposte_redditi all.E IV.1.a
  «infrastrutture di calcolo ad alte prestazioni (High Performance Computing -
  HPC) per l'addestramento, l'ottimizzazione e l'esecuzione di modelli di
  intelligenza artificiale e per la simulazione di processi produttivi
  complessi, inclusi cluster di calcolo, server GPU e sistemi di accelerazione
  hardware …» -/
  | IV_1_a
  /-- @fonte tu_imposte_redditi all.E IV.1.b
  «dispositivi e sistemi di edge computing industriale per l'elaborazione
  locale dei dati, l'esecuzione di applicazioni di intelligenza artificiale in
  tempo reale e la riduzione della latenza nei processi operativi, inclusi
  gateway IoT intelligenti, edge server e dispositivi di elaborazione
  embedded;» -/
  | IV_1_b
  /-- @fonte tu_imposte_redditi all.E IV.1.c
  «macchine e sistemi per l'addestramento, l'ottimizzazione e l'utilizzo di
  reti neurali, modelli linguistici e altri sistemi di intelligenza
  artificiale applicati ai processi produttivi e operativi, incluse
  workstation specializzate e appliance per machine learning;» -/
  | IV_1_c
  /-- @fonte tu_imposte_redditi all.E IV.1.d
  «sistemi di storage enterprise ad alte prestazioni per la gestione di big
  data industriali, data lake e dataset per l'addestramento di modelli di
  intelligenza artificiale, con caratteristiche di ridondanza, scalabilita' e
  integrazione con i sistemi di fabbrica.» -/
  | IV_1_d
  /-- @fonte tu_imposte_redditi all.E IV.2.a
  «reti 5G private (Non-Public Network - NPN) per comunicazioni industriali a
  bassa latenza e alta affidabilita', inclusi componenti core, unita' radio
  (RAN) e sistemi di gestione, conformi agli standard 3GPP;» -/
  | IV_2_a
  /-- @fonte tu_imposte_redditi all.E IV.2.b
  «infrastrutture Wi-Fi di classe enterprise e industriale (Wi-Fi 6/6E/7) per
  ambienti produttivi e operativi, con funzionalita' di roaming, gestione
  centralizzata e integrazione con i sistemi di fabbrica;» -/
  | IV_2_b
  /-- @fonte tu_imposte_redditi all.E IV.2.c
  «sistemi di sincronizzazione temporale di precisione (PTP - IEEE 1588, TSN -
  Time Sensitive Networking) per applicazioni industriali real-time e
  deterministiche, inclusi grandmaster clock, boundary clock e switch TSN;» -/
  | IV_2_c
  /-- @fonte tu_imposte_redditi all.E IV.2.d
  «infrastrutture di rete industriale per la convergenza IT-OT, inclusi switch
  managed industriali, router e gateway per protocolli industriali (OPC UA,
  MQTT, Modbus), backbone in fibra ottica per ambienti produttivi;» -/
  | IV_2_d
  /-- @fonte tu_imposte_redditi all.E IV.2.e
  «piattaforme e infrastrutture di Multi-access Edge Computing (MEC) conformi
  agli standard ETSI, per l'erogazione di servizi a bassa latenza in
  prossimita' dei dispositivi industriali.» -/
  | IV_2_e
  /-- @fonte tu_imposte_redditi all.E IV.3.a
  «appliance e sistemi hardware per la cybersecurity industriale, inclusi
  firewall industriali, sistemi di intrusion detection/prevention (IDS/IPS)
  per reti OT, e soluzioni di segmentazione di rete conformi allo standard IEC
  62443;» -/
  | IV_3_a
  /-- @fonte tu_imposte_redditi all.E IV.3.b
  «sistemi hardware per la protezione degli endpoint industriali, inclusi
  dispositivi per il controllo degli accessi, la cifratura delle comunicazioni
  e la gestione delle identita' macchina-macchina in ambienti OT;» -/
  | IV_3_b
  /-- @fonte tu_imposte_redditi all.E IV.3.c
  «infrastrutture per il backup, il disaster recovery e la continuita'
  operativa dei sistemi di fabbrica, inclusi sistemi di replica dei dati,
  soluzioni di failover automatico e architetture ridondate per applicazioni
  mission-critical.» -/
  | IV_3_c
  deriving DecidableEq, Repr

/-- All entries, in the order of the annex. -/
def vociE : List VoceE := [.I_a, .I_b, .I_c, .I_d, .I_e, .I_f, .I_g, .I_h, .I_i, .I_l, .I_m, .I_n, .I_o, .I_componentistica, .II_a, .II_b, .II_c, .II_d, .II_e, .II_f, .II_g, .II_h, .II_i, .II_l, .III_a, .III_b, .III_c, .III_d, .III_e, .IV_1_a, .IV_1_b, .IV_1_c, .IV_1_d, .IV_2_a, .IV_2_b, .IV_2_c, .IV_2_d, .IV_2_e, .IV_3_a, .IV_3_b, .IV_3_c]

/-- The group (I–IV) of an entry. -/
def gruppoE : VoceE → Nat
  | .I_a | .I_b | .I_c | .I_d | .I_e | .I_f | .I_g | .I_h | .I_i | .I_l | .I_m | .I_n | .I_o | .I_componentistica => 1
  | .II_a | .II_b | .II_c | .II_d | .II_e | .II_f | .II_g | .II_h | .II_i | .II_l => 2
  | .III_a | .III_b | .III_c | .III_d | .III_e => 3
  | .IV_1_a | .IV_1_b | .IV_1_c | .IV_1_d | .IV_2_a | .IV_2_b | .IV_2_c | .IV_2_d | .IV_2_e | .IV_3_a | .IV_3_b | .IV_3_c => 4

/-- The machines «sopra citate» of group I, lettere a)–o). -/
def macchinaGruppoI : VoceE → Bool
  | .I_a | .I_b | .I_c | .I_d | .I_e | .I_f | .I_g | .I_h | .I_i | .I_l | .I_m | .I_n | .I_o => true
  | _ => false

/-- What a group IV good is functionally intended for (closing paragraph of
group IV). -/
inductive DestinazioneIV
  /-- «all'esecuzione di software, piattaforme o applicazioni di cui
  all'allegato F» -/
  | softwareAllegatoF (voce : VoceF)
  /-- «al supporto operativo di beni di cui ai gruppi primo, secondo e terzo
  del presente allegato» -/
  | supportoBeniE (voce : VoceE)
  /-- «all'interconnessione e comunicazione tra beni di cui al presente
  allegato e all'allegato F» -/
  | interconnessioneEF
  /-- anything else (e.g. office or administrative use) -/
  | altra
  deriving DecidableEq, Repr

/-- The goods excluded «in ogni caso» (closing paragraph of group IV). -/
inductive Esclusione
  /-- «personal computer, notebook, tablet e dispositivi di produttivita'
  individuale» -/
  | dispositiviIndividuali
  /-- «stampanti, scanner e periferiche per ufficio» -/
  | perifericheUfficio
  /-- «apparati di rete domestici o per piccoli uffici (SOHO)» -/
  | reteDomesticaSOHO
  /-- «sistemi di archiviazione per uso personale o di gruppo di lavoro non
  integrati con i processi operativi» -/
  | archiviazionePersonale
  /-- «i beni destinati ad attivita' amministrative, contabili o di office
  automation non direttamente connesse ai processi operativi» -/
  | beniAmministrativi
  deriving DecidableEq, Repr

/-- Facts about a tangible good for Allegato E. -/
structure BeneMateriale where
  /-- the entry the good corresponds to, if any -/
  voce : Option VoceE
  /-- group I heading: «il cui funzionamento e' controllato da sistemi
  computerizzati o gestito tramite opportuni sensori e azionamenti» -/
  controlloComputerizzatoOSensori : Bool := false
  /-- the five mandatory characteristics of the group I machines -/
  controlloCncPlc : Bool := false
  interconnessioneSistemiFabbrica : Bool := false
  integrazioneLogistica : Bool := false
  interfacciaUomoMacchina : Bool := false
  parametriSicurezzaSalute : Bool := false
  /-- the three «cyberphysical» characteristics (at least two needed) -/
  telemanutenzione : Bool := false
  monitoraggioContinuo : Bool := false
  digitalTwin : Bool := false
  /-- group IV: «interconnessi ai sistemi informativi aziendali» -/
  interconnessoSistemiInformativi : Bool := false
  destinazione : DestinazioneIV := .altra
  /-- one of the excluded kinds, if any -/
  esclusione : Option Esclusione := none
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.E I.caratteristiche
«Tutte le macchine sopra citate devono essere dotate delle seguenti
caratteristiche: - controllo per mezzo di CNC … e/o PLC …; -
interconnessione ai sistemi informatici di fabbrica con caricamento da remoto
di istruzioni e/o part program; - integrazione automatizzata con il sistema
logistico della fabbrica o con la rete di fornitura e/o con altre macchine del
ciclo produttivo; - interfaccia tra uomo e macchina semplici e intuitive; -
rispondenza ai piu' recenti parametri di sicurezza, salute e igiene del
lavoro.» -/
def caratteristicheObbligatorie (b : BeneMateriale) : Bool :=
  b.controlloCncPlc && b.interconnessioneSistemiFabbrica && b.integrazioneLogistica &&
    b.interfacciaUomoMacchina && b.parametriSicurezzaSalute

/-- @fonte tu_imposte_redditi all.E I.cyberfisici
«Inoltre, tutte le macchine sopra citate devono essere dotate di almeno due
tra le seguenti caratteristiche per renderle assimilabili o integrabili a
sistemi cyberfisici: - sistemi di telemanutenzione e/o telediagnosi e/o
controllo in remoto; - monitoraggio continuo delle condizioni di lavoro …; -
caratteristiche di integrazione tra macchina fisica e/o impianto con la
modellizzazione e/o la simulazione del proprio comportamento … (sistema
cyberfisico, digital twin).» -/
def caratteristicheCyberfisiche (b : BeneMateriale) : Bool :=
  ([b.telemanutenzione, b.monitoraggioContinuo, b.digitalTwin].filter id).length ≥ 2

/-- @fonte tu_imposte_redditi all.E IV.destinazione
«I beni di cui al presente gruppo devono essere interconnessi ai sistemi
informativi aziendali e funzionalmente destinati all'esecuzione di software,
piattaforme o applicazioni di cui all'allegato F, ovvero al supporto operativo
di beni di cui ai gruppi primo, secondo e terzo del presente allegato, ovvero
ancora all'interconnessione e comunicazione tra beni di cui al presente
allegato e all'allegato F.» -/
def requisitiGruppoIV (b : BeneMateriale) : Bool :=
  b.interconnessoSistemiInformativi &&
  match b.destinazione with
  | .softwareAllegatoF _ => true
  | .supportoBeniE w => gruppoE w ≤ 3
  | .interconnessioneEF => true
  | .altra => false

/-- @fonte tu_imposte_redditi all.E IV.esclusioni
«Sono esclusi, in ogni caso, personal computer, notebook, tablet e
dispositivi di produttivita' individuale, stampanti, scanner e periferiche
per ufficio, apparati di rete domestici o per piccoli uffici (SOHO), sistemi
di archiviazione per uso personale o di gruppo di lavoro non integrati con i
processi operativi nonche' i beni destinati ad attivita' amministrative,
contabili o di office automation non direttamente connesse ai processi
operativi.» Read, by «in ogni caso», as excluding these goods from the whole
annex (they fit no entry of groups I–III anyway). -/
def escluso (b : BeneMateriale) : Bool := b.esclusione.isSome

/-- Inclusion in Allegato E: the good matches an entry and meets that
group's conditions: group I machines a)–o) the heading condition, the five
characteristics and two of the three cyberphysical ones; the group I
«componentistica» paragraph and groups II and III the entry alone; group IV
the interconnection and destination requirements; no exclusion. -/
def inAllegatoE (b : BeneMateriale) : Bool :=
  !escluso b &&
  match b.voce with
  | none => false
  | some v =>
      if macchinaGruppoI v then
        b.controlloComputerizzatoOSensori && caratteristicheObbligatorie b && caratteristicheCyberfisiche b
      else if gruppoE v == 4 then requisitiGruppoIV b
      else true

/-! ## Art. 364 c. 3 a) with Allegati E and F -/

/-- An investment for art. 364 c. 3 a). -/
inductive InvestimentoEF
  | materiale (b : BeneMateriale) (nuovo interconnesso : Bool)
  | immateriale (b : BeneImmateriale) (nuovo interconnesso : Bool)
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 364 3
«a) beni materiali e immateriali strumentali nuovi compresi, rispettivamente,
negli elenchi di cui agli allegati E ed F annessi al presente testo unico,
interconnessi al sistema aziendale di gestione della produzione o alla rete
di fornitura». Art. 364 c. 3 a) with inclusion in Allegati E and F computed
on the good, through `investimentoIperAmmesso`. -/
def investimentoEFAmmesso : InvestimentoEF → Bool
  | .materiale b nuovo i => investimentoIperAmmesso (.beniAllegatiEF (nuovo && inAllegatoE b && i))
  | .immateriale b nuovo i => investimentoIperAmmesso (.beniAllegatiEF (nuovo && inAllegatoF b && i))

/-- A CNC milling machine (I a)) with the five characteristics and
telemaintenance plus continuous monitoring. -/
def freseCnc : BeneMateriale :=
  { voce := some .I_a, controlloComputerizzatoOSensori := true, controlloCncPlc := true,
    interconnessioneSistemiFabbrica := true, integrazioneLogistica := true,
    interfacciaUomoMacchina := true, parametriSicurezzaSalute := true,
    telemanutenzione := true, monitoraggioContinuo := true }

/-- The milling machine qualifies; with only one cyberphysical feature it
does not. -/
theorem fresa_4_0 :
    inAllegatoE freseCnc = true ∧
    inAllegatoE { freseCnc with monitoraggioContinuo := false } = false ∧
    investimentoEFAmmesso (.materiale freseCnc true true) = true := by decide

/-- An HPC cluster (IV.1 a)) running an Allegato F dd.1 generative-AI
platform, interconnected: included. The same cluster not interconnected to
the company systems, or a notebook, is not. -/
theorem cluster_ia :
    inAllegatoE { voce := some .IV_1_a, interconnessoSistemiInformativi := true,
                  destinazione := .softwareAllegatoF .dd1 } = true ∧
    inAllegatoE { voce := some .IV_1_a, destinazione := .softwareAllegatoF .dd1 } = false ∧
    inAllegatoE { voce := some .IV_1_c, interconnessoSistemiInformativi := true,
                  destinazione := .softwareAllegatoF .dd1,
                  esclusione := some .dispositiviIndividuali } = false := by decide

/-- A group IV good supporting another group IV good does not meet the
destination requirement. -/
theorem supporto_gruppo_IV :
    inAllegatoE { voce := some .IV_2_a, interconnessoSistemiInformativi := true,
                  destinazione := .supportoBeniE .IV_1_a } = false := by decide

/-- Process-mining software (F dd.5), new and interconnected, qualifies. -/
theorem process_mining : investimentoEFAmmesso (.immateriale ⟨some .dd5⟩ true true) = true := by decide

theorem vociE_numero : vociE.length = 41 := by decide

end LeanLeggi.Codice.ImposteRedditi.Allegati
