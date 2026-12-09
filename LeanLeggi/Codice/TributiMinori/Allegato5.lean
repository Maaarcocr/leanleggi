import LeanLeggi.Codice.TributiMinori.Art083_100
/-!
# TU tributi erariali minori, allegato 5: tabelle dei tributi speciali

Tables of the fees kept by art. 92 («a eccezione di quelli previsti dalle
tabelle di cui all'allegato 5»):
* A — Ministero dell'economia e delle finanze («TITOLO I — Tributi speciali
  per i servizi resi dagli uffici dell'Agenzia delle entrate»; there is no
  other title);
* B — Ministero della salute (with notes on veterinary services);
* C — Ministero dell'istruzione e del merito;
* D — Ministero delle infrastrutture e dei trasporti (Capitanerie di porto);
* E — Ministero degli affari esteri (Direzione generale dell'emigrazione);
* F — Ministero delle imprese e del made in Italy.

**Source.** Normattiva shows tabelle A and B only as «Parte di provvedimento
in formato grafico»; their text here is that of the Gazzetta Ufficiale (S.O.
n. 40/L to G.U. n. 279 of 28 November 2024, pp. 79–81). Tabelle C–F and the
notes to B, which Normattiva gives in text, agree with the G.U. No amendment
to the annex is recorded in the update notes.

Wired to: art. 92 c. 1 (`dirittoMantenuto`, see `mantenutoAllegato5`), art.
96 cc. 1–2 (`enteEsenteTributiSpeciali`, `servizioAutomatizzatoEsente`, see
`tributoTabellaA`), art. 97 cc. 1–2 (`tariffaSanitariaFuoriOrario`, see
`tributoTabellaB`, `indennitaTabellaB`).
-/
namespace LeanLeggi.Codice.TributiMinori.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.TributiMinori

/-! ## Tabella A -/

/-- Objects of the attestations exempt under the note to A.1. -/
inductive OggettoAttestazione
  | partitaIva | situazioneReddituale | doppiaImposizione | iscrizioneAnagrafe | residenzaFiscale
  | altro
  deriving DecidableEq, Repr

/-- Services of tabella A. -/
inductive ServizioA
  /-- n. 1 «Diritto per il rilascio di certificati e attestazioni, copie ed
  estratti»; `situazioneGenerale` = a certificate «richiest[o] dai privati
  per comprovare la situazione generale reddituale e patrimoniale, ai fini
  della legislazione sul lavoro, di quella previdenziale e di quella sulla
  pubblica istruzione»; `attestazione` = object of an attestation, if it is
  one -/
  | certificato (situazioneGenerale : Bool) (attestazione : Option OggettoAttestazione)
  /-- n. 2 «Diritto per il rilascio di documentazione a seguito di istanze
  di accesso all'Anagrafe Tributaria e all'Anagrafe dei Rapporti Finanziari,
  ai sensi dell'art. 492-bis del codice di procedura civile e degli artt.
  155-quinquies e 155-sexies disp. att. … nonche' negli altri casi
  consentiti dalla legge»; `telematicoDiretto` = «accesso mediante
  collegamento telematico diretto alle banche dati» -/
  | accessoAnagrafe (telematicoDiretto : Bool)
  /-- final paragraph: documentation released on «istanze di accesso
  documentale, di cui agli articoli 22 e seguenti della legge 7 agosto 1990,
  n. 241, e di accesso civico, di cui all'articolo 5 del decreto legislativo
  14 marzo 2013, n. 33» -/
  | accessoDocumentaleOCivico
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori all.5 A.1
«Diritto per il rilascio di certificati e attestazioni, copie ed estratti» —
«16,00». Note: «Per i certificati richiesti dai privati per comprovare la
situazione generale reddituale e patrimoniale, ai fini della legislazione sul
lavoro, di quella previdenziale e di quella sulla pubblica istruzione,
l'importo del diritto e' pari a 4,00 euro. Sono esenti dal tributo le
attestazioni relative al possesso di partita IVA, alla situazione reddituale,
alla doppia imposizione, alla iscrizione presso l'anagrafe tributaria e alla
residenza fiscale.» The exemption is read as prevailing (see
`AnomalieAllegatiGU` for the overlap). -/
def tributoA1 (situazioneGenerale : Bool) (attestazione : Option OggettoAttestazione) : Euro :=
  match attestazione with
  | some o => if o != .altro then 0 else if situazioneGenerale then 400 else 1600
  | none => if situazioneGenerale then 400 else 1600

/-- @fonte tu_tributi_minori all.5 A.2
«Diritto per il rilascio di documentazione a seguito di istanze di accesso
all'Anagrafe Tributaria e all'Anagrafe dei Rapporti Finanziari …» — «25,00».
Note: «Il diritto non si applica in caso di accesso mediante collegamento
telematico diretto alle banche dati.» -/
def tributoA2 (telematicoDiretto : Bool) : Euro := if telematicoDiretto then 0 else 2500

/-- @fonte tu_tributi_minori all.5 A.esenzione
«E' esente dal tributo speciale il rilascio della documentazione a seguito
di istanze di accesso documentale … e di accesso civico …, per il quale e'
dovuto il solo rimborso delle spese, come definito dalla disciplina di
riferimento.» The tributo is nil; the reimbursement of costs (set by that
discipline) is not a tributo speciale. -/
def tributoAccessoDocumentale : Euro := 0

/-- Amount of a tabella A service, before the art. 96 exemptions. -/
def importoTabellaA : ServizioA → Euro
  | .certificato g a => tributoA1 g a
  | .accessoAnagrafe t => tributoA2 t
  | .accessoDocumentaleOCivico => tributoAccessoDocumentale

/-- @fonte tu_tributi_minori 96 1
@fonte tu_tributi_minori 96 2
Art. 96 with tabella A: the amount of the service is not due by the exempt
bodies of c. 1 nor for the automated services of c. 2. -/
def tributoTabellaA (s : ServizioA) (ente : EnteEsente)
    (automatizzato individuatoProvvedimento : Bool) : Euro :=
  if enteEsenteTributiSpeciali ente || servizioAutomatizzatoEsente automatizzato individuatoProvvedimento
  then 0 else importoTabellaA s

/-! ## Tabella B and its notes -/

/-- The two columns of tabella B: «Sanitario» and «Agente di sanita'». -/
inductive QualificaB | sanitario | agente
  deriving DecidableEq, Repr

/-- A veterinary service of tabella B, C) n. 3 («Servizi eseguiti fuori
orario o fuori circuito doganale ai confini, nei porti e aeroporti»), with
the facts the notes use. -/
structure ServizioVeterinario where
  /-- a) «oltre l'orario normale, entro il circuito doganale e portuale»
  (true) or b) «fuori del circuito doganale, o portuale» (false) -/
  entroCircuito : Bool := true
  /-- minutes of the operation itself -/
  minutiOperazione : Nat
  /-- operation outside the office seat or the comune (note 4; outside the
  customs area is `entroCircuito = false`) -/
  fuoriSede : Bool := false
  /-- minutes to reach the place, return, and wait for the return (note 4) -/
  minutiViaggioEAttesa : Nat := 0
  /-- month (1–12) and hour of the day (0–23) at which the service starts
  (note 3) -/
  mese : Nat := 1
  oraInizio : Nat := 9
  /-- performed on a public holiday (note 1) -/
  festivo : Bool := false
  /-- on board boats, barges, pontoons and the like at the ordinary quays, or
  sealing and unsealing of hatches (note 2) -/
  aBordoOPiombamento : Bool := false
  /-- within office hours (note 2) -/
  inOrarioUfficio : Bool := false
  /-- art. 97 c. 1: health or veterinary office of border, port, airport or
  inland customs -/
  ufficioDiConfine : Bool := true
  /-- art. 97 c. 2: outside hours or the customs area, at the operator's
  request and in his main interest -/
  fuoriOrarioARichiesta : Bool := false
  deriving DecidableEq, Repr

/-- Services of tabella B. -/
inductive ServizioB
  /-- A) Servizi medici: 1. «Rilascio di certificati a richiesta di privati o
  di Enti»; 2. «Accertamenti tecnico-sanitari eseguiti su richiesta di privati
  o di Enti» -/
  | a1 | a2
  /-- B) Servizi medici di sanita' marittima: 1. «Accertamenti
  igienico-sanitari per l'ammissione a pratica di navi in arrivo previa resa
  del Costituto sanitario a bordo»; 2. «Controllo tecnico-sanitario
  derattizzazione navi con gas tossici o ispezione per esonero»; 3. to the
  health agents at disinfection or reclamation plants a) «in qualita' di
  macchinista», b) «in qualita' di fuochista» -/
  | b1 | b2 | b3a | b3b
  /-- B) 4. «Visite tecnico-sanitarie alle navi», with the gross tonnage -/
  | b4 (stazzaLorda : Nat)
  /-- B) 5. «Agli agenti di sanita' per sorveglianza merci, accompagnamento
  infermi, disinfezioni e disinfestazioni» -/
  | b5
  /-- C) Servizi veterinari: 1. «Rilascio di certificati a richiesta di
  privati o di Enti»; 2. «Accertamenti tecnico-sanitari effettuati su
  richiesta di privati o Enti» -/
  | c1 | c2
  /-- C) 3. services outside hours or outside the customs area -/
  | c3 (s : ServizioVeterinario)
  /-- C) 4. «Operazioni inerenti alle prove della brucellina, della malleina,
  della tubercolina o ad altre prove allergiche per gli animali in
  importazione eseguite fuori orario», number of head -/
  | c4 (capi : Nat)
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori all.5 B.notaFinale
«Nel computo delle ore si trascurano le frazioni fino a 15 minuti e si
calcolano come ore quelle superiori.» -/
def oreComputate (minuti : Nat) : Nat :=
  minuti / 60 + (if minuti % 60 > 15 then 1 else 0)

/-- @fonte tu_tributi_minori all.5 B.nota4
«Agli effetti del computo delle indennita' per operazioni eseguite fuori del
circuito doganale, della sede di ufficio o fuori comune si considerano ore di
servizio anche quelle impiegate per raggiungere la localita' ove ha luogo
l'operazione e per il ritorno in sede, nonche' quelle trascorse nella
localita' medesima in attesa del ritorno in sede.» -/
def minutiDiServizio (s : ServizioVeterinario) : Nat :=
  s.minutiOperazione + (if s.fuoriSede || !s.entroCircuito then s.minutiViaggioEAttesa else 0)

/-- @fonte tu_tributi_minori all.5 B.nota3
«Sono considerate ore di notte quelle dalle 19 alle 5 per i mesi da aprile a
settembre e quelle dalle 18 alle 6 per i mesi da ottobre a marzo.» `ora` is
the hour of the day (0–23) at which the hour of service starts. -/
def oraDiNotte (mese ora : Nat) : Bool :=
  if 4 ≤ mese && mese ≤ 9 then ora ≥ 19 || ora < 5 else ora ≥ 18 || ora < 6

/-- Hours of service that are night hours (note 3), counting the computed
hours from the starting hour. -/
def oreDiNotte (s : ServizioVeterinario) : Nat :=
  ((List.range (oreComputate (minutiDiServizio s))).filter
    fun i => oraDiNotte s.mese ((s.oraInizio + i) % 24)).length

/-- @fonte tu_tributi_minori all.5 B.nota1
«Per i servizi prestati in giorno festivo, le indennita' suddette sono
aumentate del 50 per cento. A tale effetto i servizi resi in ufficio, si
considerano come compiuti oltre l'orario normale.» -/
def maggiorazioneFestivo (festivo : Bool) (indennita : Euro) : Euro :=
  if festivo then indennita + pct indennita 50 100 else indennita

/-- On a holiday, a service in the office counts as outside normal hours
(hence as a C) 3 a) service). -/
def oltreOrarioNormale (festivo inUfficioOltreOrario : Bool) : Bool := festivo || inUfficioOltreOrario

/-- @fonte tu_tributi_minori all.5 B.nota2
«Per i servizi a bordo di barche, chiatte, pontoni e simili appostati alle
banchine di ordinario servizio e per il piombamento e spiombamento di
boccaporti dei bastimenti, l'indennita' e' ridotta alla meta' quando il
servizio non si protragga oltre due ore e sia compiuto nell'orario di
ufficio.» -/
def riduzioneBordo (s : ServizioVeterinario) (indennita : Euro) : Euro :=
  if s.aBordoOPiombamento && minutiDiServizio s ≤ 120 && s.inOrarioUfficio then indennita / 2
  else indennita

/-- @fonte tu_tributi_minori all.5 B.C.3.a
@fonte tu_tributi_minori all.5 B.C.3.b
C) 3. «Servizi eseguiti fuori orario o fuori circuito doganale ai confini,
nei porti e aeroporti», tariffs (Sanitario / Agente di sanita', euro):
* a) «oltre l'orario normale, entro il circuito doganale e portuale»: «di
  giorno, sino a due ore» 0,26 / 0,15; «per ogni ora successiva» 0,13 /
  0,08; «di notte, assegno supplementare per ogni ora» 0,08 / 0,04;
* b) «fuori del circuito doganale, o portuale»: 0,31 / 0,21; 0,15 / 0,10;
  0,08 / 0,04.
Returns (up to two hours, each further hour, night supplement per hour). -/
def tariffeC3 (entroCircuito : Bool) : QualificaB → Euro × Euro × Euro
  | .sanitario => if entroCircuito then (26, 13, 8) else (31, 15, 8)
  | .agente => if entroCircuito then (15, 8, 4) else (21, 10, 4)

/-- Indemnity of a C) 3 service before art. 97: the flat amount up to two
hours, each further computed hour, the night supplement for each night hour
(notes 3, 4 and the final note), halved under note 2, +50 % on holidays
(note 1). The order in which the notes combine is not stated; they are
multiplicative, so it matters only for truncation of cents. -/
def indennitaC3 (s : ServizioVeterinario) (q : QualificaB) : Euro :=
  let (dueOre, oraSucc, notte) := tariffeC3 s.entroCircuito q
  let ore := oreComputate (minutiDiServizio s)
  let base := dueOre + oraSucc * ((ore - 2 : Nat) : Int) + notte * (oreDiNotte s : Int)
  maggiorazioneFestivo s.festivo (riduzioneBordo s base)

/-- @fonte tu_tributi_minori all.5 B.A.1
@fonte tu_tributi_minori all.5 B.A.2
@fonte tu_tributi_minori all.5 B.B.1
@fonte tu_tributi_minori all.5 B.B.2
@fonte tu_tributi_minori all.5 B.B.3.a
@fonte tu_tributi_minori all.5 B.B.3.b
@fonte tu_tributi_minori all.5 B.B.4
@fonte tu_tributi_minori all.5 B.B.5
@fonte tu_tributi_minori all.5 B.C.1
@fonte tu_tributi_minori all.5 B.C.2
@fonte tu_tributi_minori all.5 B.C.4
Tariffs of tabella B («Sanitario (Euro)» / «Agente di sanita' (Euro)»; «-»
= `none`):
* A) 1. 0,26 / -; 2. 0,52 / -;
* B) 1. 0,21 / 0,06; 2. 0,52 / 0,21; 3. a) - / 0,12; b) - / 0,06; 4. 0,18 /
  0,08, «Annotazione: Ridotto della meta' per le navi inferiori a 250
  tonnellate di stazza lorda»; 5. - / 0,06;
* C) 1. 0,26 / -; 2. 0,52 / -; 3. see `tariffeC3`; 4. 0,03 / -, «comprensivo
  delle indennita' di cui al precedente n. 3 per ogni capo con un minimo di
  euro 0,26». -/
def tariffaB : ServizioB → QualificaB → Option Euro
  | .a1, .sanitario => some 26
  | .a2, .sanitario => some 52
  | .b1, .sanitario => some 21
  | .b1, .agente => some 6
  | .b2, .sanitario => some 52
  | .b2, .agente => some 21
  | .b3a, .agente => some 12
  | .b3b, .agente => some 6
  | .b4 t, .sanitario => some (if t < 250 then 18 / 2 else 18)
  | .b4 t, .agente => some (if t < 250 then 8 / 2 else 8)
  | .b5, .agente => some 6
  | .c1, .sanitario => some 26
  | .c2, .sanitario => some 52
  | .c3 s, q => some (indennitaC3 s q)
  | .c4 n, .sanitario => some (max (3 * (n : Int)) 26)
  | _, _ => none

/-- @fonte tu_tributi_minori 97 1
@fonte tu_tributi_minori 97 2
Art. 97 with tabella B: at maritime, air and border health offices and at
border, port, airport and inland-customs veterinary offices the tariffs of
tabella B «sono raddoppiate» (c. 1), and «ulteriormente raddoppiate» for
services outside hours or the customs area at the operator's request and in
his main interest (c. 2). -/
def tributoTabellaB (s : ServizioB) (q : QualificaB) (ufficio97 fuoriOrarioARichiesta : Bool) :
    Option Euro :=
  (tariffaB s q).map fun t => if ufficio97 then tariffaSanitariaFuoriOrario t fuoriOrarioARichiesta else t

/-- @fonte tu_tributi_minori all.5 B.C.3.a
@fonte tu_tributi_minori all.5 B.C.3.b
@fonte tu_tributi_minori 97 1
@fonte tu_tributi_minori 97 2
Indemnity of a veterinary service of C) 3 for one officer, with art. 97. -/
def indennitaTabellaB (s : ServizioVeterinario) (q : QualificaB) : Euro :=
  (tributoTabellaB (.c3 s) q s.ufficioDiConfine s.fuoriOrarioARichiesta).getD 0

/-- @fonte tu_tributi_minori all.5 B.nota5
«Nel caso di piu' servizi resi contemporaneamente e successivamente senza
interruzione di tempo, per conto di piu' ditte, spetta al funzionario un
compenso unico, commisurato alla specie e alla durata dei servizi compiuti,
fermo restando per ciascuna ditta l'obbligo di corrispondere singolarmente le
indennita' dovute per servizi da essa richiesti». Returns (what each firm
pays, the single compensation to the officer). -/
def serviziPiuDitte (indennitaPerDitta : List Euro) (compensoUnico : Euro) : List Euro × Euro :=
  (indennitaPerDitta, compensoUnico)

/-- How the officer reaches the place of an extraordinary operation. -/
inductive Trasporto
  /-- public transport available: ticket price, return -/
  | servizioPubblico (bigliettoAndataRitorno : Euro)
  /-- the firm provides «mezzi di trasporto decorosi» -/
  | mezzoDellaDitta
  /-- own means on ordinary roads: metres to cover (from the office) -/
  | mezziPropri (metri : Nat)
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori all.5 B.nota6
Public transport: «il rimborso delle spese di trasporto ragguagliato al
prezzo del biglietto di andata e ritorno»; otherwise the firm provides
transport; failing that, with own means, «un compenso chilometrico di euro
0,03. Le frazioni di chilometro si considerano come chilometro intero e le
distanze si calcolano dalla sede dell'ufficio». At night or in special road
conditions the head of office may set a higher amount (`maggiorazioneCapo`,
his discretion). Per employee or soldier on duty. -/
def rimborsoTrasporto (t : Trasporto) (maggiorazioneCapo : Option Euro := none) : Euro :=
  match t with
  | .servizioPubblico b => b
  | .mezzoDellaDitta => 0
  | .mezziPropri m =>
      let km : Int := ((m + 999) / 1000 : Nat)
      max (3 * km) (maggiorazioneCapo.getD 0)

/-! ## Tabella C -/

/-- @fonte tu_tributi_minori all.5 C.1
«Per ogni copia di estratti e di certificati» — «0,05» euro; «Il 50 per
cento e' devoluto al personale delle segreterie degli Istituti e delle
Scuole d'arte.» Returns (fee, share to the staff). -/
def tributoC1 (copie : Nat) : Euro × Euro :=
  let t : Euro := 5 * (copie : Int)
  (t, pct t 50 100)

/-! ## Tabella D -/

/-- A ship, for the annotations of tabella D. -/
structure NaveD where
  stazzaLorda : Nat
  /-- «adibite al trasporto di prodotti petroliferi e di merci pericolose alla
  rinfusa» -/
  petroliferaOMercePericolosa : Bool := false
  /-- «navi di linea che effettuano piu' di una corsa giornaliera» -/
  lineaPiuCorseGiornaliere : Bool := false
  /-- «da pesca» -/
  pesca : Bool := false
  deriving DecidableEq, Repr

/-- «Riduzione del 50 per cento per le navi inferiori alle 250 tonnellate di
stazza lorda; aumento del 100 per cento per le navi di qualsiasi stazza
adibite al trasporto di prodotti petroliferi e di merci pericolose alla
rinfusa». «di qualsiasi stazza» is read as making the increase prevail over
the reduction for small tankers. -/
def adeguaStazza (n : NaveD) (importo : Euro) : Euro :=
  if n.petroliferaOMercePericolosa then 2 * importo
  else if n.stazzaLorda < 250 then importo / 2 else importo

/-- @fonte tu_tributi_minori all.5 D.1
«Ammissione a pratica di navi e iscrizione di navi, unita' da pesca e da
diporto compresi i passaggi di proprieta'» — «62,00»; «esclusione delle navi
di linea che effettuano piu' di una corsa giornaliera e di quelle da pesca,
il cui importo e' ridotto ad euro 5,17». Read: line ships with more than one
daily run are excluded (nothing due); fishing ships pay 5,17. The other
reading is in `AnomalieAllegati`. -/
def tributoD1 (n : NaveD) : Euro :=
  if n.lineaPiuCorseGiornaliere then 0
  else if n.pesca then 517
  else adeguaStazza n 6200

/-- @fonte tu_tributi_minori all.5 D.2
«Visite di sicurezza, di idoneita' e tecnicosanitarie (comprese le unita' da
diporto)» — «51,65», with the same 50 % reduction and 100 % increase. -/
def tributoD2 (n : NaveD) : Euro := adeguaStazza n 5165

/-- @fonte tu_tributi_minori all.5 D.3
«Inchieste per sinistri marittimi, svolte ad istanza degli interessati» —
«129,12». -/
def tributoD3 : Euro := 12912

/-- @fonte tu_tributi_minori all.5 D.4
«Scritturazione di atti contrattuali originali e di copie e di estratti
degli atti stessi» — «0,26»; «Il compenso spetta per ogni pagina.» -/
def tributoD4 (pagine : Nat) : Euro := 26 * (pagine : Int)

/-! ## Tabelle E and F -/

/-- @fonte tu_tributi_minori all.5 E
«Visite di idoneita' alle navi addette al trasporto degli emigranti» —
«0,52». -/
def tributoE : Euro := 52

/-- @fonte tu_tributi_minori all.5 F
«Collaudo impianti R.T. di navi mercantili» — «0,26». -/
def tributoF : Euro := 26

/-! ## Wiring: art. 92 -/

/-- Services of the tables of allegato 5. -/
inductive ServizioAllegato5
  | tabellaA (s : ServizioA)
  | tabellaB (s : ServizioB)
  | c1 | d1 | d2 | d3 | d4 | e | f
  /-- any other fee to State employees -/
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 92 1
Art. 92 with allegato 5 supplied: a fee is kept only if it is in the tables. -/
def mantenutoAllegato5 (s : ServizioAllegato5) : Bool := dirittoMantenuto (s != .altro)

/-! ## Checks -/

theorem ore_15 : oreComputate 135 = 2 ∧ oreComputate 136 = 3 := by decide
theorem notte_estate : oraDiNotte 7 19 = true ∧ oraDiNotte 7 18 = false := by decide
theorem notte_inverno : oraDiNotte 12 18 = true ∧ oraDiNotte 12 6 = false := by decide
/-- C) 3 a), 3 h 20 min (4 hours computed) in the day, for the
«sanitario»: 0,26 + 2 × 0,13 = 0,52 €; on a holiday +50 % = 0,78 €; at a
border office at the operator's request ×4 = 3,12 €. -/
theorem veterinario :
    indennitaC3 { minutiOperazione := 200 } .sanitario = 52 ∧
    indennitaTabellaB { minutiOperazione := 200, festivo := true,
                        fuoriOrarioARichiesta := true } .sanitario = 312 := by decide
/-- C) 3 b), 4 hours from 17:00 in January (night from 18:00, note 3): 0,31 +
2 × 0,15 + 3 × 0,08 = 0,85 € for the «sanitario», 0,21 + 2 × 0,10 + 3 × 0,04
= 0,53 € for the agent. -/
theorem veterinario_notte :
    indennitaC3 { entroCircuito := false, minutiOperazione := 240, oraInizio := 17 } .sanitario = 85 ∧
    indennitaC3 { entroCircuito := false, minutiOperazione := 240, oraInizio := 17 } .agente = 53 := by
  decide
/-- B) 4: a ship of 200 t pays half, 0,09 € and 0,04 €; the «sanitario» has
no tariff for B) 3. -/
theorem visita_nave_piccola :
    tariffaB (.b4 200) .sanitario = some 9 ∧ tariffaB (.b4 200) .agente = some 4 ∧
    tariffaB .b3a .sanitario = none := by decide
/-- C) 4: 0,03 € a head with a minimum of 0,26 €: 5 head pay 0,26 €, 20 head
0,60 €. -/
theorem prove_allergiche :
    tariffaB (.c4 5) .sanitario = some 26 ∧ tariffaB (.c4 20) .sanitario = some 60 := by decide
/-- Art. 97 c. 1: a health certificate (A) 1) at a border office costs 0,52 €. -/
theorem certificato_confine : tributoTabellaB .a1 .sanitario true false = some 52 := by decide
/-- Tabella A: a certificate costs 16 €; the certificate of the general
income situation for labour law 4 €; an attestation of VAT number nothing;
access to the Anagrafe tributaria 25 €, nothing by direct telematic link. -/
theorem tabellaA_importi :
    importoTabellaA (.certificato false none) = 1600 ∧
    importoTabellaA (.certificato true none) = 400 ∧
    importoTabellaA (.certificato false (some .partitaIva)) = 0 ∧
    importoTabellaA (.accessoAnagrafe false) = 2500 ∧
    importoTabellaA (.accessoAnagrafe true) = 0 ∧
    importoTabellaA .accessoDocumentaleOCivico = 0 := by decide
/-- 12,3 km by own means: 13 km × 0,03 = 0,39 €. -/
theorem chilometrico : rimborsoTrasporto (.mezziPropri 12300) = 39 := by decide
theorem nave_piccola : tributoD1 { stazzaLorda := 200 } = 3100 := by decide
theorem petroliera : tributoD2 { stazzaLorda := 200, petroliferaOMercePericolosa := true } = 10330 := by decide
theorem peschereccio : tributoD1 { stazzaLorda := 100, pesca := true } = 517 := by decide
theorem copie : tributoC1 20 = (100, 50) := by decide
theorem altro_soppresso : mantenutoAllegato5 .altro = false := by decide
/-- Art. 96: a comune pays nothing for a certificate; a private person 16 €. -/
theorem comune_esente :
    tributoTabellaA (.certificato false none) .comune false false = 0 ∧
    tributoTabellaA (.certificato false none) .altro false false = 1600 := by decide
theorem tabelle_mantenute :
    mantenutoAllegato5 (.tabellaA (.accessoAnagrafe false)) = true ∧
    mantenutoAllegato5 (.tabellaB .c1) = true := by decide

end LeanLeggi.Codice.TributiMinori.Allegati
