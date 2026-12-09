import LeanLeggi.Codice.TributiMinori.Art083_100
/-!
# TU tributi erariali minori, allegato 5: tabelle dei tributi speciali

Tables of the fees kept by art. 92 («a eccezione di quelli previsti dalle
tabelle di cui all'allegato 5»):
* A — Ministero dell'economia e delle finanze;
* B — Ministero della salute (with notes on veterinary services);
* C — Ministero dell'istruzione e del merito;
* D — Ministero delle infrastrutture e dei trasporti (Capitanerie di porto);
* E — Ministero degli affari esteri (Direzione generale dell'emigrazione);
* F — Ministero delle imprese e del made in Italy.

**Source gap.** Tabelle A and B are «Parte di provvedimento in formato
grafico»: their amounts are an input. The notes to B and tabelle C–F are in
text.

Wired to: art. 92 c. 1 (`dirittoMantenuto`), art. 96 cc. 1–2
(`enteEsenteTributiSpeciali`, `servizioAutomatizzatoEsente`, see
`tributoTabellaA`), art. 97 cc. 1–2 (`tariffaSanitariaFuoriOrario`, see
`indennitaTabellaB`).
-/
namespace LeanLeggi.Codice.TributiMinori.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.TributiMinori

/-! ## Tabella A (graphical) -/

/-- @fonte tu_tributi_minori all.5 A
«Tributi speciali per servizi resi dal Ministero dell'Economia e delle
finanze». Art. 96 with tabella A: the amount `importoA` (graphical in the
source) is not due by the exempt bodies of c. 1 nor for the automated
services of c. 2.
@parziale «Parte di provvedimento in formato grafico»: the amounts are an
input. -/
def tributoTabellaA (importoA : Euro) (ente : EnteEsente)
    (automatizzato individuatoProvvedimento : Bool) : Euro :=
  if enteEsenteTributiSpeciali ente || servizioAutomatizzatoEsente automatizzato individuatoProvvedimento
  then 0 else importoA

/-! ## Tabella B (graphical) and its notes -/

/-- A veterinary service of tabella B n. 3, as the notes describe it. -/
structure ServizioVeterinario where
  /-- hourly indemnity of tabella B (graphical: an input) -/
  indennitaOraria : Euro
  /-- minutes of the operation itself -/
  minutiOperazione : Nat
  /-- operation outside the customs area, the office or the comune -/
  fuoriSede : Bool := false
  /-- minutes to reach the place, return, and wait for the return (note 4) -/
  minutiViaggioEAttesa : Nat := 0
  /-- performed on a public holiday (note 1) -/
  festivo : Bool := false
  /-- on board boats, barges, pontoons and the like at the ordinary quays, or
  sealing and unsealing of hatches (note 2) -/
  aBordoOPiombamento : Bool := false
  /-- within office hours (note 2) -/
  inOrarioUfficio : Bool := true
  /-- art. 97 c. 1: health or veterinary office of border, port, airport or
  inland customs -/
  ufficioDiConfine : Bool := false
  /-- art. 97 c. 2: outside hours or the customs area, at the operator's
  request and in his main interest -/
  fuoriOrarioARichiesta : Bool := false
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
  s.minutiOperazione + (if s.fuoriSede then s.minutiViaggioEAttesa else 0)

/-- @fonte tu_tributi_minori all.5 B.nota3
«Sono considerate ore di notte quelle dalle 19 alle 5 per i mesi da aprile a
settembre e quelle dalle 18 alle 6 per i mesi da ottobre a marzo.» `ora` is
the hour of the day (0–23) at which the hour of service starts. -/
def oraDiNotte (mese ora : Nat) : Bool :=
  if 4 ≤ mese && mese ≤ 9 then ora ≥ 19 || ora < 5 else ora ≥ 18 || ora < 6

/-- @fonte tu_tributi_minori all.5 B.nota1
«Per i servizi prestati in giorno festivo, le indennita' suddette sono
aumentate del 50 per cento. A tale effetto i servizi resi in ufficio, si
considerano come compiuti oltre l'orario normale.» -/
def maggiorazioneFestivo (festivo : Bool) (indennita : Euro) : Euro :=
  if festivo then indennita + pct indennita 50 100 else indennita

/-- On a holiday, a service in the office counts as outside normal hours. -/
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

/-- @fonte tu_tributi_minori all.5 B
@fonte tu_tributi_minori 97 1
@fonte tu_tributi_minori 97 2
«Tributi speciali per i servizi resi dal Ministero della salute». Indemnity of a veterinary service of tabella B n. 3: hourly rate × hours
(fractions up to 15 minutes ignored, travel counted when outside the seat),
halved on board under note 2, +50 % on holidays (note 1), doubled at border
offices (art. 97 c. 1) and doubled again outside hours at the operator's
request (c. 2). The order in which the notes and art. 97 combine is not
stated; they are all multiplicative, so it does not matter save for
truncation of cents.
@parziale the hourly rates of tabella B are graphical: an input. -/
def indennitaTabellaB (s : ServizioVeterinario) : Euro :=
  let base := s.indennitaOraria * (oreComputate (minutiDiServizio s) : Int)
  let n := maggiorazioneFestivo s.festivo (riduzioneBordo s base)
  if s.ufficioDiConfine then tariffaSanitariaFuoriOrario n s.fuoriOrarioARichiesta else n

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

/-- Services of tabelle C–F (those in text). -/
inductive ServizioAllegato5
  | c1 | d1 | d2 | d3 | d4 | e | f
  /-- a service of the graphical tabelle A or B -/
  | tabellaAoB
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
/-- 3 h 20 min at 10 €/h, on a holiday, at a border office at the operator's
request: 4 h × 10 × 1,5 × 2 × 2 = 240 €. -/
theorem veterinario :
    indennitaTabellaB { indennitaOraria := 1000, minutiOperazione := 200, festivo := true,
                        ufficioDiConfine := true, fuoriOrarioARichiesta := true } = 24000 := by decide
/-- 12,3 km by own means: 13 km × 0,03 = 0,39 €. -/
theorem chilometrico : rimborsoTrasporto (.mezziPropri 12300) = 39 := by decide
theorem nave_piccola : tributoD1 { stazzaLorda := 200 } = 3100 := by decide
theorem petroliera : tributoD2 { stazzaLorda := 200, petroliferaOMercePericolosa := true } = 10330 := by decide
theorem peschereccio : tributoD1 { stazzaLorda := 100, pesca := true } = 517 := by decide
theorem copie : tributoC1 20 = (100, 50) := by decide
theorem altro_soppresso : mantenutoAllegato5 .altro = false := by decide
theorem comune_esente : tributoTabellaA 1000 .comune false false = 0 := by decide

end LeanLeggi.Codice.TributiMinori.Allegati
