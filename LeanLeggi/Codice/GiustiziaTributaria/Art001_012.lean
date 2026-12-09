import LeanLeggi.Codice.GiustiziaTributaria.VocabolarioA
/-!
# TU giustizia tributaria (D.Lgs. 175/2024), artt. 1–12
Organi, composizione, reclutamento dei magistrati tributari.

@nonnormativo tu_giustizia_trib 1 6 delegation: new courts and changes by decree of the MEF with the Ministro della giustizia, no rule of its own
@nonnormativo tu_giustizia_trib 2 5 delegation: the punteggi of tabella C are changed by MEF decree on the Consiglio di presidenza's opinion
-/
namespace LeanLeggi.Codice.GiustiziaTributaria
open LeanLeggi.Codice

/-! ## Art. 1 — Le corti di giustizia tributaria di primo e secondo grado -/

/-- Kind of territorial unit. -/
structure Territorio where
  provincia : String
  regione : String
  provinciaAutonoma : Bool := false   -- Trento, Bolzano

/-- @fonte tu_giustizia_trib 1 1
«corti di giustizia tributaria di primo grado, aventi sede nel capoluogo di
ogni provincia, ed … di secondo grado, aventi sede nel capoluogo di ogni
regione». The seat of the court of a given degree for a territory; the
operating rules of sections are set by decree of the court's president. -/
def sedeCorte (capoluogoProvincia capoluogoRegione : Territorio → String)
    (g : Grado) (t : Territorio) : String :=
  match g with
  | .primo => capoluogoProvincia t
  | .secondo => capoluogoRegione t

/-- Facts about a comune for the creation of a sezione staccata of a second
degree court. -/
structure ComuneSezioneStaccata where
  sedeCorteAppello : Bool
  sedeSezioneStaccataCorteAppello : Bool
  sedeSezioneStaccataTAR : Bool
  capoluogoProvincia : Bool
  /-- inhabitants at 9 March 1999 -/
  abitanti1999 : Nat
  /-- distance in km from the regional capital -/
  distanzaCapoluogoRegioneKm : Nat
  /-- within the staffing quotas already employed in the secretariats, no
  increase of members, no greater burden on the State budget -/
  invarianzaOneri : Bool

/-- @fonte tu_giustizia_trib 1 2
«Nei comuni sedi di corte di appello, o di sezioni staccate di corte di
appello ovvero di sezioni staccate di tribunali amministrativi regionali o
comunque capoluoghi di provincia con oltre 120.000 abitanti alla data del 9
marzo 1999, distanti non meno di 100 chilometri dal comune capoluogo di
regione, sono istituite sezioni staccate». The 100 km condition is read as
applying to every alternative; the cost-neutrality limits are a condition. -/
def sezioneStaccataIstituita (c : ComuneSezioneStaccata) : Bool :=
  (c.sedeCorteAppello || c.sedeSezioneStaccataCorteAppello || c.sedeSezioneStaccataTAR ||
    (c.capoluogoProvincia && decide (c.abitanti1999 > 120000)))
  && decide (c.distanzaCapoluogoRegioneKm ≥ 100) && c.invarianzaOneri

/-- @fonte tu_giustizia_trib 1 3
In the autonomous provinces of Trento and Bolzano the first and second degree
courts have competence over the territory of the province (not the region).
Returns the territorial unit ("provincia" or "regione") whose territory the
court of degree `g` covers. -/
def ambitoCompetenzaCorte (t : Territorio) (g : Grado) : String :=
  if t.provinciaAutonoma then t.provincia
  else match g with
    | .primo => t.provincia
    | .secondo => t.regione

/-- @fonte tu_giustizia_trib 1 4
«Le corti …, il numero delle relative sezioni e i corrispondenti organici sono
indicati nelle tabelle A e B». The tables are inputs; the number of sections
of a court is what tabella A/B says unless changed by the decree of c. 5
(tabella A supplied in `Allegati.numeroSezioniPrimo`/`numeroSezioniSecondo`,
TabelleAB.lean). -/
def numeroSezioni (tabella : String → Nat) (adeguamentoDM : String → Option Nat)
    (corte : String) : Nat :=
  (adeguamentoDM corte).getD (tabella corte)

/-- @fonte tu_giustizia_trib 1 5
The number of sections «puo' essere adeguato, in relazione al flusso medio dei
processi, con decreto del Ministro dell'economia e delle finanze di concerto
con il Ministro della giustizia». Valid only with both ministers and grounded
on the average flow of cases. -/
def adeguamentoSezioniValido (decretoMEF concertoGiustizia motivatoFlussoMedio : Bool) : Bool :=
  decretoMEF && concertoGiustizia && motivatoFlussoMedio

/-! ## Art. 2 — La giurisdizione tributaria -/

/-- @fonte tu_giustizia_trib 2 1
«La giurisdizione tributaria e' esercitata dai magistrati tributari … e dai
giudici tributari presenti nel ruolo unico nazionale». -/
def esercitaGiurisdizioneTributaria (c : Componente) (inRuoloUnico : Bool) : Bool :=
  match c with
  | .magistratoTributario => true
  | .giudiceTributario => inRuoloUnico
  | .altroMagistrato _ => inRuoloUnico

/-- An entry for ordering a ruolo. -/
structure VoceRuolo where
  /-- seniority of service in the qualifica, days -/
  anzianitaServizio : Nat
  /-- birth date (smaller = older) -/
  nascita : Giorno
  /-- total score for titles in the selection (bandi from 3 Aug 2011), if any -/
  punteggioTitoli : Option Nat := none
  deriving Repr

/-- @fonte tu_giustizia_trib 2 1-bis
Ruolo unico of the magistrati tributari: «secondo la rispettiva anzianita' di
servizio nella qualifica. In caso di pari anzianita' … secondo la maggiore
anzianita' anagrafica»; published yearly by January. `precede a b` = a comes
before b. -/
def precedeRuoloMagistrati (a b : VoceRuolo) : Bool :=
  decide (a.anzianitaServizio > b.anzianitaServizio) ||
  (decide (a.anzianitaServizio = b.anzianitaServizio) && decide (a.nascita < b.nascita))

/-- @fonte tu_giustizia_trib 2 1-bis
«reso pubblico annualmente, entro il mese di gennaio»: publication month is
compliant if month ≤ 1 of the year. -/
def pubblicazioneRuoloTempestiva (mesePubblicazione : Nat) : Bool := decide (mesePubblicazione ≤ 1)

/-- @fonte tu_giustizia_trib 2 2
Ruolo unico of the giudici tributari: by seniority in the qualifica, but those
appointed under bandi from 3 Aug 2011 by their total titles score; ties
(equal seniority or equal score) by age. Two judges are compared by score
when both have one, otherwise by seniority. Published yearly by January from
2013 on.
@parziale the text does not say how judges ranked by score compare with those
ranked by seniority -/
def precedeRuoloGiudici (a b : VoceRuolo) : Bool :=
  match a.punteggioTitoli, b.punteggioTitoli with
  | some pa, some pb => decide (pa > pb) || (decide (pa = pb) && decide (a.nascita < b.nascita))
  | _, _ => precedeRuoloMagistrati a b

/-- Recruitment channel of a magistrato tributario: valid only through the
concorso (see `reclutabileMagistratoTributario` after art. 9 for art. 2 c. 3). -/
def reclutamentoValido (perConcorsoArt5 : Bool) : Bool := perConcorsoArt5

/-- @fonte tu_giustizia_trib 2 4
«L'organico dei magistrati tributari e' individuato in 448 unita' presso le
corti … di primo grado e 128 unita' presso le corti … di secondo grado». -/
def organicoMagistratiTributari : Grado → Nat
  | .primo => 448
  | .secondo => 128

theorem organico_totale : organicoMagistratiTributari .primo + organicoMagistratiTributari .secondo = 576 := by decide

/-! ## Art. 3 — Composizione delle corti -/

/-- Facts for the president of a court. -/
structure IncaricoPresidente where
  /-- years since effective start of functions -/
  anniEsercizio : Nat
  rinnovato : Bool
  /-- positive assessment of the first three years by the Consiglio di presidenza -/
  valutazionePositivaPrimoTriennio : Bool

/-- @fonte tu_giustizia_trib 3 1
«L'incarico ha durata quadriennale … ed e' rinnovabile per una sola volta e
per un uguale periodo, previa valutazione positiva … dell'attivita' svolta nel
primo triennio». Maximum duration in years given renewal. -/
def durataIncaricoPresidente (i : IncaricoPresidente) : Nat :=
  if i.rinnovato && i.valutazionePositivaPrimoTriennio then 8 else 4

/-- @fonte tu_giustizia_trib 3 1
Renewal is possible only once and only after a positive assessment. -/
def rinnovoAmmesso (giaRinnovato valutazionePositiva : Bool) : Bool :=
  !giaRinnovato && valutazionePositiva

/-- @fonte tu_giustizia_trib 3 1
«Il Presidente non puo' essere nominato tra soggetti che raggiungeranno l'eta'
pensionabile entro i quattro anni successivi alla data di scadenza del
termine per la presentazione della domanda». Dates in days; 4 years = 4×365. -/
def nominabilePresidente (scadenzaDomanda dataEtaPensionabile : Giorno) : Bool :=
  decide (dataEtaPensionabile > scadenzaDomanda + 4 * 365)

/-- @fonte tu_giustizia_trib 3 2
After a negative assessment, and anyway after the eighth year, the president
returns at request to functions of section president in the same court or
the court of origin. Returns whether the presidency ends. -/
def cessazionePresidenza (valutazioneNegativa : Bool) (anniEsercizio : Nat) : Bool :=
  valutazioneNegativa || decide (anniEsercizio ≥ 8)

/-- A section president as candidate substitute. -/
structure PresidenteSezione where
  anzianitaIncarico : Nat
  nascita : Giorno

/-- @fonte tu_giustizia_trib 3 3
The court president is replaced in non-judicial functions «dal presidente di
sezione con maggiore anzianita' nell'incarico subordinatamente d'eta'».
`a` precedes `b` as substitute. -/
def precedeSostituto (a b : PresidenteSezione) : Bool :=
  decide (a.anzianitaIncarico > b.anzianitaIncarico) ||
  (decide (a.anzianitaIncarico = b.anzianitaIncarico) && decide (a.nascita < b.nascita))

/-- @fonte tu_giustizia_trib 3 4
«Il presidente della corte … con oltre quindici sezioni puo' delegare sue
attribuzioni non giurisdizionali» to section presidents. -/
def puoDelegare (numeroSezioni : Nat) (attribuzioneGiurisdizionale : Bool) : Bool :=
  decide (numeroSezioni > 15) && !attribuzioneGiurisdizionale

/-- @fonte tu_giustizia_trib 3 5
«A ciascuna sezione e' assegnato un presidente, un vice-presidente e non meno di
due magistrati o giudici tributari». -/
def sezioneRegolare (presidenti vicepresidenti giudici : Nat) : Bool :=
  decide (presidenti = 1) && decide (vicepresidenti = 1) && decide (giudici ≥ 2)

/-- @fonte tu_giustizia_trib 3 6
The collegial court is chaired by the section president or vice-president and
«giudica con numero invariabile di tre votanti». -/
def collegioRegolare (votanti : Nat) (presiedutoDaPresidenteOVice : Bool) : Bool :=
  decide (votanti = 3) && presiedutoDaPresidenteOVice

/-- @fonte tu_giustizia_trib 3 7
If a section lacks members for a panel, the court president designates
members of other sections, «prioritariamente tra i magistrati tributari».
Picks the substitutes: magistrati tributari first. -/
def designaSupplenti (mancanti : Nat) (altri : List Componente) : List Componente :=
  ((altri.filter (· == .magistratoTributario)) ++ (altri.filter (· != .magistratoTributario))).take mancanti

/-! ## Art. 4 — Presidenti delle corti e delle sezioni -/

/-- A candidate for a presidential or vice-presidential post. -/
structure Candidato where
  provenienza : Componente
  /-- in service or retired: both allowed -/
  anniFunzioniGiudiceTributario : Nat := 0
  anniFunzioniGiudiceSecondoGrado : Nat := 0
  laureaGiurisprudenzaOEconomia : Bool := false

/-- Posts covered by art. 4. -/
inductive PostoDirettivo
  | presidenteCorte | presidenteSezione | vicepresidenteSezione
  deriving DecidableEq, Repr

/-- magistrati tributari or ordinari, amministrativi, contabili, militari, in
service or retired. -/
def magistratoTogatoOTributario : Componente → Bool
  | .magistratoTributario => true
  | .altroMagistrato _ => true
  | .giudiceTributario => false

/-- @fonte tu_giustizia_trib 4 1
Presidents of first degree courts: among magistrati tributari or ordinari,
amministrativi, contabili or militari, by the art. 17 ranking. -/
def eleggibilePresidenteCortePrimo (c : Candidato) : Bool := magistratoTogatoOTributario c.provenienza

/-- @fonte tu_giustizia_trib 4 2
Section presidents (first degree): same pool as c. 1; vice-presidents: that
pool or members with ≥ 5 years as giudice tributario holding a degree in law
or economics. -/
def eleggibilePrimoGrado (p : PostoDirettivo) (c : Candidato) : Bool :=
  match p with
  | .presidenteCorte | .presidenteSezione => magistratoTogatoOTributario c.provenienza
  | .vicepresidenteSezione =>
      magistratoTogatoOTributario c.provenienza ||
      (decide (c.anniFunzioniGiudiceTributario ≥ 5) && c.laureaGiurisprudenzaOEconomia)

/-- @fonte tu_giustizia_trib 4 3
Presidents of second degree courts: same pool as c. 1. -/
def eleggibilePresidenteCorteSecondo (c : Candidato) : Bool := magistratoTogatoOTributario c.provenienza

/-- @fonte tu_giustizia_trib 4 4
Second degree: section presidents from the c. 3 pool; vice-presidents from
that pool or members with ≥ 10 years as second-degree giudice tributario and
a degree in law or economics. -/
def eleggibileSecondoGrado (p : PostoDirettivo) (c : Candidato) : Bool :=
  match p with
  | .presidenteCorte | .presidenteSezione => magistratoTogatoOTributario c.provenienza
  | .vicepresidenteSezione =>
      magistratoTogatoOTributario c.provenienza ||
      (decide (c.anniFunzioniGiudiceSecondoGrado ≥ 10) && c.laureaGiurisprudenzaOEconomia)

/-! ## Art. 5 — Concorso per magistrato tributario -/

/-- @fonte tu_giustizia_trib 5 1
The concorso is for posts vacant and those that «si renderanno vacanti nel
quadriennio successivo». Posts that can be put out. -/
def postiBandibili (vacanti vacanzeQuadriennio : Nat) : Nat := vacanti + vacanzeQuadriennio

/-- Parts of the exam. -/
inductive Prova
  | scritta | orale
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 5 2
«Il concorso per esami consiste in una prova scritta … e in una prova orale».
@parziale the procedure of art. 8 R.D. 1860/1925 and the electronic-test
decree are external -/
def proveConcorso : List Prova := [.scritta, .orale]

/-- Written papers, c. 3. -/
inductive Elaborato
  | teoricoTributario | teoricoCivileOCommerciale | sentenzaTributaria
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 5 3
Two theoretical papers (tax law; civil or commercial law) and a
theoretical-practical test: drafting a judgment in tax matters. -/
def elaboratiScritti : List Elaborato := [.teoricoTributario, .teoricoCivileOCommerciale, .sentenzaTributaria]

/-- Oral subjects, c. 4 a)–i). -/
inductive MateriaOrale
  | tributarioEProcessuale | civileEProcessuale | penaleTributario | costituzionaleEAmministrativo
  | commerciale | unioneEuropea | contabilitaBilancio | informaticaGiuridica | linguaStraniera
  deriving DecidableEq, Repr

/-- Languages admissible for c. 4 i). -/
inductive Lingua
  | inglese | spagnolo | francese | tedesco | italiano | altra
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 5 4
Oral subjects a)–h) plus i) a conversation in a foreign language chosen by
the candidate «fra le seguenti: inglese, spagnolo, francese e tedesco». -/
def materieOrali : List MateriaOrale :=
  [.tributarioEProcessuale, .civileEProcessuale, .penaleTributario, .costituzionaleEAmministrativo,
   .commerciale, .unioneEuropea, .contabilitaBilancio, .informaticaGiuridica, .linguaStraniera]

/-- @fonte tu_giustizia_trib 5 4 i
Language admissible for the oral conversation. -/
def linguaAmmessa : Lingua → Bool
  | .inglese | .spagnolo | .francese | .tedesco => true
  | _ => false

/-- Scores of a candidate. Written in twentieths, oral in tenths, whole
points only («Non sono ammesse frazioni di punto»). -/
structure Punteggi where
  scritti : List Nat          -- one per elaborato, /20
  orali : List Nat            -- subjects a)–h), /10
  linguaSufficiente : Bool

/-- @fonte tu_giustizia_trib 5 5
«Sono ammessi alla prova orale i candidati che ottengono un punteggio non
inferiore a dodici ventesimi in ciascun elaborato». -/
def ammessoOrale (p : Punteggi) : Bool :=
  p.scritti.length == 3 && p.scritti.all (· ≥ 12)

/-- @fonte tu_giustizia_trib 5 5
Idoneità: ≥ 6/10 in each of a)–h), sufficiency in the language, «e comunque
una votazione complessiva nelle due prove non inferiore a novanta punti». -/
def idoneo (p : Punteggi) : Bool :=
  ammessoOrale p && p.orali.length == 8 && p.orali.all (· ≥ 6) && p.linguaSufficiente &&
  decide (p.scritti.foldl (· + ·) 0 + p.orali.foldl (· + ·) 0 ≥ 90)

/-- @fonte tu_giustizia_trib 5 5
The reasons for each mark are the bare number; an insufficient mark is
motivated with «non idoneo». -/
def motivazioneGiudizio (punteggio : Nat) (sufficiente : Bool) : String :=
  if sufficiente then toString punteggio else "non idoneo"

-- Minimum scores give 36 + 48 = 84 < 90: the 90-point floor binds.
theorem minimi_non_bastano :
    idoneo ⟨[12,12,12], [6,6,6,6,6,6,6,6], true⟩ = false := by decide
theorem idoneo_esempio :
    idoneo ⟨[14,14,14], [6,6,6,6,6,6,6,6], true⟩ = true := by decide

/-- @fonte tu_giustizia_trib 5 6
University teachers «delle lingue indicate dai candidati ammessi alla prova
orale» are appointed to the commission once the written papers are assessed:
the languages for which a teacher is appointed are those chosen by the
admitted candidates (each language once). -/
def lingueDocentiCommissione (candidati : List (Punteggi × Lingua)) : List Lingua :=
  ((candidati.filter (fun c => ammessoOrale c.1)).map (·.2)).eraseDups

/-- @fonte tu_giustizia_trib 5 6
The teachers sit «in soprannumero» and only «limitatamente alle prove orali
relative alla lingua straniera della quale sono docenti»: a teacher of
`linguaDocente` takes part in an oral test only if it is the language
conversation (c. 4 i) in that language, and only after the written papers
have been assessed. -/
def docenteLinguaPartecipa (valutazioneScrittiTerminata : Bool) (linguaDocente : Lingua)
    (materia : MateriaOrale) (linguaCandidato : Lingua) : Bool :=
  valutazioneScrittiTerminata && materia == .linguaStraniera && linguaDocente == linguaCandidato

/-- @fonte tu_giustizia_trib 5 7
For posts in the province of Bolzano the requirements of D.P.R. 752/1976
apply, and the language conversation «deve svolgersi in una lingua diversa
rispetto a quella obbligatoria per il conseguimento dell'impiego».
@parziale the D.P.R. 752/1976 requirements are external (input) -/
def linguaBolzanoValida (requisitiDPR752 : Bool) (scelta obbligatoria : Lingua) : Bool :=
  requisitiDPR752 && linguaAmmessa scelta && scelta != obbligatoria

/-! ## Art. 6 — Requisiti per l'ammissione al concorso -/

/-- Degree titles. -/
inductive Laurea
  | giurisprudenza (anniCorso : Nat)
  | lm56 | lm77 | previgenteEquiparata | altra
  deriving DecidableEq, Repr

structure RequisitiConcorso where
  laurea : Laurea
  cittadinoItaliano : Bool          -- a)
  dirittiCivili : Bool              -- b)
  condottaIncensurabile : Bool      -- c)
  dichiaratoNonIdoneo : Nat         -- d) times, at the deadline
  altriRequisitiLegge : Bool        -- e)

/-- @fonte tu_giustizia_trib 6 1
Degree in law (≥ 4-year course), LM-56, LM-77 or equivalent older titles, and
a)–e); d) «non essere stati dichiarati per tre volte non idonei». -/
def ammessoConcorso (r : RequisitiConcorso) : Bool :=
  let titolo := match r.laurea with
    | .giurisprudenza n => decide (n ≥ 4)
    | .lm56 | .lm77 | .previgenteEquiparata => true
    | .altra => false
  titolo && r.cittadinoItaliano && r.dirittiCivili && r.condottaIncensurabile &&
  decide (r.dichiaratoNonIdoneo < 3) && r.altriRequisitiLegge

/-! ## Art. 7 — Indizione del concorso e prova scritta -/

/-- @fonte tu_giustizia_trib 7 1
«Il concorso … si svolge con cadenza di norma annuale». Interval in years
between two concorsi that respects the norm. -/
def cadenzaRegolare (anniTraConcorsi : Nat) : Bool := decide (anniTraConcorsi ≤ 1)

/-- @fonte tu_giustizia_trib 7 2
The concorso is called by MEF decree upon a conforming resolution of the
Consiglio di presidenza, which sets the number of posts; place and calendar
by later decrees published in the Gazzetta Ufficiale. -/
def bandoValido (decretoMEF deliberaConformeCPGT luogoCalendarioInGU : Bool) : Bool :=
  decretoMEF && deliberaConformeCPGT && luogoCalendarioInGU

/-- @fonte tu_giustizia_trib 7 3
Applications online to the MEF per the bando; non-conforming applications are
not admitted; the exclusion is notified «almeno trenta giorni prima dello
svolgimento della prova scritta». -/
def ammessoDomanda (telematica conformeBando : Bool) : Bool := telematica && conformeBando

/-- @fonte tu_giustizia_trib 7 3 -/
def esclusioneComunicataInTempo (comunicazione provaScritta : Giorno) : Bool :=
  decide (comunicazione + 30 ≤ provaScritta)

/-- @fonte tu_giustizia_trib 7 4
«In considerazione del numero delle domande, la prova scritta puo' aver luogo
contemporaneamente in Roma e in altre sedi, assicurando il collegamento a
distanza». Multi-site test valid only with Rome among the sites and a remote
link. -/
def provaMultisedeValida (sedi : List String) (collegamentoDistanza : Bool) : Bool :=
  sedi.length ≤ 1 || (sedi.contains "Roma" && collegamentoDistanza)

/-- Vigilance committee at a non-Rome site. -/
structure ComitatoVigilanza where
  /-- seniority in years of the five members -/
  anzianita : List Nat
  /-- seniority of the president -/
  anzianitaPresidente : Nat
  presentiSeduta : Nat

/-- @fonte tu_giustizia_trib 7 5
Five magistrates, the president with ≥ 8 years of service; each sitting needs
at least three members present. -/
def comitatoValido (c : ComitatoVigilanza) : Bool :=
  c.anzianita.length == 5 && decide (c.anzianitaPresidente ≥ 8) && decide (c.presentiSeduta ≥ 3)

/-- @fonte tu_giustizia_trib 7 5
Absent president replaced «dal magistrato piu' anziano». -/
def sostitutoPresidenteComitato (anzianita : List (String × Nat)) : Option String :=
  (anzianita.foldl (fun acc x => match acc with
    | none => some x
    | some y => if x.2 > y.2 then some x else some y) none).map (·.1)

/-- @fonte tu_giustizia_trib 7 6
«Le spese per il concorso sono poste a carico del candidato nella misura
forfettaria di euro 50», updated every three years by ISTAT FOI index.
`indice` = (num, den) of the index change since the last update. -/
def contributoConcorso (aggiornamento : Option (Int × Int)) : Euro :=
  match aggiornamento with
  | none => 5000
  | some (n, d) => 5000 * n / d

theorem contributo_base : contributoConcorso none = 5000 := by decide

/-! ## Art. 8 — Commissione di concorso -/

/-- @fonte tu_giustizia_trib 8 1
The commission is appointed «entro il quindicesimo giorno antecedente l'inizio
della prova scritta» by MEF decree after a CPGT resolution. -/
def nominaCommissioneTempestiva (nomina inizioScritta : Giorno) : Bool :=
  decide (nomina ≤ inizioScritta - 15)

/-- Composition of the commission. -/
structure Commissione where
  presidenteCorte : Bool              -- president of a 1st or 2nd degree court
  magistrati : List Nat               -- seniority in years of each
  professori : Nat
  professoriDirittoTributario : Nat
  avvocatiCassazionisti : Nat
  commercialisti : List Nat           -- seniority in years
  /-- any member taught in preparation schools in the previous 10 years -/
  docenzaScuolePreparazione10Anni : Bool

/-- @fonte tu_giustizia_trib 8 2
President of a court, 20 magistrates with ≥ 15 years, 4 university
professors (2 of tax law), 2 avvocati cassazionisti, 2 commercialisti with ≥
15 years; nobody who taught in preparation schools in the previous ten years. -/
def commissioneValida (c : Commissione) : Bool :=
  c.presidenteCorte && c.magistrati.length == 20 && c.magistrati.all (· ≥ 15) &&
  c.professori == 4 && c.professoriDirittoTributario == 2 && c.avvocatiCassazionisti == 2 &&
  c.commercialisti.length == 2 && c.commercialisti.all (· ≥ 15) && !c.docenzaScuolePreparazione10Anni

/-- @fonte tu_giustizia_trib 8 3
If the commission cannot be completed, the CPGT appoints ex officio
magistrates who did not consent to exoneration; nobody who sat on the
commission «in uno dei tre concorsi precedenti». -/
def nominabileDUfficio (concorsiPrecedentiInCommissione : List Nat) : Bool :=
  -- list of distances (1 = last concorso) of past participations
  !concorsiPrecedentiInCommissione.any (· ≤ 3)

/-- @fonte tu_giustizia_trib 8 4
The CPGT may revoke a member who without adequate justification misses one
criteria-setting sitting «o comunque a due sedute di seguito». -/
def revocabile (assenzaSedutaCriteri : Bool) (assenzeConsecutive : Nat) (giustificato : Bool) : Bool :=
  !giustificato && (assenzaSedutaCriteri || decide (assenzeConsecutive ≥ 2))

/-- @fonte tu_giustizia_trib 8 5
Members may be magistrates or professors «a riposo da non piu' di due anni»
who met the requirements on leaving service. -/
def nominabileARiposo (anniDaRiposo : Nat) (requisitiAllaCessazione : Bool) : Bool :=
  decide (anniDaRiposo ≤ 2) && requisitiAllaCessazione

/-- @fonte tu_giustizia_trib 8 6
If the president is absent, «dal magistrato con maggiore anzianita' di servizio
presente in ciascuna seduta». -/
def sostitutoPresidenteCommissione (presenti : List (String × Nat)) : Option String :=
  sostitutoPresidenteComitato presenti

/-- @fonte tu_giustizia_trib 8 7
If more than 300 candidates completed the written test, after assessing at
least 20 candidates in plenary the president forms two subcommissions, each
assigned half of the candidates. -/
def sottocommissioniNecessarie (candidatiScritto valutatiPlenaria : Nat) : Bool :=
  decide (candidatiScritto > 300) && decide (valutatiPlenaria ≥ 20)

/-- @fonte tu_giustizia_trib 8 7
Written papers: each subcommission split in three colleges of ≥ 3 members;
«In caso di parita' di voti, prevale quello di chi presiede». -/
def esitoVotoCollegio (favorevoli contrari : Nat) (votoPresidenteFavorevole : Bool) : Bool :=
  if favorevoli = contrari then votoPresidenteFavorevole else decide (favorevoli > contrari)

/-- @fonte tu_giustizia_trib 8 7 -/
def collegioCorrezioneValido (componenti : Nat) : Bool := decide (componenti ≥ 3)

/-- @fonte tu_giustizia_trib 8 8
R.D. 1860/1925 artt. 7, 12–16 and D.Lgs. 160/2006 apply «in quanto compatibili
e per quanto non espressamente previsto». The external rule applies only in
the gap and when compatible. -/
def normaSuppletivaApplicabile (espressamentePrevisto compatibile : Bool) : Bool :=
  !espressamentePrevisto && compatibile

/-- @fonte tu_giustizia_trib 8 9
Exoneration from judicial functions runs «dall'insediamento del magistrato
sino alla formazione della graduatoria finale». -/
def esonerato (insediamento graduatoria oggi : Giorno) : Bool :=
  decide (insediamento ≤ oggi) && decide (oggi < graduatoria)

/-- @fonte tu_giustizia_trib 8 10
Secretariat by MEF staff of the «Area funzionari», coordinated by the head of
the competent office of the Dipartimento della giustizia tributaria. -/
def segretarioCommissioneValido (areaFunzionariMEF : Bool) : Bool := areaFunzionariMEF

/-! ## Art. 9 — Nomina e tirocinio -/

/-- @fonte tu_giustizia_trib 9 1
Successful candidates are ranked by total score and appointed in that order
«nei limiti dei posti messi a concorso»; preference titles must be filed by
the day of the oral test. Returns the appointed (top `posti` of the ranking). -/
def nominati (graduatoria : List (String × Nat)) (posti : Nat) : List String :=
  ((graduatoria.mergeSort (fun a b => a.2 ≥ b.2)).take posti).map (·.1)

/-- @fonte tu_giustizia_trib 9 1 -/
def titoliPreferenzaValidi (deposito provaOrale : Giorno) : Bool := decide (deposito ≤ provaOrale)

/-- @fonte tu_giustizia_trib 9 1-bis
The MEF may ask to assign to further idonei «un numero di ulteriori posti non
superiore al doppio del decimo di quelli messi a concorso», within hiring
capacity. -/
def maxPostiUlteriori (postiConcorso : Nat) : Nat := 2 * postiConcorso / 10

theorem ulteriori_100 : maxPostiUlteriori 100 = 20 := by decide
/-- «il doppio del decimo» of 15 posts is 3 (not 2 × ⌊1.5⌋ = 2). -/
theorem ulteriori_15 : maxPostiUlteriori 15 = 3 := by decide

/-- @fonte tu_giustizia_trib 9 1-bis
Further posts go to idonei «secondo l'ordine della graduatoria»: the idonei
after the first `posti` in the ranking, up to the number granted (capped at
`maxPostiUlteriori`). -/
def nominatiUlteriori (graduatoria : List (String × Nat)) (posti richiesti : Nat) : List String :=
  (((graduatoria.mergeSort (fun a b => a.2 ≥ b.2)).drop posti).take
    (min richiesti (maxPostiUlteriori posti))).map (·.1)

/-- @fonte tu_giustizia_trib 9 2
Training in «due sessioni consecutive della durata di tre mesi ciascuna»; a
workload is assigned in the second session. Total months. -/
def durataTirocinioMesi : Nat := 2 * 3

/-- Outcome of training. -/
inductive EsitoTirocinio
  | idoneo | nuovoTirocinio | cessazione
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 9 3
Negative assessment → new six-month training; «la seconda deliberazione
negativa determina la cessazione del rapporto di impiego». -/
def esitoTirocinio (valutazioniNegative : Nat) : EsitoTirocinio :=
  if valutazioniNegative = 0 then .idoneo
  else if valutazioniNegative = 1 then .nuovoTirocinio
  else .cessazione

/-- @fonte tu_giustizia_trib 9 3 -/
def durataSecondoTirocinioMesi : Nat := 6

/-- @fonte tu_giustizia_trib 2 3
«I magistrati tributari sono reclutati secondo le modalita' previste dagli
articoli da 5 a 8»: a candidate becomes magistrato tributario only if admitted
to the concorso (art. 6), declared idoneo (art. 5 c. 5) and placed within the
posts put out (art. 9 c. 1). `posizione` is the 0-based place in the ranking
of the idonei. -/
def reclutabileMagistratoTributario (r : RequisitiConcorso) (p : Punteggi)
    (posizione postiConcorso : Nat) : Bool :=
  ammessoConcorso r && idoneo p && decide (posizione < postiConcorso)

/-! ## Art. 10 — Componenti delle corti di secondo grado -/

/-- @fonte tu_giustizia_trib 10 1
Second degree judges: magistrati tributari with «anzianita' nelle corti di
primo grado non inferiore a tre anni», and the giudici tributari of the ruolo
unico. -/
def nominabileSecondoGrado (c : Componente) (anniPrimoGrado : Nat) (inRuoloUnico : Bool) : Bool :=
  match c with
  | .magistratoTributario => decide (anniPrimoGrado ≥ 3)
  | .giudiceTributario => inRuoloUnico
  | .altroMagistrato _ => false

/-! ## Art. 11 — Formazione continua -/

/-- Bodies that may run the training courses. -/
inductive EnteFormatore
  | scuolaNazionaleAmministrazione | universitaAccreditata | altroEntePubblico | altro
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 11 1
Courses are run under a convention «prioritariamente, dalla Scuola nazionale
dell'amministrazione … o, subordinatamente, dalle universita' accreditate … o
da altri enti pubblici». A body may be chosen only if it is eligible and,
for the subordinate ones, the SNA is not available.
@parziale criteria and modalities of training are left to the CPGT
regulation -/
def formatoreAmmesso (e : EnteFormatore) (snaDisponibile : Bool) : Bool :=
  match e with
  | .scuolaNazionaleAmministrazione => true
  | .universitaAccreditata | .altroEntePubblico => !snaDisponibile
  | .altro => false

/-- @fonte tu_giustizia_trib 11 1
SNA courses must be «con modalita' separate e corsi distinti rispetto ai corsi
di formazione destinati all'amministrazione finanziaria». -/
def corsoSNARegolare (distintoDaCorsiAmministrazioneFinanziaria : Bool) : Bool :=
  distintoDaCorsiAmministrazioneFinanziaria

/-- @fonte tu_giustizia_trib 11 1
The annual training programme is «comunicato al Ministero dell'economia e
delle finanze entro il mese di luglio dell'anno precedente lo svolgimento dei
corsi». -/
def programmaFormazioneTempestivo (comunicazione : Mese) (annoCorsi : Nat) : Bool :=
  decide (comunicazione.indice ≤ (Mese.mk (annoCorsi - 1) 7).indice)

/-! ## Art. 12 — Sezioni e collegi -/

/-- @fonte tu_giustizia_trib 12 1
Specialised sections are set up by the CPGT for the controversial issues it
identifies. A section is specialised for a question if the CPGT measure
lists it. -/
def sezioneSpecializzata (questioniProvvedimento : List String) (q : String) : Bool :=
  questioniProvvedimento.contains q

/-- Composition a case requires. -/
inductive Composizione
  | monocratica | collegiale
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 12 2
The president assigns the appeal to a section taking account first of
specialisation, then chronological and random criteria; in first degree to
the single judge in the art. 49 cases. Returns the candidate sections:
the specialised ones if any, else all. -/
def sezioniCandidate (sezioni : List (Nat × List String)) (questione : String) : List Nat :=
  let spec := sezioni.filter (fun s => s.2.contains questione)
  (if spec.isEmpty then sezioni else spec).map (·.1)

/-- @fonte tu_giustizia_trib 12 2 -/
def composizioneAssegnata (g : Grado) (casoArt49 : Bool) : Composizione :=
  if g == .primo && casoArt49 then .monocratica else .collegiale

/-- @fonte tu_giustizia_trib 12 3
A judge who finds the case should have gone to another composition remits it
to the section president for reassignment. -/
def rimessioneComposizione (assegnata dovuta : Composizione) : Bool := assegnata != dovuta

/-- @fonte tu_giustizia_trib 12 4
Each year the section president sets the hearing calendar and each quarter
the panels, per CPGT general criteria and the workloads. Calendar and panel
deadlines as (frequency in months). -/
def periodicitaMesi (calendario : Bool) : Nat := if calendario then 12 else 3

/-- @fonte tu_giustizia_trib 12 5
During the summer suspension of procedural deadlines, the sections named by
the president decide applications for interim suspension. -/
def sezioneFeriale (sezioniIndicate : List Nat) (s : Nat) (periodoFeriale domandaSospensione : Bool) : Bool :=
  !periodoFeriale || !domandaSospensione || sezioniIndicate.contains s

end LeanLeggi.Codice.GiustiziaTributaria
