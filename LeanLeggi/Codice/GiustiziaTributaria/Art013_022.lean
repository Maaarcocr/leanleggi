import LeanLeggi.Codice.GiustiziaTributaria.VocabolarioA
/-!
# TU giustizia tributaria (D.Lgs. 175/2024), artt. 13–22-quinquies
Requisiti, incompatibilità, nomina, durata, decadenza, status, trattamento
economico, responsabilità e disciplina.
-/
namespace LeanLeggi.Codice.GiustiziaTributaria
open LeanLeggi.Codice

/-! ## Art. 13 — Requisiti generali -/

structure RequisitiGiudice where
  cittadinoItaliano : Bool                 -- a)
  dirittiCiviliEPolitici : Bool            -- b)
  /-- c) convicted of non-negligent common crimes, crimes with custodial
  contravention, tax crimes, or subject to preventive/security measures -/
  condanneOMisure : Bool
  /-- d) age at the application deadline of the bando -/
  etaAllaScadenza : Nat
  idoneitaFisicaPsichica : Bool            -- e)
  /-- f) master's or four-year degree in law or economics/business -/
  laureaGiuridicaOEconomica : Bool

/-- @fonte tu_giustizia_trib 13 1
Requirements a)–f); d) «non avere superato … sessantasette anni di eta'». -/
def requisitiGeneraliGiudice (r : RequisitiGiudice) : Bool :=
  r.cittadinoItaliano && r.dirittiCiviliEPolitici && !r.condanneOMisure &&
  decide (r.etaAllaScadenza ≤ 67) && r.idoneitaFisicaPsichica && r.laureaGiuridicaOEconomica

/-- @fonte tu_giustizia_trib 13 1-bis
«Ai magistrati tributari si applicano le disposizioni relative ai requisiti
generali previste per i magistrati ordinari.» The ordinary-magistrate test is
an input. -/
def requisitiGeneraliComponente (c : Componente) (r : RequisitiGiudice) (requisitiMagistratiOrdinari : Bool) : Bool :=
  match c with
  | .magistratoTributario => requisitiMagistratiOrdinari
  | _ => requisitiGeneraliGiudice r

/-! ## Art. 14 — Incompatibilità -/

/-- A relative and what they do, for cc. 1 and 3. -/
structure Congiunto where
  rapporto : Rapporto
  /-- enrolled in a professional register -/
  iscrittoAlbo : Bool
  /-- authorised to technical assistance (art. 57) at the court's seat -/
  abilitatoAssistenzaPressoSede : Bool
  /-- carries on, also in non-individual form, the activities of c. 2 h) -/
  attivitaLetteraH : Bool
  /-- those activities are carried on at the seat of the magistrate's court
  (c. 1: «presso le cui sedi … esercitano») -/
  attivitaHPressoSede : Bool := false
  /-- where: in the region of the court -/
  nellaRegione : Bool
  /-- in a province bordering the region (for 1st degree) -/
  inProvinciaConfinante : Bool
  /-- in a region bordering the region (for 2nd degree) -/
  inRegioneConfinante : Bool

/-- @fonte tu_giustizia_trib 14 1
Ord. giud. Titolo I capo II applies to magistrati tributari «in quanto
compatibili» (input); they may not sit in courts at whose seats relatives up
to 2nd degree, affines in 1st degree, spouse or cohabitant are authorised to
technical assistance or, if enrolled in a register, do the h) activities
(both at the seat of that court: «presso le cui sedi»).
@parziale the R.D. 12/1941 incompatibilities are an input -/
def incompatibileMagistratoSede (incompatibilitaOrdGiud : Bool) (congiunti : List Congiunto) : Bool :=
  incompatibilitaOrdGiud ||
  congiunti.any (fun c => rapportoStretto c.rapporto &&
    (c.abilitatoAssistenzaPressoSede || (c.iscrittoAlbo && c.attivitaLetteraH && c.attivitaHPressoSede)))

/-- Causes of incompatibility, c. 2 a)–l). -/
inductive CausaIncompatibilita
  | parlamentare                         -- a)
  | consigliereOAmministratoreEnteImpositore  -- b)
  | dipendenteAgenzie                    -- c)
  | guardiaDiFinanza                     -- d)
  | concessionarioRiscossione            -- e)
  | prefetto                             -- f)
  | dirigentePartito                     -- g)
  | consulenteTributario                 -- h)
  | forzeArmateOPolizia                  -- i)
  | iscrittoAlboArt57ConAttivitaH        -- l)
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 14 2
«Non possono essere giudici … finche' permangono in attivita' di servizio o
nell'esercizio delle rispettive funzioni o attivita' professionali» those in
a)–l). Incompatible while any cause is active. -/
def incompatibileGiudice (causeAttive : List CausaIncompatibilita) : Bool := !causeAttive.isEmpty

/-- @fonte tu_giustizia_trib 14 3
First degree: relatives (strict) doing h) activities, enrolled in a register,
in the region or bordering provinces; second degree: in the region or
bordering regions. -/
def incompatibileParentela (g : Grado) (congiunti : List Congiunto) : Bool :=
  congiunti.any fun c => rapportoStretto c.rapporto && c.iscrittoAlbo && c.attivitaLetteraH &&
    (c.nellaRegione || match g with
      | .primo => c.inProvinciaConfinante
      | .secondo => c.inRegioneConfinante)

/-- @fonte tu_giustizia_trib 14 4
«Non possono essere componenti dello stesso collegio i coniugi, i conviventi,
nonche' i parenti ed affini entro il quarto grado.» -/
def incompatibiliStessoCollegio : Rapporto → Bool
  | .coniuge | .convivente => true
  | .parente g | .affine g => decide (g ≤ 4)
  | .nessuno => false

/-- @fonte tu_giustizia_trib 14 5
«Nessuno puo' essere componente di piu' corti». -/
def appartenenzaValida (corti : List String) : Bool := decide (corti.length ≤ 1)

/-- @fonte tu_giustizia_trib 14 6
Judges who fall into c. 2 a) or b), or are appointed constitutional judges,
are suspended until the incompatibility ends, then resume, also in excess. -/
def sospesoPerIncompatibilita (causeAttive : List CausaIncompatibilita) (giudiceCostituzionale : Bool) : Bool :=
  causeAttive.contains .parlamentare || causeAttive.contains .consigliereOAmministratoreEnteImpositore ||
  giudiceCostituzionale

/-- @fonte tu_giustizia_trib 14 6-bis
«All'accertamento della sussistenza delle cause di incompatibilita' … provvede
il Consiglio di presidenza». -/
def organoAccertamentoIncompatibilita : Organo := .consiglioPresidenza

/-! ## Art. 15 — Procedimenti di nomina -/

/-- @fonte tu_giustizia_trib 15 1
Appointments by MEF decree «previa deliberazione conforme del Consiglio di
presidenza». -/
def nominaValida (decretoMEF deliberaConformeCPGT : Bool) : Bool := decretoMEF && deliberaConformeCPGT

/-- A person on the list for a post. -/
structure Aspirante where
  nome : String
  categoriaAmmessa : Bool
  disponibilitaComunicata : Bool
  requisiti : Bool

/-- @fonte tu_giustizia_trib 15 2
Later appointments are made from lists per court of everyone in the
categories of artt. 4, 5 and 10 who declared availability and meets the
requirements. -/
def elencoNomina (as : List Aspirante) : List String :=
  (as.filter fun a => a.categoriaAmmessa && a.disponibilitaComunicata && a.requisiti).map (·.nome)

/-- @fonte tu_giustizia_trib 15 3
Second degree posts are assigned so as to reach progressively two thirds of
judges drawn from ordinary, administrative, military and accounting
magistrates (serving or retired) or retired avvocati dello Stato. Whether
the next post must go to that group. -/
def postoRiservatoTogati (togati totale : Nat) : Bool := decide (3 * togati < 2 * (totale + 1))

/-! ## Art. 16 — Giuramento -/

/-- @fonte tu_giustizia_trib 16 1
The oath formula, before taking office. -/
def formulaGiuramento : String :=
  "Giuro di essere fedele alla Repubblica italiana, di osservare lealmente le leggi dello Stato e di adempiere con coscienza ai doveri inerenti al mio ufficio"

/-- @fonte tu_giustizia_trib 16 1 -/
def immissioneConsentita (giuramentoPrestato : Bool) : Bool := giuramentoPrestato

/-- Who swears. -/
inductive Giurante
  | presidenteCorte (g : Grado)
  | presidenteSezioneOAltro (g : Grado)
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 16 2
Presidents of second-degree courts swear before the president of the CPGT. -/
def davantiAChiGiuraPresidenteSecondo : Organo := .presidenteConsiglioPresidenza

/-- @fonte tu_giustizia_trib 16 3
Presidents of first-degree courts swear before the president of the second
degree court of the district. -/
def davantiAChiGiuraPresidentePrimo : Organo := .presidenteCorte .secondo

/-- @fonte tu_giustizia_trib 16 4
Section presidents and other members swear before the president of their
court. -/
def davantiAChiGiura : Giurante → Organo
  | .presidenteCorte .secondo => .presidenteConsiglioPresidenza
  | .presidenteCorte .primo => .presidenteCorte .secondo
  | .presidenteSezioneOAltro g => .presidenteCorte g

/-- @fonte tu_giustizia_trib 16 5
The oath record is kept at the office of the organ before which it was
sworn. -/
def conservazioneVerbale (g : Giurante) : Organo := davantiAChiGiura g

/-! ## Art. 17 — Durata dell'incarico e trasferimenti -/

/-- @fonte tu_giustizia_trib 17 1
Appointing a giudice tributario of the ruolo unico «non costituisce in nessun
caso rapporto di pubblico impiego». Members of the ruolo unico drawn from
other magistrature (`altroMagistrato`) are giudici tributari of that ruolo
too: their appointment creates no employment either. Only the magistrato
tributario recruited by concorso is an employee (art. 9 c. 3 «rapporto di
impiego»). -/
def rapportoPubblicoImpiego (c : Componente) : Bool :=
  match c with
  | .magistratoTributario => true
  | .giudiceTributario | .altroMagistrato _ => false

/-- @fonte tu_giustizia_trib 17 9
Age limit in force in a year: 72 in 2027, 71 in 2028, 70 from 2029 on.
Before 2027 the act sets no limit here (returns none).
@parziale the 1 Jan dates of cessation for those already over the limit are
captured only as the yearly threshold -/
def etaLimite (anno : Nat) : Option Nat :=
  if anno ≥ 2029 then some 70
  else if anno = 2028 then some 71
  else if anno = 2027 then some 72
  else none

/-- @fonte tu_giustizia_trib 17 2
Magistrati and giudici tributari «cessano dall'incarico, in ogni caso, al
compimento del settantesimo anno di eta'» (from 1 Jan 2029, c. 9). -/
def cessaPerEta (anno eta : Nat) : Bool :=
  match etaLimite anno with
  | some l => decide (eta ≥ l)
  | none => false

theorem cessa_2027_71 : cessaPerEta 2027 71 = false := by decide
theorem cessa_2028_71 : cessaPerEta 2028 71 = true := by decide
theorem cessa_2030_70 : cessaPerEta 2030 70 = true := by decide

/-- @fonte tu_giustizia_trib 17 3
Not assigned to the same section of the same court «per piu' di cinque anni
consecutivi». -/
def permanenzaSezioneAmmessa (anniConsecutivi : Nat) : Bool := decide (anniConsecutivi ≤ 5)

/-- @fonte tu_giustizia_trib 17 4
May not compete for other posts «prima di due anni dal giorno in cui sono
stati immessi nelle funzioni». -/
def puoConcorrere (immissione domanda : Giorno) : Bool := decide (domanda ≥ immissione + 2 * 365)

/-- A candidate in a transfer/assignment procedure. -/
structure CandidatoIncarico where
  nome : String
  punteggioTabellaC : Nat
  nascita : Giorno
  demerito : Bool

/-- @fonte tu_giustizia_trib 17 6 c
Choice by tabella C scores, ties by greater age, excluding those with a
judgment of demerit. -/
def sceltaIncarico (cs : List CandidatoIncarico) : Option String :=
  let ok := cs.filter (!·.demerito)
  (ok.foldl (fun acc c => match acc with
    | none => some c
    | some b => if c.punteggioTabellaC > b.punteggioTabellaC ||
                  (c.punteggioTabellaC = b.punteggioTabellaC && c.nascita < b.nascita) then some c else some b)
    none).map (·.nome)

/-- @fonte tu_giustizia_trib 17 5
Assignment by transfer follows tabella C scores save demerit; the CPGT calls
transfer interpelli «almeno una volta l'anno e con priorita'» over concorsi,
open to those holding the same or a higher function. -/
def ammessoInterpello (funzioneAttuale funzioneMessaABando : Nat) : Bool :=
  decide (funzioneAttuale ≥ funzioneMessaABando)

/-- @fonte tu_giustizia_trib 17 5 -/
def interpelliSufficienti (interpelliNellAnno : Nat) (vacanze : Bool) : Bool :=
  !vacanze || decide (interpelliNellAnno ≥ 1)

/-- @fonte tu_giustizia_trib 17 6 a
The vacancy is notified to all members in service, with the deadline for
applications. -/
def domandaTempestiva (termine domanda : Giorno) : Bool := decide (domanda ≤ termine)

/-- @fonte tu_giustizia_trib 17 6 b
Lists per court of those in the categories who declared availability with
documentation and a declaration of no art. 14 incompatibility; the CPGT
excludes those lacking requirements. -/
def inElencoIncarico (categoria disponibilita documentazione dichiarazioneNonIncompatibilita requisiti : Bool) : Bool :=
  categoria && disponibilita && documentazione && dichiarazioneNonIncompatibilita && requisiti

/-- @fonte tu_giustizia_trib 17 7
Demerit if a) a disciplinary sanction in the five years before the deadline,
or b) yearly ratio ≥ 60% of measures filed more than 30 days after
deliberation over all measures filed. -/
def giudizioDemerito (anniDaSanzione : Option Nat) (depositatiOltre30 totaleDepositati : Nat) : Bool :=
  (match anniDaSanzione with | some a => decide (a < 5) | none => false) ||
  (decide (totaleDepositati > 0) && decide (100 * depositatiOltre30 ≥ 60 * totaleDepositati))

theorem demerito_60 : giudizioDemerito none 6 10 = true := by decide
theorem demerito_59 : giudizioDemerito none 59 100 = false := by decide

/-- @fonte tu_giustizia_trib 17 8
For service needs the MEF, on CPGT request, may bring forward the taking up
of functions. -/
def anticipazioneAmmessa (necessitaServizio richiestaCPGT : Bool) : Bool := necessitaServizio && richiestaCPGT

/-! ## Art. 18 — Decadenza -/

structure FattiDecadenza where
  persoRequisitoArt13 : Bool                         -- a)
  incompatibilitaArt14 : Bool                        -- b)
  /-- c) magistrate/public employee leaving employment for a cause other than
  retirement or voluntary resignation -/
  cessazioneImpiegoAltraCausa : Bool
  /-- d) days between notice of the appointment decree and taking office
  (none = never taken) -/
  giorniAssunzione : Option Nat
  giustificatoMotivoAssunzione : Bool
  /-- e) consecutive unjustified absences from sittings -/
  assenzeConsecutiveIngiustificate : Nat

/-- @fonte tu_giustizia_trib 18 1
Grounds a)–e): d) not taking office within 30 days without justification;
e) missing three consecutive sittings without justification. -/
def decaduto (f : FattiDecadenza) : Bool :=
  f.persoRequisitoArt13 || f.incompatibilitaArt14 || f.cessazioneImpiegoAltraCausa ||
  (!f.giustificatoMotivoAssunzione && match f.giorniAssunzione with
    | none => true | some g => decide (g > 30)) ||
  decide (f.assenzeConsecutiveIngiustificate ≥ 3)

/-- @fonte tu_giustizia_trib 18 2
Decadenza is declared by MEF decree after a CPGT resolution. -/
def decadenzaDichiarata (decretoMEF deliberaCPGT : Bool) : Bool := decretoMEF && deliberaCPGT

/-! ## Artt. 18-bis – 18-sexies — Status dei magistrati tributari -/

/-- @fonte tu_giustizia_trib 18-bis 1
Resignation and readmission: the rules for ordinary magistrates apply (input).
@parziale pure renvoi to the ordinary magistrates' rules, external to the act -/
def dimissioniRiammissione (regolaMagistratiOrdinari : Bool) : Bool := regolaMagistratiOrdinari

/-- Outcome of an infirmity procedure. -/
inductive EsitoInfermita
  | nessuno
  | dispensa (destinazioneMEF : Bool)
  | aspettativa
  deriving DecidableEq, Repr

structure FattiInfermita where
  infermitaPermanenteOInettitudine : Bool
  parereConformeCPGT : Bool
  compatibileFunzioniAmministrative : Bool
  domandaDestinazione : Bool
  postiDisponibiliMEF : Bool
  infermitaTemporanea : Bool
  /-- aspettativa reached the maximum legal term and still not recallable -/
  aspettativaEsauritaNonRichiamabile : Bool
  /-- a procedure to ascertain permanent infirmity is pending and the
  infirmity already ascertained is incompatible with the functions -/
  istruttoriaPermanenteInfermitaIncompatibile : Bool := false

/-- @fonte tu_giustizia_trib 18-ter 1
Permanent infirmity or supervening ineptitude → dispensa (with CPGT
conforming opinion), possibly redeployed at the MEF on request within
available posts; temporary infirmity → aspettativa up to the legal maximum;
aspettativa also «fino alla conclusione del procedimento» when, during the
inquiry into a permanent infirmity, the infirmity already ascertained is
incompatible with the functions; then dispensa if still not recallable.
@parziale the comparative criteria of the MEF decree are external -/
def esitoInfermita (f : FattiInfermita) : EsitoInfermita :=
  if (f.infermitaPermanenteOInettitudine || f.aspettativaEsauritaNonRichiamabile) && f.parereConformeCPGT then
    .dispensa (f.compatibileFunzioniAmministrative && f.domandaDestinazione && f.postiDisponibiliMEF)
  else if (f.infermitaTemporanea && f.parereConformeCPGT) ||
      f.istruttoriaPermanenteInfermitaIncompatibile then .aspettativa
  else .nessuno

/-- @fonte tu_giustizia_trib 18-ter 1
Assegno ad personam = difference between the pay at the time of dispensa and
the pay of the new qualifica, if positive, reabsorbable. -/
def assegnoAdPersonam (trattamentoInGodimento trattamentoNuovaQualifica : Euro) : Euro :=
  max 0 (trattamentoInGodimento - trattamentoNuovaQualifica)

/-- @fonte tu_giustizia_trib 18-quater 1
No dispensa, suspension, or change of seat or function «se non a seguito di
deliberazione del Consiglio di presidenza … adottata o con il loro consenso o
per i motivi e con le garanzie di difesa stabiliti dalla legge». -/
def provvedimentoStatusLegittimo (deliberaCPGT consenso motiviEGaranzieLegge : Bool) : Bool :=
  deliberaCPGT && (consenso || motiviEGaranzieLegge)

/-- @fonte tu_giustizia_trib 18-quinquies 1
Transfer ex officio for incompatibility under art. 14 cc. 1, 3, 4, or when,
for any cause, even without fault, the magistrate cannot act in the seat
«con piena indipendenza e imparzialita'». -/
def trasferimentoDUfficioAmmesso (incompatibilitaCommi134 nonIndipendente : Bool) : Bool :=
  incompatibilitaCommi134 || nonIndipendente

/-- Destination after suppression or downsizing. -/
inductive Destinazione
  | stessaRegione | altraSede
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 18-quinquies 2
On suppression of a court, magistrates go to another court of the same region
if possible, otherwise to vacant posts of their grade elsewhere. -/
def destinazioneSoppressione (assegnabileStessaRegione : Bool) : Destinazione :=
  if assegnabileStessaRegione then .stessaRegione else .altraSede

/-- @fonte tu_giustizia_trib 18-quinquies 3
On reduction of staff, those «con minore anzianita' di ruolo» in excess move
(same region if possible). Returns who moves: the `eccedenza` least senior. -/
def soprannumerari (anzianita : List (String × Nat)) (eccedenza : Nat) : List String :=
  ((anzianita.mergeSort (fun a b => a.2 ≤ b.2)).take eccedenza).map (·.1)

/-- @fonte tu_giustizia_trib 18-quinquies 4
In cc. 2–3 the requests of those to be moved are considered «in quanto
possibile»: a requested destination among the available ones is chosen. -/
def sceltaSede (richieste disponibili : List String) : Option String :=
  (richieste.find? (disponibili.contains ·)).orElse fun _ => disponibili.head?

/-- @fonte tu_giustizia_trib 18-sexies 1
In the procedures of artt. 18-bis to 18-quinquies the magistrate may see and
copy the file, submit deductions and ask to be heard. -/
structure DirittiDifesaStatus where
  visioneECopia : Bool := true
  deduzioni : Bool := true
  audizionePersonale : Bool := true

/-! ## Art. 19 — Trattamento economico dei giudici tributari -/

/-- @fonte tu_giustizia_trib 19 1
A fixed monthly fee set by MEF decree for ruolo-unico members (input). -/
def compensoFissoAnnuo (mensileDM : Euro) (mesi : Nat) : Euro := mensileDM * mesi

/-- @fonte tu_giustizia_trib 19 2
Additional fee per appeal decided (even if joined), by uniform criteria
(function, contribution, travel for residents of other comuni of the region),
paid per measure issued. Sum over measures. -/
def compensoAggiuntivo (perProvvedimento : List Euro) : Euro := perProvvedimento.foldl (· + ·) 0

/-- @fonte tu_giustizia_trib 19 3
Liquidation and payment by the head of the court's secretariat office
identified by the art. 43 c. 1 decree. -/
def organoLiquidazione : Organo := .ufficioSegreteria

/-- @fonte tu_giustizia_trib 19 4
The fees «sono cumulabili con i trattamenti pensionistici». -/
def redditoComplessivoGiudice (compensi pensione : Euro) : Euro := compensi + pensione

/-- @fonte tu_giustizia_trib 19 5
«non possono superare in ogni caso l'importo di euro 72.000 lordi annui». -/
def compensiAnnuiSpettanti (fisso aggiuntivo : Euro) : Euro := min (fisso + aggiuntivo) 7200000

theorem tetto_compensi : compensiAnnuiSpettanti 5000000 3000000 = 7200000 := by decide

/-- @fonte tu_giustizia_trib 19 6
Remote participation: «non spetta alcun trattamento di missione ne' alcun
rimborso spese». -/
def rimborsoMissione (daRemoto : Bool) (spese : Euro) : Euro := if daRemoto then 0 else spese

/-! ## Art. 20 — Trattamento economico dei magistrati tributari -/

/-- @fonte tu_giustizia_trib 20 1
Ordinary magistrates' pay rules apply «in quanto compatibili» (input).
@parziale pure renvoi to the ordinary magistrates' pay rules, external -/
def trattamentoMagistratoTributario (regolaMagistratiOrdinari : Euro) : Euro := regolaMagistratiOrdinari

/-- @fonte tu_giustizia_trib 20 2
Salaries «esclusivamente in base all'anzianita' di servizio» per tabella D,
from 1 Jan 2024, plus the indennità integrativa speciale. Tabella D is a
parameter here; it is supplied in `Allegati.stipendioArt20` (TabelleCD.lean). -/
def stipendio (tabellaD : Nat → Euro) (anniServizio : Nat) (indennitaIntegrativa : Euro) : Euro :=
  tabellaD anniServizio + indennitaIntegrativa

/-! ## Art. 21 — Responsabilità -/

/-- @fonte tu_giustizia_trib 21 1
Law 117/1988 on damages caused in judicial functions applies to all members.
@parziale the liability regime is external -/
def responsabilitaCivileApplicabile (c : Componente) : Bool :=
  match c with | _ => true

/-! ## Art. 21-bis — Procedimento disciplinare -/

/-- @fonte tu_giustizia_trib 21-bis 1
The proceedings are brought by the President of the Council of Ministers or
the president of the second-degree court of the district. -/
def titolareAzioneDisciplinare : Organo → Bool
  | .presidenteConsiglioMinistri => true
  | .presidenteCorte .secondo => true
  | _ => false

/-- Dates of a disciplinary procedure (days). -/
structure ProcedimentoDisciplinare where
  richiesta : Giorno
  affidamentoAccertamenti : Giorno
  fineAccertamenti : Giorno
  contestazione : Giorno
  giustificazioni : Option Giorno
  inizioIstruttoria : Giorno
  depositoIstruttoria : Giorno
  notificaDecreto : Giorno
  discussione : Giorno
  depositoDifese : Option Giorno

/-- @fonte tu_giustizia_trib 21-bis 2
Within 10 days of the request a member is charged with preliminary checks, to
be done within 30 days. -/
def terminiAccertamenti (p : ProcedimentoDisciplinare) : Bool :=
  decide (p.affidamentoAccertamenti ≤ p.richiesta + 10) &&
  decide (p.fineAccertamenti ≤ p.affidamentoAccertamenti + 30)

/-- @fonte tu_giustizia_trib 21-bis 3
Charges with 30 days for justifications; then, unless dismissed, an
inquiry concluded within 90 days by filing; immediate notice to the accused. -/
def giustificazioniTempestive (p : ProcedimentoDisciplinare) : Bool :=
  match p.giustificazioni with
  | some g => decide (g ≤ p.contestazione + 30)
  | none => true

/-- @fonte tu_giustizia_trib 21-bis 3 -/
def istruttoriaTempestiva (p : ProcedimentoDisciplinare) : Bool :=
  decide (p.depositoIstruttoria ≤ p.inizioIstruttoria + 90)

/-- @fonte tu_giustizia_trib 21-bis 4
The hearing decree is served «almeno quaranta giorni prima»; defences filed
«non oltre dieci giorni prima della discussione». -/
def notificaDiscussioneTempestiva (p : ProcedimentoDisciplinare) : Bool :=
  decide (p.notificaDecreto + 40 ≤ p.discussione)

/-- @fonte tu_giustizia_trib 21-bis 4 -/
def difeseTempestive (p : ProcedimentoDisciplinare) : Bool :=
  match p.depositoDifese with
  | some d => decide (d + 10 ≤ p.discussione)
  | none => true

/-- Who may assist the accused. -/
inductive Assistente
  | componenteCorte | avvocato | altro
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 21-bis 5
The rapporteur reports; the accused speaks last and may be assisted by
another member of a tax court or by a lawyer. -/
def assistenteAmmesso : Assistente → Bool
  | .componenteCorte | .avvocato => true
  | .altro => false

/-- @fonte tu_giustizia_trib 21-bis 5 -/
def ordineInterventi : List String := ["relatore", "incolpato"]

/-- @fonte tu_giustizia_trib 21-bis 6
The sanction resolved by the CPGT is applied by MEF decree. -/
def organoApplicazioneSanzione : Organo := .ministroEconomia

/-- @fonte tu_giustizia_trib 21-bis 7
For what is not provided, D.Lgs. 109/2006 capo II applies, «in quanto
compatibili». -/
def regolaSuppletivaDisciplinare (previstoTU compatibile : Bool) : Bool := !previstoTU && compatibile

/-! ## Art. 22 — Vigilanza e sanzioni (giudici tributari) -/

/-- @fonte tu_giustizia_trib 22 1
Each court president supervises members and secretariat, reporting to the
Dipartimento; second-degree presidents also supervise the first-degree courts
of their district. Whether `vigilante` supervises a court of degree `g` in
its own (`stessaCorte`) or district. -/
def vigila (vigilante : Grado) (g : Grado) (stessaCorte nelDistretto : Bool) : Bool :=
  stessaCorte || (vigilante == .secondo && g == .primo && nelDistretto)

/-- Sanctions for honorary tax judges (cc. 3–7), in increasing gravity. -/
inductive SanzioneGiudice
  | ammonimento | censura | sospensione (mesi : Nat) | incapacitaDirettivo | rimozione
  deriving DecidableEq, Repr

/-- Infractions of honorary judges. -/
inductive InfrazioneGiudice
  | lieve                                     -- c. 3
  | censura (lettera : Char)                  -- c. 4 a)–m)
  | sospensione (lettera : Char)              -- c. 5 a)–d)
  | interferenzaDirigente                     -- c. 6
  | recidivaCommi5o6                          -- c. 7
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 22 2
Honorary judges are subject to the sanctions of cc. 3–7 for conduct
contrary to duties or to the dignity of office. Minimum sanction per
infraction. -/
def sanzioneMinimaGiudice : InfrazioneGiudice → SanzioneGiudice
  | .lieve => .ammonimento
  | .censura _ => .censura
  | .sospensione _ => .sospensione 1
  | .interferenzaDirigente => .incapacitaDirettivo
  | .recidivaCommi5o6 => .rimozione

/-- @fonte tu_giustizia_trib 22 3
«Si applica la sanzione dell'ammonimento per lievi trasgressioni.» -/
theorem lieve_ammonimento : sanzioneMinimaGiudice .lieve = .ammonimento := rfl

/-- @fonte tu_giustizia_trib 22 4
Letters a)–m) carry a sanction «non inferiore alla censura». -/
def letteraCensuraValida (c : Char) : Bool := "abcdefghilm".toList.contains c

/-- @fonte tu_giustizia_trib 22 5
Letters a)–d) carry at least suspension «per un periodo da un mese a due
anni». -/
def sospensioneGiudiceValida (mesi : Nat) : Bool := decide (1 ≤ mesi) && decide (mesi ≤ 24)

/-- @fonte tu_giustizia_trib 22 5 d
Frequenting a person declared a habitual/professional/tendency offender, or
convicted of non-negligent crimes to more than three years' imprisonment, or
under a preventive measure, unless rehabilitated; or knowing business with
such a person. -/
def frequentazioneIllecita (delinquenteDichiarato : Bool) (mesiReclusione : Nat)
    (misuraPrevenzione riabilitato consapevole : Bool) : Bool :=
  consapevole && !riabilitato && (delinquenteDichiarato || decide (mesiReclusione > 36) || misuraPrevenzione)

/-- @fonte tu_giustizia_trib 22 6
Incapacity for executive posts for the court or section president's repeated
or serious interference in another judge's activity. -/
def incapacitaPerInterferenza (presidente : Bool) (ripetutaOGrave : Bool) : Bool := presidente && ripetutaOGrave

/-- @fonte tu_giustizia_trib 22 7
«Si applica la rimozione dall'incarico nei casi di recidiva in trasgressioni
di cui ai commi 5 e 6.» -/
def rimozionePerRecidiva (precedentiCommi5o6 : Nat) (nuovaCommi5o6 : Bool) : Bool :=
  nuovaCommi5o6 && decide (precedentiCommi5o6 ≥ 1)

/-! ## Art. 22-bis — Illeciti disciplinari dei magistrati tributari -/

/-- @fonte tu_giustizia_trib 22-bis 1
Duties: «imparzialita', correttezza, diligenza, laboriosita', riserbo,
equilibrio e rispetto della dignita' della persona». -/
inductive Dovere
  | imparzialita | correttezza | diligenza | laboriosita | riserbo | equilibrio | rispettoDignita
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 22-bis 2
Offences in the exercise of functions, letters a)–ee); each constructor is
the corresponding letter. -/
inductive IllecitoFunzioni
  | a_dannoOVantaggioParte | b_omessaComunicazioneIncompatibilita | c_mancataAstensione
  | d_scorrettezza | e_interferenza | f_omessaComunicazioneInterferenze | g_violazioneLegge
  | h_travisamento | i_carenzaMotivazione | l_provvedimentiNonConsentiti | m_inosservanzaRegolamenti
  | n_indebitoAffidamento | o_ritardo | p_omessaCollaborazioneSmaltimento | q_sottrarsiServizio
  | r_omessaAutoassegnazione | s_irreperibilita | t_divulgazione | u_dichiarazioniPubbliche
  | v_pubblicita | z_contraddizioneDispositivoMotivazione | aa_omessaComunicazioneIlleciti
  | bb_omessaComunicazioneIncompatibilitaDirigente | cc_omesseIniziativeCapoUfficio
  | dd_omessaComunicazioneNonCollaborazione | ee_provvedimentiAbnormi
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 22-bis 2 o
Delay: «Si presume non grave, salvo che non sia diversamente dimostrato, il
ritardo che non eccede il triplo dei termini previsti dalla legge». Offence
only if repeated, serious, unjustified. -/
def ritardoIllecito (giorniImpiegati termineLegale : Nat) (reiterato giustificato provaGravita : Bool) : Bool :=
  let grave := decide (giorniImpiegati > 3 * termineLegale) || provaGravita
  reiterato && grave && !giustificato

/-- @fonte tu_giustizia_trib 22-bis 2 i
Measures without reasoning, or whose reasoning only asserts the legal
conditions without the facts, where reasoning is required. -/
def motivazioneCarente (motivazioneRichiesta presente indicaFatti : Bool) : Bool :=
  motivazioneRichiesta && (!presente || !indicaFatti)

/-- @fonte tu_giustizia_trib 22-bis 3
Interpretation of law and assessment of facts and evidence do not give rise
to disciplinary liability, save letters g), h), i), l), m), n), z), ee). -/
def responsabileAttivitaInterpretativa (i : IllecitoFunzioni) (soloInterpretazioneOValutazione : Bool) : Bool :=
  !soloInterpretazioneOValutazione ||
  match i with
  | .g_violazioneLegge | .h_travisamento | .i_carenzaMotivazione | .l_provvedimentiNonConsentiti
  | .m_inosservanzaRegolamenti | .n_indebitoAffidamento | .z_contraddizioneDispositivoMotivazione
  | .ee_provvedimentiAbnormi => true
  | _ => false

/-- @fonte tu_giustizia_trib 22-bis 4
Offences outside the exercise of functions, letters a)–l). -/
inductive IllecitoExtra
  | a_usoQualita | b_frequentazioni | c_incarichiNonAutorizzati | d_attivitaIncompatibili
  | e_prestitiDaParti | f_associazioniSegrete | g_partitiPolitici | h_usoStrumentale
  | i_condizionamentoCPGT | l_omessaComunicazioneCPGT
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 22-bis 5
«L'illecito disciplinare non e' configurabile quando il fatto e' di scarsa
rilevanza»; letter p) is extinguished when the disposal plan has been
respected, a benefit usable only once. The text says «Il beneficio di cui al
primo periodo» (the scarsa-rilevanza period); it is read as the extinction of
the second period (see AnomalieA). -/
def illecitoConfigurabile (scarsaRilevanza : Bool) (letteraP pianoRispettato : Bool) (beneficioGiaFruito : Bool) : Bool :=
  !scarsaRilevanza && !(letteraP && pianoRispettato && !beneficioGiaFruito)

/-- Kind of criminal judgment for 22-bis c. 6. -/
inductive Condanna
  | delittoDoloso (penaDetentivaPrevista : Bool)
  | delittoColposoReclusione (particolareGravita : Bool)
  | arresto (particolareGravita : Bool)
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 22-bis 6
Offences resulting from crime: final conviction or plea (444 c. 2 c.p.p.)
for a) intentional crimes punishable with detention (alone or with fine);
b) negligent crimes with imprisonment if particularly serious; c) arrest if
particularly serious in execution; d) any crime damaging the image, even if
extinguished or unprosecutable. -/
def illecitoDaReato (condannaOPatteggiamento : Bool) (c : Option Condanna) (reatoLesivoImmagine : Bool) : Bool :=
  reatoLesivoImmagine ||
  (condannaOPatteggiamento && match c with
    | some (.delittoDoloso p) => p
    | some (.delittoColposoReclusione g) => g
    | some (.arresto g) => g
    | none => false)

/-! ## Art. 22-ter — Sanzioni per i magistrati tributari -/

/-- @fonte tu_giustizia_trib 22-ter 1
Sanctions a)–f), in increasing order of gravity. -/
inductive Sanzione
  | ammonimento | censura | perditaAnzianita | incapacitaDirettivo | sospensione | rimozione
  deriving DecidableEq, Repr, Ord

def Sanzione.gravita : Sanzione → Nat
  | .ammonimento => 0 | .censura => 1 | .perditaAnzianita => 2
  | .incapacitaDirettivo => 3 | .sospensione => 4 | .rimozione => 5

def Sanzione.diGravita : Nat → Sanzione
  | 0 => .ammonimento | 1 => .censura | 2 => .perditaAnzianita
  | 3 => .incapacitaDirettivo | 4 => .sospensione | _ => .rimozione

/-- @fonte tu_giustizia_trib 22-ter 2
Concurrent offences: different sanctions → the most serious; all the same
sanction → the next more serious one (a lesser sanction may also be applied
if compatible, not modelled). Returns the sanction for a non-empty list.
@parziale the optional cumulation with a compatible lesser sanction is not modelled -/
def sanzioneConcorso (ss : List Sanzione) : Option Sanzione :=
  match ss with
  | [] => none
  | [s] => some s
  | s :: rest =>
    let m := (s :: rest).foldl (fun a b => max a b.gravita) 0
    if rest.all (· == s) then some (Sanzione.diGravita (m + 1)) else some (Sanzione.diGravita m)

theorem concorso_uguali : sanzioneConcorso [.censura, .censura] = some .perditaAnzianita := by decide
theorem concorso_diversi : sanzioneConcorso [.censura, .sospensione] = some .sospensione := by decide

/-- @fonte tu_giustizia_trib 22-ter 3
The ammonimento is a reminder of duties stated in the operative part. -/
structure Ammonimento where
  richiamoNelDispositivo : String

/-- @fonte tu_giustizia_trib 22-ter 4
The censura is a formal statement of blame in the operative part. -/
structure Censura where
  biasimoNelDispositivo : String

/-- @fonte tu_giustizia_trib 22-ter 5
Loss of seniority: from 2 months to 2 years. -/
def perditaAnzianitaValida (mesi : Nat) : Bool := decide (2 ≤ mesi) && decide (mesi ≤ 24)

/-- @fonte tu_giustizia_trib 22-ter 6
Temporary incapacity: 6 months to 2 years; current directive functions are
replaced ex officio by non-directive ones and may not be resumed at the same
office. -/
def incapacitaValida (mesi : Nat) : Bool := decide (6 ≤ mesi) && decide (mesi ≤ 24)

/-- @fonte tu_giustizia_trib 22-ter 6 -/
def puoRiprendereDirettivoStessoUfficio (sanzionato : Bool) : Bool := !sanzionato

/-- @fonte tu_giustizia_trib 22-ter 1 e
Suspension «da tre mesi a due anni». -/
def sospensioneMagistratoValida (mesi : Nat) : Bool := decide (3 ≤ mesi) && decide (mesi ≤ 24)

/-- @fonte tu_giustizia_trib 22-ter 7
Suspended magistrate gets a maintenance allowance of 2/3 of salary and
continuous allowances at the first qualifica, 1/2 at the second and third, 1/3
at the fourth or fifth. -/
def assegnoAlimentare (qualifica : Nat) (stipendioECompetenze : Euro) : Euro :=
  if qualifica ≤ 1 then stipendioECompetenze * 2 / 3
  else if qualifica ≤ 3 then stipendioECompetenze / 2
  else stipendioECompetenze / 3

theorem assegno_q1 : assegnoAlimentare 1 300000 = 200000 := by decide

/-- @fonte tu_giustizia_trib 22-ter 8
Removal ends the service relationship, by MEF decree. -/
def rapportoCessatoPerRimozione (s : Sanzione) (decretoMEF : Bool) : Bool := s == .rimozione && decretoMEF

/-! ## Art. 22-quater — Sanzioni per i singoli illeciti -/

/-- Extra facts for art. 22-quater. -/
structure FattiIllecito where
  dannoGrave : Bool := false
  abitualeEGrave : Bool := false
  incaricoParticolareGravita : Bool := false
  incaricoVietatoDaLegge : Bool := false
  interferenzaDirigenteRipetutaOGrave : Bool := false
  violazioneReiterataArt37DL98 : Bool := false
  /-- convicted to perpetual or temporary disqualification from public office -/
  interdizionePubbliciUffici : Bool := false

/-- Classification of the offence for the sanction tables. -/
inductive Addebito
  | funzioni (i : IllecitoFunzioni)
  | extra (i : IllecitoExtra)
  | perseguimentoFiniDiversi | scarsaLaboriositaAbituale | violazioneRiservatezzaGraveOAbituale
  | ritardoReiteratoOGrave
  | violazioneImparzialitaPerRapportiOInterferenze
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 22-quater 1
«Si applica una sanzione non inferiore alla censura» for letters a)–n). -/
def minimoCensura (a : Addebito) (f : FattiIllecito) : Bool :=
  match a with
  | .funzioni .a_dannoOVantaggioParte => true
  | .funzioni .c_mancataAstensione => true
  | .funzioni .b_omessaComunicazioneIncompatibilita => true
  | .funzioni .d_scorrettezza | .funzioni .e_interferenza | .funzioni .f_omessaComunicazioneInterferenze => true
  | .perseguimentoFiniDiversi | .ritardoReiteratoOGrave => true
  | .violazioneImparzialitaPerRapportiOInterferenze => true
  | .funzioni .q_sottrarsiServizio => true
  | .scarsaLaboriositaAbituale | .violazioneRiservatezzaGraveOAbituale => true
  | .extra .a_usoQualita => true
  | .extra .c_incarichiNonAutorizzati => !f.incaricoParticolareGravita
  | _ => false

/-- @fonte tu_giustizia_trib 22-quater 2
«non inferiore alla perdita dell'anzianita'» for a) serious damage/advantage
to a party, b) habitual and serious use of the office for unjust advantage,
c) art. 22-bis c. 4 b) (frequentazioni). -/
def minimoPerditaAnzianita (a : Addebito) (f : FattiIllecito) : Bool :=
  match a with
  | .funzioni .a_dannoOVantaggioParte => f.dannoGrave
  | .extra .a_usoQualita => f.abitualeEGrave
  | .extra .b_frequentazioni => true
  | _ => false

/-- @fonte tu_giustizia_trib 22-quater 3
Incapacity for directive posts: repeated or serious interference by the head
of office or section president, or repeated breach of art. 37 cc. 5-bis–5-
quater D.L. 98/2011. -/
def sanzioneIncapacita (f : FattiIllecito) : Bool :=
  f.interferenzaDirigenteRipetutaOGrave || f.violazioneReiterataArt37DL98

/-- @fonte tu_giustizia_trib 22-quater 4
«non inferiore alla sospensione» for forbidden offices, or unauthorised
offices of particular gravity. -/
def minimoSospensione (a : Addebito) (f : FattiIllecito) : Bool :=
  f.incaricoVietatoDaLegge ||
  (a == .extra .c_incarichiNonAutorizzati && f.incaricoParticolareGravita)

/-- @fonte tu_giustizia_trib 22-quater 5
Removal for the magistrate disciplinarily convicted for art. 22-bis c. 4 e)
«che incorre nella interdizione perpetua o temporanea dai pubblici uffici».
Read literally (both conditions, no «o» between them).
@parziale the literal text makes the two grounds cumulative; the model in
D.Lgs. 109/2006 art. 12 c. 5 has them as alternatives -/
def rimozioneObbligatoria (a : Addebito) (f : FattiIllecito) : Bool :=
  a == .extra .e_prestitiDaParti && f.interdizionePubbliciUffici

/-- Minimum sanction resulting from art. 22-quater. -/
def sanzioneMinima (a : Addebito) (f : FattiIllecito) : Sanzione :=
  if rimozioneObbligatoria a f then .rimozione
  else if minimoSospensione a f then .sospensione
  else if sanzioneIncapacita f then .incapacitaDirettivo
  else if minimoPerditaAnzianita a f then .perditaAnzianita
  else if minimoCensura a f then .censura
  else .ammonimento

/-! ## Art. 22-quinquies — Trasferimento -/

/-- @fonte tu_giustizia_trib 22-quinquies 1
With a sanction other than ammonimento and rimozione the CPGT may transfer
the magistrate when staying conflicts with good administration; transfer is
mandatory with suspension. Returns (possible, mandatory). -/
def trasferimentoSanzionatorio (s : Sanzione) (contrastoBuonAndamento : Bool) : Bool × Bool :=
  let ammesso := s != .ammonimento && s != .rimozione
  (ammesso && (contrastoBuonAndamento || s == .sospensione), s == .sospensione)

/-- @fonte tu_giustizia_trib 22-quinquies 2
Interim transfer: proceedings for a sanction above ammonimento, on request of
the art. 21-bis c. 1 holders, with serious evidence and particular urgency. -/
def trasferimentoCautelare (sanzionePiuGraveAmmonimento richiestaTitolare graviElementi urgenza : Bool) : Bool :=
  sanzionePiuGraveAmmonimento && richiestaTitolare && graviElementi && urgenza

end LeanLeggi.Codice.GiustiziaTributaria
