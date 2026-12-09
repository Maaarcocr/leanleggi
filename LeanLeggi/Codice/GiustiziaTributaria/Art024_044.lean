import LeanLeggi.Codice.GiustiziaTributaria.Art013_022
/-!
# TU giustizia tributaria (D.Lgs. 175/2024), artt. 24–44
Consiglio di presidenza della giustizia tributaria; uffici di segreteria;
sezione tributaria della Cassazione.

@nonnormativo tu_giustizia_trib 27 8 delegation: implementing provisions by CPGT regulation
@nonnormativo tu_giustizia_trib 31 5 delegation: consultation of the case-law database by convention MEF–CPGT–Cassazione
@nonnormativo tu_giustizia_trib 34 1-ter savings clause: «Resta fermo» other laws (L. 147/2013 c. 489; D.L. 4/2019), no own rule
@nonnormativo tu_giustizia_trib 40 2 delegation: yearly MEF decree adjusting the staff quota
@nonnormativo tu_giustizia_trib 41 3 delegation: the indemnity is granted by MEF decree in the cases of L. 221/1988 art. 2
-/
namespace LeanLeggi.Codice.GiustiziaTributaria
open LeanLeggi.Codice

/-! ## Art. 24 — Composizione del Consiglio di presidenza -/

/-- @fonte tu_giustizia_trib 24 1
The CPGT is constituted by Presidential decree on proposal of the MEF and
sits in Rome. -/
def costituzioneCPGTValida (dpr propostaMEF : Bool) (sede : String) : Bool :=
  dpr && propostaMEF && sede == "Roma"

/-- A member elected by Parliament. -/
structure LaicoCPGT where
  professoreMaterieGiuridiche : Bool
  abilitatoDifesa : Bool
  anniIscrizioneAlbo : Nat
  /-- votes received over members of the chamber -/
  voti : Nat
  componentiCamera : Nat

/-- @fonte tu_giustizia_trib 24 2
Eleven members elected by judges and magistrates, four by Parliament (two per
chamber, absolute majority of members) among law professors or those
admitted to defend before tax courts and enrolled «da almeno dodici anni». -/
def laicoEleggibile (l : LaicoCPGT) : Bool :=
  (l.professoreMaterieGiuridiche || (l.abilitatoDifesa && decide (l.anniIscrizioneAlbo ≥ 12))) &&
  decide (2 * l.voti > l.componentiCamera)

/-- @fonte tu_giustizia_trib 24 2 -/
def composizioneCPGT (togati laiciCamera laiciSenato : Nat) : Bool :=
  togati == 11 && laiciCamera == 2 && laiciSenato == 2

/-- @fonte tu_giustizia_trib 24 3
The president is elected «tra i componenti eletti dal Parlamento». -/
def presidenteCPGTEleggibile (elettoDalParlamento : Bool) : Bool := elettoDalParlamento

/-- @fonte tu_giustizia_trib 24 4
Lay members, while in office, may not practise in tax matters or any
activity liable to interfere with tax justice. -/
def attivitaConsentitaLaico (inCarica tributaria interferente : Bool) : Bool :=
  !inCarica || (!tributaria && !interferente)

/-- @fonte tu_giustizia_trib 24 5
Togati elected by all members of the courts by personal, direct, secret vote;
«non sono rieleggibili». -/
def rieleggibile (giaEletto : Bool) : Bool := !giaEletto

/-! ## Art. 25 — Durata -/

/-- @fonte tu_giustizia_trib 25 1
«Il Consiglio di presidenza dura in carica per quattro anni.» -/
def durataCPGTAnni : Nat := 4

/-- @fonte tu_giustizia_trib 25 2
A member who leaves, or (if elected as judge/magistrate) becomes president,
is replaced for the rest of the term by the first non-elected of the same
qualifica. -/
def sostitutoCPGT (cessato nominatoPresidente : Bool) (nonEletti : List String) : Option String :=
  if cessato || nominatoPresidente then nonEletti.head? else none

/-! ## Art. 26 — Ineleggibilità -/

/-- @fonte tu_giustizia_trib 26 1
Members sanctioned with more than ammonimento are ineligible and excluded
from voting.
@fonte tu_giustizia_trib 26 2
Censured members become eligible three years after the measure, if no other
sanction was applied. `sanzioni` = list of (sanction, years since). -/
def eleggibileCPGT (sanzioni : List (SanzioneGiudice × Nat)) : Bool :=
  sanzioni.all fun (s, anni) => match s with
    | .ammonimento => true
    | .censura => decide (anni ≥ 3) && sanzioni.length == 1
    | _ => false

/-- @fonte tu_giustizia_trib 26 1 -/
def elettoreCPGT (sanzioni : List SanzioneGiudice) : Bool :=
  sanzioni.all (· == .ammonimento)

theorem censura_tre_anni : eleggibileCPGT [(.censura, 3)] = true := by decide
theorem censura_due_anni : eleggibileCPGT [(.censura, 2)] = false := by decide

/-! ## Art. 27 — Elezione -/

/-- @fonte tu_giustizia_trib 27 1
Elections «entro quattro mesi dallo scadere del precedente Consiglio»; called
by decree published in the G.U. at least 45 days before; held on a public
holiday from 9 to 21. Months as (scadenza, elezione) month indices. -/
def elezioniRegolari (meseScadenza meseElezione : Nat) (pubblicazione elezione : Giorno)
    (festivo : Bool) (oraApertura oraChiusura : Nat) : Bool :=
  decide (meseElezione ≤ meseScadenza + 4) && decide (pubblicazione + 45 ≤ elezione) &&
  festivo && oraApertura == 9 && oraChiusura == 21

/-- @fonte tu_giustizia_trib 27 2
Central electoral office: a court president (chair) and two giudici
tributari, plus three substitutes, appointed by the CPGT president. -/
def ufficioCentraleValido (presidenteCorte : Bool) (giudici supplenti : Nat) : Bool :=
  presidenteCorte && giudici == 2 && supplenti == 3

/-- A candidature. -/
structure Candidatura where
  candidato : String
  presentatori : List String
  deposito : Giorno

/-- @fonte tu_giustizia_trib 27 3
Filed by registered mail «almeno venticinque giorni prima delle elezioni»;
presented by 20 to 30 giudici tributari (signatures may be on several forms). -/
def candidaturaRegolare (c : Candidatura) (elezione : Giorno) : Bool :=
  decide (c.deposito + 25 ≤ elezione) &&
  decide (20 ≤ c.presentatori.length) && decide (c.presentatori.length ≤ 30)

/-- @fonte tu_giustizia_trib 27 4
Nobody may present more than one candidate nor present himself; a breach
voids every signature of that person. Valid presenters of a candidature. -/
def firmeValide (tutte : List Candidatura) (c : Candidatura) : List String :=
  c.presentatori.filter fun p =>
    p != c.candidato &&
    (tutte.filter (fun d => d.presentatori.contains p)).length ≤ 1 &&
    !(tutte.any fun d => d.candidato == p && d.presentatori.contains p)

/-- @fonte tu_giustizia_trib 27 5
Within 10 days of the c. 3 deadline the central office checks eligibility
(art. 26) and cc. 3–4, excluding candidatures lacking the required number of
valid presenters or of ineligible candidates. -/
def candidaturaAmmessa (tutte : List Candidatura) (c : Candidatura) (elezione : Giorno)
    (eleggibile : Bool) : Bool :=
  eleggibile && decide (c.deposito + 25 ≤ elezione) &&
  decide ((firmeValide tutte c).length ≥ 20) && decide (c.presentatori.length ≤ 30)

/-- @fonte tu_giustizia_trib 27 5 -/
def verificaTempestiva (scadenzaCandidature verifica : Giorno) : Bool :=
  decide (verifica ≤ scadenzaCandidature + 10)

/-- @fonte tu_giustizia_trib 27 6
Local electoral office at each court: president or delegate plus two judges,
appointed «almeno venti giorni prima», three substitutes; nobody sanctioned
above ammonimento. -/
def ufficioLocaleValido (nomina elezione : Giorno) (membri : List (List SanzioneGiudice)) (supplenti : Nat) : Bool :=
  decide (nomina + 20 ≤ elezione) && membri.length == 3 && supplenti == 3 &&
  membri.all (·.all (· == .ammonimento))

/-- Ballots tallied at a local office. -/
structure Scrutinio where
  votiValidi : Nat
  preferenze : List (String × Nat)

/-- @fonte tu_giustizia_trib 27 7
Local offices count all ballots starting the day after voting, recording
valid votes and preferences per candidate. -/
def inizioScrutinio (giornoVoto : Giorno) : Giorno := giornoVoto + 1

/-! ## Art. 28 — Votazioni -/

/-- @fonte tu_giustizia_trib 28 1
«Ciascun elettore puo' esprimere il voto per non piu' di sei candidati»;
ballots countersigned and returned closed. -/
def schedaValida (preferenze : Nat) (controfirmata chiusa : Bool) : Bool :=
  decide (preferenze ≤ 6) && controfirmata && chiusa

/-- @fonte tu_giustizia_trib 28 2
Vote personal, direct and secret, at the court where the elector sits. -/
def seggioCompetente (corteDiServizio seggio : String) : Bool := corteDiServizio == seggio

/-- @fonte tu_giustizia_trib 28 3
Totals per candidate from the ballots (each ballot = list of names). -/
def totalePreferenze (schede : List (List String)) (c : String) : Nat :=
  (schede.filter (·.contains c)).length

/-- @fonte tu_giustizia_trib 28 4
The «ufficio elettorale regionale» decides disputes by majority.
@parziale no regional electoral office is set up anywhere in the act -/
def decisioneContestazione (favorevoli contrari : Nat) : Bool := decide (favorevoli > contrari)

/-- @fonte tu_giustizia_trib 28 5
The tally record goes to the central office, which proclaims the elected. -/
def organoProclamazione : String := "ufficio elettorale centrale"

/-! ## Art. 29 — Proclamazione e reclami -/

/-- @fonte tu_giustizia_trib 29 1
Elected: those with most votes in each category; ties → the oldest.
Candidates as (name, votes, birth date); returns the `n` elected. -/
def eletti (cs : List (String × Nat × Giorno)) (n : Nat) : List String :=
  ((cs.mergeSort fun a b => a.2.1 > b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≤ b.2.2)).take n).map (·.1)


/-- @fonte tu_giustizia_trib 29 2
Complaints must reach the CPGT «entro il quindicesimo giorno successivo alla
proclamazione»; no suspensive effect. -/
def reclamoTempestivo (proclamazione arrivo : Giorno) : Bool := decide (arrivo ≤ proclamazione + 15)

/-- @fonte tu_giustizia_trib 29 2 -/
def reclamoSospende : Bool := false

/-- @fonte tu_giustizia_trib 29 3
The CPGT decides complaints at its first meeting. -/
def decisioneReclamiAllaPrimaAdunanza (adunanzaDecisione primaAdunanza : Nat) : Bool :=
  adunanzaDecisione == primaAdunanza

/-- @fonte tu_giustizia_trib 29 4
The president convenes the new Council within 15 days of the art. 24 c. 1
decree. -/
def convocazioneTempestiva (dpr convocazione : Giorno) : Bool := decide (convocazione ≤ dpr + 15)

/-- @fonte tu_giustizia_trib 29 5
The Council expires after four years but continues until the new one takes
office (prorogatio). -/
def cpgtInFunzione (insediamentoNuovo : Option Giorno) (oggi : Giorno) : Bool :=
  match insediamentoNuovo with
  | none => true
  | some d => decide (oggi < d)

/-! ## Art. 30 — Attribuzioni -/

/-- @fonte tu_giustizia_trib 30 1
Powers a)–p) of the CPGT. -/
inductive AttribuzioneCPGT
  | a_verificaTitoliEReclami | b_regolamentoInterno | c_nomineEProvvedimenti | d_proposteStrutture
  | e_elementiRelazione | f_criteriSezioniCollegi | g_criteriRipartizioneRicorsi
  | h_carichiEsigibili | i_aggiornamento | l_pareriRegolamenti | m_pareriFondi
  | n_parereCompensi | o_applicazioni | p_altreMaterie
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 30 1 o
Temporary assignment to another court or detached section «rientrante nello
stesso ambito regionale, per la durata massima di un anno», in case of need,
with priority for magistrati tributari. -/
def applicazioneValida (necessita stessaRegione : Bool) (mesi : Nat) : Bool :=
  necessita && stessaRegione && decide (mesi ≤ 12)

/-- @fonte tu_giustizia_trib 30 1 o
«con priorita' per i magistrati tributari»: among those available for an
applicazione, magistrati tributari are chosen first. -/
def sceltaApplicati (disponibili : List Componente) (posti : Nat) : List Componente :=
  ((disponibili.filter (· == .magistratoTributario)) ++
    (disponibili.filter (· != .magistratoTributario))).take posti

/-- @fonte tu_giustizia_trib 30 1 h
Workloads are set yearly, separately for magistrates and for judges. -/
def carichiEsigibili (perMagistrati perGiudici : Nat) : Nat × Nat := (perMagistrati, perGiudici)

/-- @fonte tu_giustizia_trib 30 2
The CPGT supervises the courts' judicial activity and may order inspections
of judging staff. -/
def ispezioneAmmessa (destinatarioGiudicante : Bool) : Bool := destinatarioGiudicante

/-- @fonte tu_giustizia_trib 30 3
Inspection office: six magistrates or judges, one appointed director. -/
def ufficioIspettivoValido (componenti : Nat) (direttoreTraEssi : Bool) : Bool :=
  componenti == 6 && direttoreTraEssi

/-- @fonte tu_giustizia_trib 30 4
Inspectors are relieved of judicial functions; giudici tributari get, instead
of art. 19, half the highest amount paid in the period to court presidents. -/
def trattamentoIspettore (massimoPresidenti : Euro) : Euro := massimoPresidenti / 2

/-! ## Art. 31 — Ufficio del massimario -/

/-- @fonte tu_giustizia_trib 31 1
A director and fifteen magistrates or judges. -/
def massimarioValido (direttori componenti : Nat) : Bool := direttori == 1 && componenti == 15

/-- @fonte tu_giustizia_trib 31 2
Appointed by the CPGT among members with ≥ 7 years of actual judicial
service; term five years, not renewable. -/
def nominabileMassimario (anniEsercizio : Nat) (giaIncaricato : Bool) : Bool :=
  decide (anniEsercizio ≥ 7) && !giaIncaricato

/-- @fonte tu_giustizia_trib 31 2 -/
def durataIncaricoMassimarioAnni : Nat := 5

/-- @fonte tu_giustizia_trib 31 3
It summarises all second degree decisions and the most significant first
degree ones. -/
def daMassimare (g : Grado) (significativa : Bool) : Bool :=
  g == .secondo || significativa

/-- @fonte tu_giustizia_trib 31 4
The maxims feed the MEF case-law database. -/
def alimentaBancaDati (massima : Bool) : Bool := massima

/-- @fonte tu_giustizia_trib 31 6
The office uses the art. 40 staff quota and the MEF information system.
@parziale purely organisational -/
def risorseMassimario : List String := ["contingente art. 40", "sistema informativo giustizia tributaria"]

/-- @fonte tu_giustizia_trib 31 7
Members may be relieved; if relieved, giudici tributari get half the highest
amount paid to court presidents instead of art. 19. -/
def trattamentoMassimario (esonerato : Bool) (compensiArt19 massimoPresidenti : Euro) : Euro :=
  if esonerato then massimoPresidenti / 2 else compensiArt19

/-! ## Artt. 32–33 — Convocazione e deliberazioni -/

/-- @fonte tu_giustizia_trib 32 1
Convened by the president (or substitute) on own initiative or on request of
at least one third of members. -/
def convocazioneDovuta (richiedenti componenti : Nat) : Bool := decide (3 * richiedenti ≥ componenti)

/-- @fonte tu_giustizia_trib 33 1
Quorum: «almeno quattro componenti». -/
def numeroLegale (presenti : Nat) : Bool := decide (presenti ≥ 4)

/-- @fonte tu_giustizia_trib 33 2
Majority, open vote; on a tie the president's vote prevails. -/
def deliberaApprovata (favorevoli contrari : Nat) (presidenteFavorevole : Bool) : Bool :=
  if favorevoli = contrari then presidenteFavorevole else decide (favorevoli > contrari)

/-- @fonte tu_giustizia_trib 33 3
Secret ballot when the matter concerns persons or at the request of at
least two members present. -/
def scrutinioSegreto (riguardaPersone : Bool) (richiedenti : Nat) : Bool :=
  riguardaPersone || decide (richiedenti ≥ 2)

/-! ## Art. 34 — Trattamento dei componenti -/

/-- @fonte tu_giustizia_trib 34 1
Members are relieved of their own functions and keep their office. -/
def esoneroComponenteCPGT : Bool × Bool := (true, true)

/-- Kind of CPGT member. -/
inductive MembroCPGT
  | elettoDaiGiudici | elettoDalParlamento (presidente : Bool)
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 34 1-bis
Pay, also if retired: a) elected by judges: the art. 19 c. 5 amount
(€ 72,000); b) elected by Parliament: tabella D salary of a magistrato
tributario after 28 years, +50% for the president (tabella D supplied in
`Allegati.trattamentoCPGTTabellaD`, TabelleCD.lean). -/
def trattamentoCPGT (stipendio28AnniTabellaD : Euro) : MembroCPGT → Euro
  | .elettoDaiGiudici => 7200000
  | .elettoDalParlamento false => stipendio28AnniTabellaD
  | .elettoDalParlamento true => stipendio28AnniTabellaD + pct stipendio28AnniTabellaD 50 100

/-- @fonte tu_giustizia_trib 34 2
Members resident outside Rome get the mission allowance of their qualifica,
not less than that of a dirigente generale dello Stato. -/
def missioneCPGT (residenteFuoriRoma : Bool) (perQualifica perDirigenteGenerale : Euro) : Euro :=
  if residenteFuoriRoma then max perQualifica perDirigenteGenerale else 0

/-! ## Art. 35 — Scioglimento -/

/-- @fonte tu_giustizia_trib 35 1
Dissolution if functioning is impossible, by DPR on MEF proposal after a
Council of Ministers resolution. -/
def scioglimentoValido (impossibileFunzionamento dpr propostaMEF deliberaCdM : Bool) : Bool :=
  impossibileFunzionamento && dpr && propostaMEF && deliberaCdM

/-- @fonte tu_giustizia_trib 35 2
New elections called «entro un mese» of dissolution and held «entro il
bimestre successivo». Months counted from dissolution. -/
def nuoveElezioniRegolari (mesiIndizione mesiDaIndizioneAVoto : Nat) : Bool :=
  decide (mesiIndizione ≤ 1) && decide (mesiDaIndizioneAVoto ≤ 2)

/-! ## Art. 36 — Alta sorveglianza -/

/-- @fonte tu_giustizia_trib 36 1
The PCM has high supervision; PCM and MEF may request information from the
CPGT and court presidents and make communications to the CPGT. -/
def puoChiedereInformazioni : Organo → Bool
  | .presidenteConsiglioMinistri | .ministroEconomia => true
  | _ => false

/-- @fonte tu_giustizia_trib 36 2
MEF report to Parliament «entro il 30 ottobre di ciascun anno» on the
previous year. Date as (month, day). -/
def relazioneTempestiva (mese giorno : Nat) : Bool := decide (mese < 10 || (mese = 10 && giorno ≤ 30))

/-! ## Art. 37 — Autonomia contabile -/

/-- @fonte tu_giustizia_trib 37 1
Autonomous spending within the fund in the MEF budget; budget and accounts
audited by the Corte dei conti and published in the G.U. -/
def spesaCPGTAmmessa (spesaTotale fondoStanziato : Euro) : Bool := decide (spesaTotale ≤ fondoStanziato)

/-! ## Artt. 38–43 — Segreterie -/

/-- @fonte tu_giustizia_trib 38 1
CPGT secretariat: two non-general managers and seventy-two non-managerial
staff from the MEF quota of art. 40, save reorganisations. -/
def dotazioneSegreteriaCPGT : Nat × Nat := (2, 72)

/-- @fonte tu_giustizia_trib 38 2
The secretariat may use «i servizi di cui all'articolo 44».
@parziale art. 44 concerns the Cassazione tax section, not services: the
cross-reference appears wrong -/
def servizioUtilizzabileSegreteria (servizioArt44 : Bool) : Bool := servizioArt44

/-- @fonte tu_giustizia_trib 39 1
Each court has a secretariat assisting judicial and administrative activity. -/
def segreteriaIstituita (g : Grado) : Bool := match g with | _ => true

/-- @fonte tu_giustizia_trib 40 1
Secretariat staff are MEF employees in a quota set by MEF decree (input). -/
def personaleAssegnabile (ruoloMEF nelContingenteDM : Bool) : Bool := ruoloMEF && nelContingenteDM

/-- @fonte tu_giustizia_trib 41 1
Secretariat staff get the pay of their MEF area. -/
def trattamentoPersonaleSegreteria (trattamentoAreaMEF : Euro) : Euro := trattamentoAreaMEF

/-- @fonte tu_giustizia_trib 41 2
The L. 221/1988 indemnity, «se piu' favorevole», replaces the productivity
payments listed. -/
def indennitaSegreteria (indennitaL221 compensiProduttivita : Euro) : Euro :=
  max indennitaL221 compensiProduttivita

/-- @fonte tu_giustizia_trib 42 1
Art. 40 staff depend organically on the Dipartimento della giustizia
tributaria. -/
def dipendenzaOrganica : Organo := .dipartimentoGiustiziaTributaria

/-- @fonte tu_giustizia_trib 43 1
Non-general managers head one or more secretariats identified by MEF decree. -/
def preposizioneSegreteria (dirigenteNonGenerale uffici : Nat) : Bool := decide (dirigenteNonGenerale = 1) && decide (uffici ≥ 1)

/-- @fonte tu_giustizia_trib 43 2
Staff use the information system of tax justice. -/
def strumentoSegreteria : String := "sistema informativo della giustizia tributaria"

/-! ## Art. 44 — Cassazione -/

/-- @fonte tu_giustizia_trib 44 1
A civil section of the Cassazione deals exclusively with tax disputes. -/
def sezioneTributariaCassazione (materiaTributaria : Bool) : Bool := materiaTributaria

/-- @fonte tu_giustizia_trib 44 2
The first president adopts organisational measures to stabilise case law and
speed up pending tax cases, favouring specialisation of the section.
@parziale an organisational duty with no measurable content -/
def obbligoPrimoPresidente : List String :=
  ["stabilizzare gli orientamenti di legittimita'", "rapida definizione dei procedimenti pendenti",
   "competenza specifica dei magistrati della sezione"]

end LeanLeggi.Codice.GiustiziaTributaria
