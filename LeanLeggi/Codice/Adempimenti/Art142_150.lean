import LeanLeggi.Codice.Adempimenti.VocabolarioA
/-!
# TU adempimenti e accertamento, artt. 142–150: interpello sui nuovi
investimenti, adempimento collaborativo, regime opzionale del tax control
framework

Note: in the source, art. 150 c. 1 ends mid-sentence («dell'articolo 144,
comma ») and c. 2 starts with «I soggetti di cui al primo periodo»: the
comma boundary cuts the reference «comma 2». Encoded as intended.

@nonnormativo tu_adempimenti 142 6 delegation: modalities by ministerial decree, competent office by provvedimento
@nonnormativo tu_adempimenti 143 2 cross-reference summary of artt. 144–146 (encoded there)
@nonnormativo tu_adempimenti 144 3 delegation: regulation on certifying professionals
@nonnormativo tu_adempimenti 144 4 delegation: guidelines set by provvedimento
@nonnormativo tu_adempimenti 145 3 delegation: code of conduct by ministerial decree
@nonnormativo tu_adempimenti 147 8 delegation: modalities by ministerial decree
@nonnormativo tu_adempimenti 149 3 delegation: modalities by ministerial decree
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-! ## Art. 142 — Interpello sui nuovi investimenti -/

/-- @fonte tu_adempimenti 142 1
Investments in Italy «non inferiore a quindici milioni di euro» with
significant and lasting employment effects: ruling on the tax treatment of the
plan, extraordinary operations, abuse, anti-avoidance and regimes; other
bodies' taxes forwarded to them. -/
def interpelloInvestimentiAmmesso (importo : Euro) (ricaduteOccupazionaliDurature : Bool) : Bool :=
  importo ≥ 1500000000 && ricaduteOccupazionaliDurature

/-- @fonte tu_adempimenti 142 2
Written reasoned answer within 120 days, extendable by 90 days from receipt
of further information; silence = agreement with the applicant's view. -/
def scadenzaRisposta142 (presentazione : Data) (informazioniUlteriori : Option Data) : Data :=
  match informazioniUlteriori with
  | none => presentazione.piuGiorni 120
  | some i => let a := presentazione.piuGiorni 120; let b := i.piuGiorni 90; if a.leB b then b else a

def silenzioAssenso (scadenza : Data) (risposta : Option Data) : Bool :=
  !(risposta.any (fun r => entro r scadenza))

/-- @fonte tu_adempimenti 142 3
The answer (also tacit) binds the administration while facts and law are
unchanged; contrary acts are voidable; the investor executing it may join
cooperative compliance whatever its turnover. -/
def attoDifformeAnnullabile (circostanzeInvariate difforme : Bool) : Bool := circostanzeInvariate && difforme

/-- @fonte tu_adempimenti 142 4
Ordinary powers to check unchanged circumstances and correct application;
ordinary control only on other questions. -/
def controlloOrdinarioAmmesso (questioneOggettoParere : Bool) : Bool := !questioneOggettoParere

/-- @fonte tu_adempimenti 142 5
Annual publication of a summary of interpretations of general interest. -/
def pubblicazioneAnnuale (interesseGenerale : Bool) : Bool := interesseGenerale

/-- @fonte tu_adempimenti 142 7
Applies from the issue of the c. 6 provvedimento. -/
def art142Applicabile (provvedimento : Option Data) (oggi : Data) : Bool :=
  provvedimento.any (fun p => p.leB oggi)

/-! ## Artt. 143–144 — Adempimento collaborativo: finalita' e requisiti -/

/-- @fonte tu_adempimenti 143 1
Regime for taxpayers with a tax-risk control system; tax risk = risk of
breaching tax rules or acting against their principles or purposes. -/
def rischioFiscale (violazioneNorme contrastoPrincipi : Bool) : Bool := violazioneNorme || contrastoPrincipi

/-- Features of the tax control framework. -/
structure SistemaControllo where
  ruoliResponsabilita : Bool   -- a)
  procedureEfficaci : Bool     -- b)
  procedureCorrettive : Bool   -- c)
  mappaturaRischi : Bool       -- d)
  integratoGovernance : Bool
  certificato : Bool
  certificazioneInfedele : Bool
  relazioniAnnuali : Nat       -- reports to management per year

/-- @fonte tu_adempimenti 144 1 a
Clear roles and responsibilities. -/
def req144a (s : SistemaControllo) : Bool := s.ruoliResponsabilita
/-- @fonte tu_adempimenti 144 1 b
Effective procedures at all levels. -/
def req144b (s : SistemaControllo) : Bool := s.procedureEfficaci
/-- @fonte tu_adempimenti 144 1 c
Effective remedial procedures. -/
def req144c (s : SistemaControllo) : Bool := s.procedureCorrettive
/-- @fonte tu_adempimenti 144 1 d
Mapping of tax risks of business processes. -/
def req144d (s : SistemaControllo) : Bool := s.mappaturaRischi

/-- @fonte tu_adempimenti 144 1
An effective integrated system within corporate governance ensuring a)–d). -/
def sistemaEfficace (s : SistemaControllo) : Bool :=
  s.integratoGovernance && req144a s && req144b s && req144c s && req144d s

/-- @fonte tu_adempimenti 144 2
Certified by independent lawyers or accountants; certification is unfaithful
without independence/honour/professionalism, with data mismatches or false
attestations; the Agency weighs it for admission and reports to the order. -/
def certificazioneValida (s : SistemaControllo) : Bool := s.certificato && !s.certificazioneInfedele

/-- @fonte tu_adempimenti 144 5
At least an annual report to management bodies on checks, remedies and plans. -/
def relazioneRegolare (s : SistemaControllo) : Bool := s.relazioniAnnuali ≥ 1

/-! ## Art. 145 — Doveri -/

/-- @fonte tu_adempimenti 145 1 a
Agency: transparent, objective, reasonable and proportionate assessment of
the system, proposing needed changes. -/
def impegnoAgenziaA : String := "valutazione trasparente del sistema"
/-- @fonte tu_adempimenti 145 1 b
Periodic publication of the list of aggressive tax planning schemes. -/
def impegnoAgenziaB : String := "pubblicazione elenco pianificazione aggressiva"
/-- @fonte tu_adempimenti 145 1 c
Relations based on transparency, cooperation and fairness. -/
def impegnoAgenziaC : String := "relazioni trasparenti"
/-- @fonte tu_adempimenti 145 1 d
Specific simplifications of fulfilments. -/
def impegnoAgenziaD : String := "semplificazioni"
/-- @fonte tu_adempimenti 145 1 e
Prior examination of significant risks and prompt answers. -/
def impegnoAgenziaE : String := "esame preventivo e risposta rapida"
/-- @fonte tu_adempimenti 145 1 f
Due regard to management, audit, board of auditors and supervisory findings. -/
def impegnoAgenziaF : String := "considerazione degli esiti dei controlli interni"
/-- @fonte tu_adempimenti 145 1
Commitments of the Agency. -/
def impegniAgenzia : List String :=
  [impegnoAgenziaA, impegnoAgenziaB, impegnoAgenziaC, impegnoAgenziaD, impegnoAgenziaE, impegnoAgenziaF]

/-- Taxpayer commitments, c. 2. -/
structure ImpegniContribuente where
  sistemaCertificatoMantenuto : Bool   -- a)
  comunicazioneRischi : Bool           -- b)
  risposteRapide : Bool                -- c)
  culturaAziendale : Bool              -- d)

/-- @fonte tu_adempimenti 145 2 a
Set up and keep the certified system, implementing changes required. -/
def imp145a (i : ImpegniContribuente) : Bool := i.sistemaCertificatoMantenuto
/-- @fonte tu_adempimenti 145 2 b
Timely and complete communication of tax risks, especially aggressive
planning. -/
def imp145b (i : ImpegniContribuente) : Bool := i.comunicazioneRischi
/-- @fonte tu_adempimenti 145 2 c
Prompt answers to the Agency. -/
def imp145c (i : ImpegniContribuente) : Bool := i.risposteRapide
/-- @fonte tu_adempimenti 145 2 d
Corporate culture of honesty and compliance. -/
def imp145d (i : ImpegniContribuente) : Bool := i.culturaAziendale

/-- @fonte tu_adempimenti 145 2
Taxpayer commitments are met. -/
def impegniRispettati (i : ImpegniContribuente) : Bool := imp145a i && imp145b i && imp145c i && imp145d i

/-! ## Art. 146 — Effetti -/

/-- @fonte tu_adempimenti 146 1
Joint assessment of risks before filing, with constant dialogue and possible
early audit. -/
def valutazioneComunePreventiva (aderente : Bool) : Bool := aderente

/-- @fonte tu_adempimenti 146 2
Fast-track ruling: suitability checked within 15 days; answer within 45 days
from receipt of the request or of supplementary documents; taxpayer reports
any divergent behaviour. -/
def verificaIdoneitaTempestiva (ricezione verifica : Data) : Bool := entroGiorni ricezione verifica 15
def scadenzaRisposta146 (ricezioneDomandaODocumenti : Data) : Data := ricezioneDomandaODocumenti.piuGiorni 45

/-- @fonte tu_adempimenti 146 3
Before an unfavourable ruling or any contrary position on a risk communication,
the Agency invites the taxpayer to a hearing. -/
def posizioneContrariaAmmessa (contraddittorioSvolto : Bool) : Bool := contraddittorioSvolto

/-- Facts of a risk communication. -/
structure ComunicazioneRischio where
  tempestiva : Bool
  esauriente : Bool
  primaDellaDichiarazione : Bool
  comportamentoCorrispondente : Bool
  elementiDM2016 : Bool          -- D.M. 15 June 2016 art. 4 c. 1 a)–e) and c. 2
  simulatoriaOFraudolenta : Bool
  passiviInesistenti : Bool

/-- @fonte tu_adempimenti 146 4
No administrative penalties if risks were timely and fully communicated before
filing and conduct matches, save simulated or fraudulent conduct. -/
def sanzioniAmministrativeEscluse (c : ComunicazioneRischio) : Bool :=
  !c.simulatoriaOFraudolenta && c.tempestiva && c.esauriente && c.primaDellaDichiarazione &&
  c.comportamentoCorrispondente && c.elementiDM2016

/-- @fonte tu_adempimenti 146 5
Risks of pre-entry periods may be communicated, before formal knowledge of
audits, «improrogabilmente entro centoventi giorni» from admission; then
cc. 4 and 6 apply; sums due may be paid at once or in up to 20 equal quarterly
instalments, first within 60 days of the answer; a missed later instalment
(by the next due date) forfeits the plan. -/
def comunicazionePregressaAmmessa (notificaAmmissione comunicazione : Data) (conoscenzaControlli : Bool) : Bool :=
  !conoscenzaControlli && entroGiorni notificaAmmissione comunicazione 120

def rateazioneValida (rate : Nat) (notificaRisposta primoVersamento : Data) : Bool :=
  1 ≤ rate && rate ≤ 20 && entroGiorni notificaRisposta primoVersamento 60

def decadenzaRateazione (rataNonPagataEntroScadenzaSuccessiva : Bool) : Bool := rataNonPagataEntroScadenzaSuccessiva

def scadenzaCartellaDopoDecadenza (annoDecadenza : Nat) : Data := ⟨annoDecadenza + 3, 12, 31⟩

/-- @fonte tu_adempimenti 146 6
For such communicated risks, TU sanzioni art. 76 does not apply and no crime
report (c.p.p. 331), save simulated/fraudulent conduct or non-existent
liabilities. -/
def reatoArt76Escluso (c : ComunicazioneRischio) : Bool :=
  !c.simulatoriaOFraudolenta && !c.passiviInesistenti && c.tempestiva && c.esauriente &&
  c.primaDellaDichiarazione && c.comportamentoCorrispondente && c.elementiDM2016

/-- @fonte tu_adempimenti 146 7
Adherents are listed on the Agency website. -/
def inElencoPubblico (aderente : Bool) : Bool := aderente

/-- @fonte tu_adempimenti 146 8
No guarantee for refunds of direct and indirect taxes; for VAT groups, for
refunds requested by the group representative, also for refunds in progress on
18 January 2024. -/
def garanziaRimborsoDovuta (aderente : Bool) : Bool := !aderente

/-- @fonte tu_adempimenti 146 9
Certified systems: art. 293 and TU sanzioni art. 22 terms «ridotti di due
anni». -/
def riduzioneCertificato : Nat := 2

/-- @fonte tu_adempimenti 146 10
A further year if the art. 82 tax certification is issued. -/
def riduzioneCertificazioneTributaria : Nat := 1

/-- @fonte tu_adempimenti 146 11
No reduction for violations via false documents, non-existent operations,
artifice, simulated or fraudulent conduct (only for those violations). -/
def riduzioneApplicabile (documentiFalsiOFraude : Bool) : Bool := !documentiFalsiOFraude

/-- @fonte tu_adempimenti 146 12
Not cumulative with the art. 293 c. 7 reduction. Assessment term in years. -/
def termineAccertamento (termineOrdinario : Nat) (certificato certTributaria frode : Bool) (riduzione293c7 : Nat) : Nat :=
  let r := if frode then 0 else
    (if certificato then riduzioneCertificato else 0) + (if certTributaria then riduzioneCertificazioneTributaria else 0)
  termineOrdinario - max r riduzione293c7

theorem termine_ridotto : termineAccertamento 5 true true false 0 = 2 := by decide

/-! ## Art. 147 — Competenze e procedure -/

/-- @fonte tu_adempimenti 147 1
The Agency has exclusive competence for controls on admitted taxpayers; the
Guardia di finanza coordinates beforehand (art. 161). -/
def competenteControlli (ammesso : Bool) : Destinatario := if ammesso then .agenziaEntrate else .amministrazioneFinanziaria

/-- @fonte tu_adempimenti 147 2 a
From 2024: turnover or revenue ≥ 750 million euro. -/
def soglia147a : Euro := 75000000000
/-- @fonte tu_adempimenti 147 2 b
From 2026: ≥ 500 million. -/
def soglia147b : Euro := 50000000000
/-- @fonte tu_adempimenti 147 2 c
From 2028: ≥ 100 million. -/
def soglia147c : Euro := 10000000000

/-- @fonte tu_adempimenti 147 2
Size threshold by year. -/
def sogliaAdempimentoCollaborativo (anno : Nat) : Option Euro :=
  if anno ≥ 2028 then some soglia147c
  else if anno ≥ 2026 then some soglia147b
  else if anno ≥ 2024 then some soglia147a
  else none

/-- @fonte tu_adempimenti 147 3
Size: the highest of revenues in the last three accounts and VAT turnover in
the last three returns. -/
def dimensioneRilevante (ricavi volumeAffari : List Euro) : Euro := (ricavi ++ volumeAffari).foldl max 0

/-- @fonte tu_adempimenti 147 4
Also group members (c.c. 2359 c. 1 nn. 1–2 and c. 2) if one member meets the
size and the group has a certified system. -/
def ammessoGruppo (almenoUnoSoglia sistemaGruppoCertificato : Bool) : Bool :=
  almenoUnoSoglia && sistemaGruppoCertificato

/-- @fonte tu_adempimenti 147 5
Investors executing an art. 142 ruling may join regardless of size. -/
def ammessoInvestitore (esecuzioneInterpello142 altriRequisiti : Bool) : Bool :=
  esecuzioneInterpello142 && altriRequisiti

def requisitoDimensionale (anno : Nat) (ricavi volumeAffari : List Euro) (gruppo investitore : Bool) : Bool :=
  gruppo || investitore ||
  (sogliaAdempimentoCollaborativo anno).any (fun s => dimensioneRilevante ricavi volumeAffari ≥ s)

/-- @fonte tu_adempimenti 147 6
Telematic application; admission communicated within 120 days; the regime
applies from the period in which the application is sent; tacitly renewed. -/
def scadenzaAmmissione (domanda : Data) : Data := domanda.piuGiorni 120
def primoPeriodoRegime (domanda : Data) : Nat := domanda.anno
def regimeRinnovato (disdettaComunicata : Bool) : Bool := !disdettaComunicata

/-- @fonte tu_adempimenti 147 7
Exclusion by reasoned act after a 30-day hearing, for loss of requirements or
breach of commitments; for breaches, an observation period of 120 days,
renewable once up to 120 more, except for simulated/fraudulent conduct;
effective from notification. -/
def giorniOsservazione (rinnovo : Bool) : Nat := 120 + if rinnovo then 120 else 0

def esclusioneAmmessa (perditaRequisiti inosservanzaImpegni osservazioneConclusaNegativa fraudolenta contraddittorio : Bool) : Bool :=
  contraddittorio && (perditaRequisiti || (inosservanzaImpegni && (fraudolenta || osservazioneConclusaNegativa)))

/-! ## Art. 148 — Deroga 2024–2025 -/

/-- @fonte tu_adempimenti 148 1
Applications in periods 2024 and 2025 may be admitted without the
certification. -/
def ammissioneSenzaCertificazione (annoDomanda : Nat) : Bool := annoDomanda == 2024 || annoDomanda == 2025

/-- @fonte tu_adempimenti 148 2
Certification due «entro il termine del 31 dicembre 2026». -/
def scadenzaCertificazioneDeroga : Data := ⟨2026, 12, 31⟩

/-- @fonte tu_adempimenti 148 3
Missing it by then is an exclusion cause under art. 147 c. 7. -/
def causaEsclusione148 (certificazione : Option Data) : Bool :=
  !(certificazione.any (fun c => entro c scadenzaCertificazioneDeroga))

/-! ## Art. 149 — Regime opzionale -/

/-- @fonte tu_adempimenti 149 1
Those without the art. 147 requirements may opt for a tax-risk system;
effective from the start of the period, two periods, irrevocable; tacitly
renewed for two more unless revoked. -/
def opzione149Attiva (annoOpzione anno : Nat) (revocaPerBiennio : Nat → Bool) : Bool :=
  anno ≥ annoOpzione &&
  (let k := (anno - annoOpzione) / 2
   (List.range k).all (fun i => !revocaPerBiennio (annoOpzione + 2 * (i + 1))))

/-- @fonte tu_adempimenti 149 2 a
No administrative penalties for risks communicated by ruling (L. 212/2000
art. 11) before filing, conduct matching, save simulated/fraudulent conduct. -/
def sanzioni149a (preventivo corrispondente fraudolenta : Bool) : Bool :=
  !(preventivo && corrispondente && !fraudolenta)

/-- @fonte tu_adempimenti 149 2 b
TU sanzioni art. 76 does not apply and no crime report, save
simulated/fraudulent conduct or non-existent liabilities. -/
def reato149b (interpello corrispondente fraudolenta passiviInesistenti : Bool) : Bool :=
  !(interpello && corrispondente && !fraudolenta && !passiviInesistenti)

/-- @fonte tu_adempimenti 149 2
Effects of the option: a) and b). -/
def effettiOpzione149 (opzione : Bool) : Bool := opzione

/-- @fonte tu_adempimenti 149 2-bis
Optants may communicate risks of prior periods before formal knowledge of
audits. -/
def comunicazionePregressa149 (opzione conoscenzaControlli esauriente : Bool) : Bool :=
  opzione && !conoscenzaControlli && esauriente

/-- @fonte tu_adempimenti 149 2-ter
If made «improrogabilmente entro centoventi giorni» from notification of the
option check, with the D.Lgs. 156/2015 art. 3 elements: c. 2 a)–b) apply. -/
def comunicazione149Tempestiva (notificaVerifica comunicazione : Data) (elementi : Bool) : Bool :=
  elementi && entroGiorni notificaVerifica comunicazione 120

/-- @fonte tu_adempimenti 149 2-quater
Payment at once or up to 20 quarterly instalments, first within 60 days;
missed instalment forfeits; roll notice by 31 December of the third year. -/
def rateazione149Valida := rateazioneValida

/-! ## Art. 150 — Disposizioni finali -/

/-- @fonte tu_adempimenti 150 1
Taxpayers admitted or applying before 18 January 2024 need not certify the
system (art. 144 c. 2). -/
def esoneroCertificazioneTransitorio (domandaOAmmissione : Data) : Bool :=
  domandaOAmmissione.ltB ⟨2024, 1, 18⟩

/-- @fonte tu_adempimenti 150 2
They must attest its operating effectiveness; for those admitted by 18
January 2024 art. 146 cc. 9–10 apply from the period in progress at 1 January
2024. -/
def riduzioniTerminiDaPeriodo (ammessoEntro18Gen2024 : Bool) (periodo : Nat) : Bool :=
  !ammessoEntro18Gen2024 || periodo ≥ 2024

/-- @fonte tu_adempimenti 150 3
For those admitted on 18 January 2024 the 120 days of art. 146 c. 5 run from
6 August 2024. -/
def decorrenza146c5 (ammessoAl18Gen2024 : Bool) (notificaAmmissione : Data) : Data :=
  if ammessoAl18Gen2024 then ⟨2024, 8, 6⟩ else notificaAmmissione

end LeanLeggi.Codice.Adempimenti
