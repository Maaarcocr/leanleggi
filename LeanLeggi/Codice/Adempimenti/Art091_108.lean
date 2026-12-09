import LeanLeggi.Codice.Adempimenti.Art049_060
/-!
# TU adempimenti e accertamento, artt. 91–108: concordato preventivo biennale

ISA scores in this file are in tenths (`80` = 8.0), since the code uses
fractional bands («pari o superiore a 9 ma inferiore a 10»).

Article 103 is absent from the source text (numbering jumps from 102 to 104).

@nonnormativo tu_adempimenti 91 2 delegation: data and modalities set by provvedimento
@nonnormativo tu_adempimenti 91 3 delegation: periods covered by the methodology identified by the art. 92 decree
@nonnormativo tu_adempimenti 107 2 programming of audit resources; no rule binding taxpayers
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-- Biennium identified by its first year (2025 = biennio 2025-2026). -/
abbrev Biennio := Nat

/-- @fonte tu_adempimenti 91 1
Software for the proposal data «entro il 15 aprile di ciascun anno». -/
def scadenzaSoftwareConcordato (anno : Nat) : Data := ⟨anno, 4, 15⟩

/-! ## Art. 92 — Proposta e adesione -/

/-- @fonte tu_adempimenti 92 1
The proposal is built by the Agency, coherent with declared data and the
taxpayer's ability to pay, with a methodology approved by ministerial decree
(Garante heard only if the calculation path changes). The methodology value is
an input (`valoreMetodologia`). -/
def parereGaranteNecessario (modificaPercorsoCalcolo : Bool) : Bool := modificaPercorsoCalcolo

/-- @fonte tu_adempimenti 92 2
Further data from public databases, excluding those under D.Lgs. 51/2018. -/
def bancaDatiUtilizzabile (pubblica soggettaDlgs51 : Bool) : Bool := pubblica && !soggettaDlgs51

/-- @fonte tu_adempimenti 92 3
Adhesion «entro il 30 settembre», or for non-calendar periods by the last day
of the ninth month after period end; first year: by the return deadline of
D.Lgs. 1/2024 art. 11. -/
def scadenzaAdesione (annoSolare : Bool) (chiusuraPeriodo : Data) (annoAdesione : Nat) : Data :=
  if annoSolare then ⟨annoAdesione, 9, 30⟩ else (chiusuraPeriodo.piuMesi 9).fineMese

/-- @fonte tu_adempimenti 92 4 a
+10 % if the prior-period ISA score equals 10. -/
def maggiorazione92a (punteggioDecimi : Nat) : Option Nat := if punteggioDecimi ≥ 100 then some 10 else none
/-- @fonte tu_adempimenti 92 4 b
+15 % if 9 ≤ score < 10. -/
def maggiorazione92b (p : Nat) : Option Nat := if 90 ≤ p && p < 100 then some 15 else none
/-- @fonte tu_adempimenti 92 4 c
+25 % if 8 ≤ score < 9. -/
def maggiorazione92c (p : Nat) : Option Nat := if 80 ≤ p && p < 90 then some 25 else none

/-- @fonte tu_adempimenti 92 4
The proposed income «non puo' eccedere» the prior-period declared income
(adjusted under artt. 98–99) increased by a)–c); no cap below score 8. -/
def tettoProposta (redditoPrecedenteRettificato : Euro) (p : Nat) : Option Euro :=
  match maggiorazione92a p <|> maggiorazione92b p <|> maggiorazione92c p with
  | some m => some (redditoPrecedenteRettificato + pct redditoPrecedenteRettificato m 100)
  | none => none

/-- @fonte tu_adempimenti 92 5
If the capped proposal is below the sector reference values of the
methodology, the c. 4 cap does not apply. -/
def propostaFinale (valoreMetodologia redditoPrecedente riferimentoSettoriale : Euro) (p : Nat) : Euro :=
  match tettoProposta redditoPrecedente p with
  | none => valoreMetodologia
  | some t =>
    let limitata := min valoreMetodologia t
    if limitata < riferimentoSettoriale then valoreMetodologia else limitata

theorem proposta_tetto : propostaFinale 150000 100000 0 95 = 115000 := by decide
theorem proposta_sotto_settore : propostaFinale 150000 100000 120000 95 = 150000 := by decide

/-- @fonte tu_adempimenti 92 6
The c. 4 cap applies also to the IRAP net-production proposal (art. 100). -/
def propostaFinaleIrap := propostaFinale

/-- @fonte tu_adempimenti 92 7
Those who filed by 31 October 2024 without adhering may adhere by
12 December 2024 through an amending return, unless it shows lower taxable
income or tax, or a higher credit. -/
def adesioneTardiva2024 (dichiarazioneEntro31Ott : Bool) (integrativa : Data)
    (minoreImponibileODebitoOMaggioreCredito : Bool) : Bool :=
  dichiarazioneEntro31Ott && entro integrativa ⟨2024, 12, 12⟩ && !minoreImponibileODebitoOMaggioreCredito

/-- @fonte tu_adempimenti 92 8
For art. 364, such adhesion is deemed made by 31 October 2024. -/
def dataAdesioneConvenzionale (adesioneArt92c7 : Bool) (effettiva : Data) : Data :=
  if adesioneArt92c7 then ⟨2024, 10, 31⟩ else effettiva

/-! ## Artt. 93–94 — Requisiti e cause di esclusione -/

/-- @fonte tu_adempimenti 93 1
ISA taxpayers (business, arts, professions) access the concordato. -/
def accessoSoggettiIsa (applicaIsa : Bool) : Bool := applicaIsa

/-- @fonte tu_adempimenti 93 2
No definitive tax or contribution debts for the prior period; still admitted
if, by the adhesion deadline, residual debts (interest and penalties included)
are below 5,000 euro; suspended or instalment debts do not count. -/
def requisitoDebiti (debitoDefinitivoResiduo debitoSospesoORateizzato : Euro) : Bool :=
  debitoDefinitivoResiduo - debitoSospesoORateizzato < 500000

/-- @fonte tu_adempimenti 93 2-bis
Adhesion without the cc. 1–2 requirements «e' priva di effetti» (from
biennium 2026-2027). -/
def adesioneEfficace93 (b : Biennio) (requisiti : Bool) : Bool := b < 2026 || requisiti

/-- Facts for the exclusion causes of art. 94. -/
structure FattiEsclusioneCpb where
  omessaDichiarazioneUltimiTre : Bool          -- a)
  condannaReatiTributariUltimiTre : Bool       -- b) (patteggiamento included)
  redditiEsentiPrecedente : Euro               -- c)
  redditoAttivitaPrecedente : Euro             -- c)
  forfetarioPrimoPeriodo : Bool                -- d)
  operazioneStraordinaria : Bool               -- e) merger, demerger, contribution
  aumentoSoci : Bool                           -- e)
  soloEredi : Bool                             -- e)
  /-- e) renewal: new partners were employees or had ≤ 35,000 euro of income -/
  nuoviSociQualificati : Bool
  rinnovo : Bool
  /-- f) professional also in an association/STP/STA -/
  professionistaInAssociazione : Bool
  stessoIsa : Bool
  associazioneAderisce : Bool
  /-- g) association/STP not joined by all its professional partners -/
  associazioneSenzaTuttiSoci : Bool
  /-- g) from 2026-2027 (D.Lgs. 148/2026 art. 28): the non-adhering partners'
  self-employment income derives from activities under the same ISA applied
  by the association -/
  sociNonAderentiStessoIsa : Bool := true

/-- @fonte tu_adempimenti 94 1 a
Return not filed for at least one of the three prior periods, when due. -/
def escl94a (f : FattiEsclusioneCpb) : Bool := f.omessaDichiarazioneUltimiTre
/-- @fonte tu_adempimenti 94 1 b
Conviction (or plea bargain) for TU sanzioni tax crimes, c.c. 2621, c.p.
648-bis/ter/ter.1, committed in the last three periods. -/
def escl94b (f : FattiEsclusioneCpb) : Bool := f.condannaReatiTributariUltimiTre
/-- @fonte tu_adempimenti 94 1 c
Exempt/excluded income «in misura superiore al 40 per cento» of business or
professional income in the prior period. -/
def escl94c (f : FattiEsclusioneCpb) : Bool :=
  100 * f.redditiEsentiPrecedente > 40 * f.redditoAttivitaPrecedente
/-- @fonte tu_adempimenti 94 1 d
Forfetario regime in the first period of the concordato. -/
def escl94d (f : FattiEsclusioneCpb) : Bool := f.forfetarioPrimoPeriodo
/-- @fonte tu_adempimenti 94 1 e
Merger, demerger, contribution, or increase of partners (save heirs; on
renewal, save entries of former employees or persons with ≤ 35,000 euro). -/
def escl94e (f : FattiEsclusioneCpb) (b : Biennio) : Bool :=
  f.operazioneStraordinaria ||
  (f.aumentoSoci && !f.soloEredi && !(b ≥ 2026 && f.rinnovo && f.nuoviSociQualificati))
/-- @fonte tu_adempimenti 94 1 f
Professional who also participates in an association/STP/STA (from 2026-2027:
with the same ISA), unless the entity adheres for the same periods. -/
def escl94f (f : FattiEsclusioneCpb) (b : Biennio) : Bool :=
  f.professionistaInAssociazione && (b < 2026 || f.stessoIsa) && !f.associazioneAderisce
/-- @fonte tu_adempimenti 94 1 g
Association/STP/STA when not all professional partners adhere; from biennium
2026-2027 only if the non-adhering partners' income derives «dall'esercizio
di attivita' economiche riconducibili al medesimo indice sintetico di
affidabilita' fiscale applicato dalle predette societa' o associazioni»
(amendment recorded in the note to the article). -/
def escl94g (f : FattiEsclusioneCpb) (b : Biennio := 2025) : Bool :=
  f.associazioneSenzaTuttiSoci && (b < 2026 || f.sociNonAderentiStessoIsa)

/-- @fonte tu_adempimenti 94 2
f) and g) apply from options for 2025-2026, if not exercised before
13 June 2025. -/
def fgApplicabili (b : Biennio) (opzione : Data) : Bool :=
  b ≥ 2026 || (b == 2025 && !opzione.ltB ⟨2025, 6, 13⟩)

/-- @fonte tu_adempimenti 94 1
Excluded if «anche solo una» cause applies. -/
def esclusoCpb (f : FattiEsclusioneCpb) (b : Biennio) (opzione : Data) : Bool :=
  escl94a f || escl94b f || escl94c f || escl94d f || escl94e f b ||
  (fgApplicabili b opzione && (escl94f f b || escl94g f b))

/-- @fonte tu_adempimenti 94 1-bis
Adhesion despite an exclusion cause «e' priva di effetti» (from 2026-2027). -/
def adesioneEfficace94 (b : Biennio) (escluso : Bool) : Bool := b < 2026 || !escluso

/-! ## Artt. 95–97 -/

/-- @fonte tu_adempimenti 95 1
Acceptance binds the taxpayer to declare the agreed amounts; for partnerships
and consolidating companies (TU redditi artt. 5, 124, 125) it binds the
partners. Returns the income to declare. -/
def redditoDaDichiarare (accettata : Bool) (concordato effettivo : Euro) : Euro :=
  if accettata then concordato else effettivo

/-- @fonte tu_adempimenti 95 2
Unpaid sums are subject to automated control (art. 243), ravvedimento
(TU sanzioni art. 14) still available. -/
def controlloAutomatizzato (sommeNonVersate : Euro) : Bool := sommeNonVersate > 0

/-- @fonte tu_adempimenti 96 1 a
Ordinary bookkeeping and filing duties remain. -/
def obblighiOrdinariCpb : List String := ["obblighi contabili ordinari", "obblighi dichiarativi ordinari"]
/-- @fonte tu_adempimenti 96 1 b
ISA data are still communicated. -/
def obbligoModelliIsaCpb : List String := ["modelli ISA (art. 49)"]
/-- @fonte tu_adempimenti 96 1
Duties during the concordato. -/
def adempimentiCpb : List String := obblighiOrdinariCpb ++ obbligoModelliIsaCpb

/-- @fonte tu_adempimenti 97 1
After the biennium, if requirements persist and no exclusion applies, a new
proposal is made, adhesion by the art. 92 c. 3 terms. -/
def nuovaPropostaDovuta (requisiti93 escluso94 : Bool) : Bool := requisiti93 && !escluso94

/-- @fonte tu_adempimenti 97 1-bis
On renewal (from 2026-2027), ISA rewards a), b), e) become as below. -/
def beneficiRinnovati (b : Biennio) (rinnovo : Bool) : Bool := rinnovo && b ≥ 2026

/-- @fonte tu_adempimenti 97 1-bis a
No visto for offsets up to 100,000 euro (VAT) and 70,000 euro (direct taxes,
IRAP). -/
def esoneroVistoRinnovo (iva : Bool) (importo : Euro) : Bool :=
  importo ≤ (if iva then 10000000 else 7000000)
/-- @fonte tu_adempimenti 97 1-bis b
No visto/guarantee for VAT refunds up to 100,000 euro. -/
def esoneroRimborsoRinnovo (importo : Euro) : Bool := importo ≤ 10000000
/-- @fonte tu_adempimenti 97 1-bis c
Assessment deadlines (art. 293 c. 1) anticipated by two years. -/
def anticipoDecadenzaRinnovo : Nat := 2

/-- @fonte tu_adempimenti 97 1-ter
On renewal for 2026-2027, no interest on instalment payments (TU versamenti
art. 10). -/
def interessiRateazioneDovuti (rinnovo : Bool) (b : Biennio) : Bool := !(rinnovo && b == 2026)

/-! ## Artt. 98–100 — Basi concordate -/

/-- Excluded items of art. 98 c. 1 (net, signed). -/
structure ComponentiEscluseAutonomo where
  plusMinusvalenze : Euro       -- a)
  partecipazioniArt5 : Euro     -- b)
  cessioneClientela : Euro      -- c)
  maggiorazioneLavoro : Euro    -- d) (negative: a deduction)

/-- @fonte tu_adempimenti 98 1 a
Gains and losses of TU redditi artt. 57 and 59 are left out of the proposal. -/
def esclusa98a (c : ComponentiEscluseAutonomo) : Euro := c.plusMinusvalenze
/-- @fonte tu_adempimenti 98 1 b
Income from shares in art. 5 entities. -/
def esclusa98b (c : ComponentiEscluseAutonomo) : Euro := c.partecipazioniArt5
/-- @fonte tu_adempimenti 98 1 c
Consideration for transfer of clientele or intangibles (art. 19 c. 1 l)). -/
def esclusa98c (c : ComponentiEscluseAutonomo) : Euro := c.cessioneClientela
/-- @fonte tu_adempimenti 98 1 d
Increased labour-cost deduction (TU redditi art. 104 cc. 10–16). -/
def esclusa98d (c : ComponentiEscluseAutonomo) : Euro := c.maggiorazioneLavoro

/-- @fonte tu_adempimenti 98 1
Proposed self-employment income = TU redditi art. 56 c. 1 income without a)–d). -/
def redditoAutonomoBase (redditoArt56 : Euro) (c : ComponentiEscluseAutonomo) : Euro :=
  redditoArt56 - (esclusa98a c + esclusa98b c + esclusa98c c + esclusa98d c)

/-- @fonte tu_adempimenti 98 2
The excluded items then vary the agreed income, with a minimum of 2,000 euro
(split among partners of società semplici). -/
def redditoAutonomoConcordato (concordato : Euro) (c : ComponentiEscluseAutonomo) (quota : Int × Int) : Euro :=
  max (concordato + esclusa98a c + esclusa98b c + esclusa98c c + esclusa98d c) (200000 * quota.1 / quota.2)

theorem minimo_2000 : redditoAutonomoConcordato 100000 ⟨0, 0, 0, -50000⟩ (1, 1) = 200000 := by decide

/-- @fonte tu_adempimenti 98 3
The labour-cost increase rule applies from options for 2025-2026. -/
def maggiorazioneLavoroApplicabile (b : Biennio) : Bool := b ≥ 2025

/-- Excluded items of art. 99 c. 1. -/
structure ComponentiEscluseImpresa where
  plusSopravvenienzeMinusPerdite : Euro   -- a)
  partecipazioni : Euro                   -- b)
  maggiorazioneLavoro : Euro              -- c)

/-- @fonte tu_adempimenti 99 1 a
Realised gains, contingent gains, losses, contingent liabilities, bad debts. -/
def esclusa99a (c : ComponentiEscluseImpresa) : Euro := c.plusSopravvenienzeMinusPerdite
/-- @fonte tu_adempimenti 99 1 b
Profits or losses from shares in art. 5 entities, GEIE, consolidated
companies, and dividends. -/
def esclusa99b (c : ComponentiEscluseImpresa) : Euro := c.partecipazioni
/-- @fonte tu_adempimenti 99 1 c
Increased labour-cost deduction. -/
def esclusa99c (c : ComponentiEscluseImpresa) : Euro := c.maggiorazioneLavoro

/-- @fonte tu_adempimenti 99 1
Proposed business income = TU redditi art. 65 (IRES rules / art. 75 for small
businesses) without a)–c). -/
def redditoImpresaBase (redditoArt65 : Euro) (c : ComponentiEscluseImpresa) : Euro :=
  redditoArt65 - (esclusa99a c + esclusa99b c + esclusa99c c)

/-- @fonte tu_adempimenti 99 2
The excluded items vary the agreed income under their own rules. -/
def redditoImpresaVariato (concordato : Euro) (c : ComponentiEscluseImpresa) : Euro :=
  concordato + esclusa99a c + esclusa99b c + esclusa99c c

/-- @fonte tu_adempimenti 99 3
Prior losses reduce the income under TU redditi artt. 8 and 93 (computed
there: `perditaUtilizzabile` is their output). -/
def redditoDopoPerdite (reddito perditaUtilizzabile : Euro) : Euro := reddito - perditaUtilizzabile

/-- @fonte tu_adempimenti 99 4
Taxed income «non puo' essere inferiore a 2.000 euro» (split among partners
of partnerships and consolidated entities); concordato-period losses (c. 2)
are carried under artt. 8 and 93. -/
def redditoImpresaMinimo (reddito : Euro) (quota : Int × Int) : Euro :=
  max reddito (200000 * quota.1 / quota.2)

/-- @fonte tu_adempimenti 99 5
Labour-cost and bad-debt rules apply from options for 2025-2026. -/
def regole99c5Applicabili (b : Biennio) : Bool := b ≥ 2025

/-- @fonte tu_adempimenti 100 1
Proposed IRAP value per D.Lgs. 446/1997 artt. 5, 5-bis, 8, 10, without the
artt. 98–99 items relevant for IRAP. -/
def vpnBase (vpn componentiEscluse : Euro) : Euro := vpn - componentiEscluse

/-- @fonte tu_adempimenti 100 2
Their net balance varies the agreed value, minimum 2,000 euro. -/
def vpnConcordato (concordato saldoComponenti : Euro) : Euro := max (concordato + saldoComponenti) 200000

/-- @fonte tu_adempimenti 101 1
No effect for VAT: «la cui applicazione avviene secondo le regole ordinarie». -/
def effettoIva (_adesione : Bool) : Bool := false

/-! ## Art. 102 — Rilevanza delle basi concordate -/

/-- @fonte tu_adempimenti 102 1
Higher or lower actual income is irrelevant for income taxes, IRAP and
contributions; contributions may be paid on actual income if higher. Returns
the base for contributions. -/
def baseContributiva (concordato effettivo : Euro) (sceltaEffettivo : Bool) : Euro :=
  if sceltaEffettivo && effettivo > concordato then effettivo else concordato

/-- @fonte tu_adempimenti 102 2
Exceptional circumstances (ministerial decree) causing actual income «eccedenti
la misura del trenta per cento» below the agreed one end the concordato from
that period. -/
def cessazionePerCircostanzeEccezionali (circostanzaDecreto : Bool) (concordato effettivo : Euro) : Bool :=
  circostanzaDecreto && 100 * (concordato - effettivo) > 30 * concordato

/-- @fonte tu_adempimenti 102 3
Adherents get the art. 49 c. 15 rewards, VAT ones included. -/
def beneficiCpb (adesione : Bool) : List BeneficioIsa :=
  if adesione then [.esoneroVistoCompensazione, .esoneroVistoRimborsoIva, .noSocietaNonOperative,
    .noPresunzioniSemplici, .anticipoDecadenza, .noSintetico] else []

/-- @fonte tu_adempimenti 102 3-bis
From 2026-2027, an amending return fixing revenue/data errors redetermines
the agreed values on the corrected data; penalties (TU sanzioni art. 33
included) can be settled by ravvedimento. -/
def concordatoRideterminato (b : Biennio) (integrativa : Bool) (originario rideterminato : Euro) : Euro :=
  if b ≥ 2026 && integrativa then rideterminato else originario

/-! ## Art. 104 — Imposta sostitutiva sul maggior reddito -/

/-- @fonte tu_adempimenti 104 1 a
10 % if prior score ≥ 8. -/
def aliquota104a (p : Nat) : Option Nat := if p ≥ 80 then some 10 else none
/-- @fonte tu_adempimenti 104 1 b
12 % if 6 ≤ score < 8. -/
def aliquota104b (p : Nat) : Option Nat := if 60 ≤ p && p < 80 then some 12 else none
/-- @fonte tu_adempimenti 104 1 c
15 % if score < 6. -/
def aliquota104c (p : Nat) : Option Nat := if p < 60 then some 15 else none

/-- @fonte tu_adempimenti 104 1
Optional substitute tax on the excess of agreed income over the prior
declared income (adjusted under artt. 98–99). -/
def eccedenzaConcordata (concordato precedenteRettificato : Euro) : Euro := max 0 (concordato - precedenteRettificato)

def aliquotaSostitutiva (p : Nat) : Nat := ((aliquota104a p <|> aliquota104b p) <|> aliquota104c p).getD 15

/-- @fonte tu_adempimenti 104 2 a
Above 85,000 euro of excess, IRPEF payers pay at the TU redditi art. 11 c. 1
c) rate on the part above. -/
def aliquotaOltreSogliaIrpef (aliquotaArt11c1c : Nat) : Nat := aliquotaArt11c1c
/-- @fonte tu_adempimenti 104 2 b
IRES payers at the TU redditi art. 86 rate. -/
def aliquotaOltreSogliaIres (aliquotaArt86 : Nat) : Nat := aliquotaArt86

/-- @fonte tu_adempimenti 104 2
Rates apply up to an excess of 85,000 euro; the part above at a) or b). -/
def impostaSostitutiva (eccedenza : Euro) (p : Nat) (aliquotaOltre : Nat) (sogliaApplicabile : Bool) : Euro :=
  if sogliaApplicabile then
    pct (min eccedenza 8500000) (aliquotaSostitutiva p) 100 + pct (max 0 (eccedenza - 8500000)) aliquotaOltre 100
  else pct eccedenza (aliquotaSostitutiva p) 100

theorem sostitutiva_esempio : impostaSostitutiva 10000000 85 43 true = 850000 + 645000 := by decide

/-- @fonte tu_adempimenti 104 3
c. 2 applies from adhesions for 2025-2026 not exercised before 13 June 2025. -/
def sogliaArt104Applicabile (b : Biennio) (adesione : Data) : Bool :=
  b ≥ 2026 || (b == 2025 && !adesione.ltB ⟨2025, 6, 13⟩)

/-- @fonte tu_adempimenti 104 4
On renewal, the benchmark is actual income declared in the period before the
renewal biennium (adjusted). -/
def parametroRinnovo (rinnovo : Bool) (precedenteOriginario effettivoPreRinnovo : Euro) : Euro :=
  if rinnovo then effettivoPreRinnovo else precedenteOriginario

/-- @fonte tu_adempimenti 104 5
Paid by the income-tax balance deadline of the period of the excess (with
D.P.R. 435/2001 art. 17 c. 2 extension). -/
def sostitutivaTempestiva (versamento scadenzaSaldo : Data) : Bool := entro versamento scadenzaSaldo

/-! ## Artt. 105–106 — Cessazione e decadenza -/

/-- Facts for cessation. -/
structure FattiCessazioneCpb where
  cambioAttivita : Bool
  stessoIsaNuovaAttivita : Bool
  cessazioneAttivita : Bool
  forfetario : Bool
  operazioneStraordinariaOAumentoSoci : Bool   -- with the e)/d) savings already applied
  ricavi : Euro
  limiteIsa : Euro
  professionistaEAssociazioneDisallineati : Bool  -- f)
  associazioneESocioDisallineati : Bool           -- g)
  stessoIsaAssociazione : Bool

/-- @fonte tu_adempimenti 105 1 a
Change of activity, unless the new one has the same ISA. -/
def cess105a (f : FattiCessazioneCpb) : Bool := f.cambioAttivita && !f.stessoIsaNuovaAttivita
/-- @fonte tu_adempimenti 105 1 b
Cessation of activity. -/
def cess105b (f : FattiCessazioneCpb) : Bool := f.cessazioneAttivita
/-- @fonte tu_adempimenti 105 1 c
Joining the forfetario regime. -/
def cess105c (f : FattiCessazioneCpb) : Bool := f.forfetario
/-- @fonte tu_adempimenti 105 1 d
Merger, demerger, contribution or increase of partners (same savings as
art. 94 c. 1 e)). -/
def cess105d (f : FattiCessazioneCpb) : Bool := f.operazioneStraordinariaOAumentoSoci
/-- @fonte tu_adempimenti 105 1 e
Revenues above the ISA limit «maggiorato del 50 per cento». -/
def cess105e (f : FattiCessazioneCpb) : Bool := 2 * f.ricavi > 3 * f.limiteIsa
/-- @fonte tu_adempimenti 105 1 f
Professional adheres but the association does not (from 2026-2027: unless
different ISA). -/
def cess105f (f : FattiCessazioneCpb) (b : Biennio) : Bool :=
  f.professionistaEAssociazioneDisallineati && (b < 2026 || f.stessoIsaAssociazione)
/-- @fonte tu_adempimenti 105 1 g
Association adheres but a professional partner does not (same saving). -/
def cess105g (f : FattiCessazioneCpb) (b : Biennio) : Bool :=
  f.associazioneESocioDisallineati && (b < 2026 || f.stessoIsaAssociazione)

/-- @fonte tu_adempimenti 105 2
f) and g) from options for 2025-2026 not before 13 June 2025. -/
def fgCessazioneApplicabili := fgApplicabili

/-- @fonte tu_adempimenti 105 1
The concordato ends from the period in which any cause occurs. -/
def cessaConcordato (f : FattiCessazioneCpb) (b : Biennio) (opzione : Data) : Bool :=
  cess105a f || cess105b f || cess105c f || cess105d f || cess105e f ||
  (fgCessazioneApplicabili b opzione && (cess105f f b || cess105g f b))

/-- Facts for forfeiture. -/
structure FattiDecadenzaCpb where
  attivitaNonDichiarate : Euro       -- a) found on assessment
  ricaviDichiarati : Euro
  redditoCorretto : Euro             -- b)
  redditoConcordato : Euro
  violazioniNonLievi : Bool          -- c), per c. 2
  omessoVersamento95 : Bool          -- e)
  pagatoEntro60Giorni : Bool

/-- @fonte tu_adempimenti 106 1 a
Undeclared assets or non-existent liabilities «superiore al 30 per cento dei
ricavi o compensi dichiarati». -/
def dec106a (f : FattiDecadenzaCpb) : Bool := 100 * f.attivitaNonDichiarate > 30 * f.ricaviDichiarati
/-- @fonte tu_adempimenti 106 1 b
Errors in prior-period data making the correct value «superiori di almeno il
30 per cento» to the agreed one. -/
def dec106b (f : FattiDecadenzaCpb) : Bool := 100 * f.redditoCorretto ≥ 130 * f.redditoConcordato
/-- @fonte tu_adempimenti 106 1 c
Other non-minor violations of c. 2. -/
def dec106c (f : FattiDecadenzaCpb) : Bool := f.violazioniNonLievi
/-- @fonte tu_adempimenti 106 1 e
Non-payment of art. 95 c. 2 sums within 60 days of the art. 243 c. 3 notice
(art. 292). -/
def dec106e (f : FattiDecadenzaCpb) : Bool := f.omessoVersamento95 && !f.pagatoEntro60Giorni

/-- @fonte tu_adempimenti 106 1
The concordato lapses for both periods in cases a), b), c), e) (d) repealed). -/
def decadeConcordato (f : FattiDecadenzaCpb) : Bool := dec106a f || dec106b f || dec106c f || dec106e f

/-- Violations relevant under c. 2. -/
structure ViolazioniCpb where
  reatoTributario : Bool              -- a)
  isaInesattoOltre30 : Bool           -- b)
  violazioniArt27_28_30 : Bool        -- c) 1)
  violazioniArt31c3_4 : Nat           -- c) 2) number, on different days
  violazioneArt34c2 : Bool            -- c) 3)
  violazioneArt36c9_10 : Bool         -- c) 4)
  ravvedimentoTempestivo : Bool       -- c. 3

/-- @fonte tu_adempimenti 106 2 a
Ascertained conduct matching the TU sanzioni crimes (Part II, Title I, Chapter
I, Sections I–III) for the concordato periods. -/
def nonLieve106a (v : ViolazioniCpb) : Bool := v.reatoTributario
/-- @fonte tu_adempimenti 106 2 b
Wrong ISA data reducing the agreed value by more than 30 %. -/
def nonLieve106b (v : ViolazioniCpb) : Bool := v.isaInesattoOltre30
/-- @fonte tu_adempimenti 106 2 c
TU sanzioni artt. 27 c. 1, 28 c. 1, 30 c. 1; art. 31 cc. 3–4 «in numero pari o
superiore a tre, commesse in giorni diversi»; art. 34 c. 2; art. 36 cc. 9–10. -/
def nonLieve106c (v : ViolazioniCpb) : Bool :=
  v.violazioniArt27_28_30 || v.violazioniArt31c3_4 ≥ 3 || v.violazioneArt34c2 || v.violazioneArt36c9_10

/-- @fonte tu_adempimenti 106 3
a) and b) do not count if regularised by ravvedimento before being ascertained
and before audits known to the author. -/
def violazioniNonLievi (v : ViolazioniCpb) : Bool :=
  ((nonLieve106a v || nonLieve106b v) && !v.ravvedimentoTempestivo) || nonLieve106c v

/-- @fonte tu_adempimenti 106 2
c. 1 c) violations are those of a)–c). -/
def violazioniNonLieviC2 := violazioniNonLievi

/-- @fonte tu_adempimenti 106 4
On forfeiture, taxes and contributions on the agreed values remain due if
higher than actual. -/
def baseDopoDecadenza (concordato effettivo : Euro) : Euro := max concordato effettivo

/-! ## Artt. 107–108 -/

/-- @fonte tu_adempimenti 107 1
No art. 254 assessments for concordato periods unless the art. 106 causes are
found. -/
def accertamento254Ammesso (periodoConcordato causaDecadenza : Bool) : Bool :=
  !periodoConcordato || causaDecadenza

/-- @fonte tu_adempimenti 108 1
Art. 344 c. 1 does not apply to the adhesion. -/
def art344c1ApplicabileAdesione : Bool := false

/-- @fonte tu_adempimenti 108 2
Income-tested benefits (also non-tax, and ISEE) use actual, not agreed, income. -/
def redditoPerRequisiti (_concordato effettivo : Euro) : Euro := effettivo

end LeanLeggi.Codice.Adempimenti
