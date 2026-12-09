import LeanLeggi.Codice.ImposteRedditi.Art327_332
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 333–339-bis
Pillar Two: effective tax rate, top-up tax, substance-based income
exclusion, additional top-up, de minimis, minority-owned entities, safe
harbours.

@nonnormativo tu_imposte_redditi 339 3 pure delegation to a ministerial decree for the safe-harbour rules
@nonnormativo tu_imposte_redditi 339-bis 7 pure delegation to a ministerial decree («modalita', termini, elementi e condizioni»)
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteD
open LeanLeggi.Codice

/-! ## Art. 333 — ETR -/

/-- Values of one constituent entity for the jurisdictional computation. -/
structure ValoriImpresa where
  redditoRilevante : Euro        -- positive = income, negative = loss
  imposteRettificate : Euro
  /-- investment entity or insurance investment entity (c. 4) -/
  entitaInvestimento : Bool := false
  /-- member of a minority-owned subgroup or stand-alone minority-owned entity (art. 338 cc. 3, 5) -/
  minoritaria : Bool := false

/-- Entities counted for the country's ETR. -/
def computabili (xs : List ValoriImpresa) : List ValoriImpresa :=
  xs.filter fun x => !x.entitaInvestimento && !x.minoritaria

/-- @fonte tu_imposte_redditi 333 3
Net qualifying income or loss of the country = income of all entities
there − losses of all entities there.
@fonte tu_imposte_redditi 333 4
Investment entities and insurance investment entities are left out. -/
def redditoNettoPaese (xs : List ValoriImpresa) : Euro :=
  ((computabili xs).map (·.redditoRilevante)).foldl (· + ·) 0

/-- @fonte tu_imposte_redditi 333 2
Adjusted covered taxes of the country: algebraic sum over its entities. -/
def imposteRettificatePaese (xs : List ValoriImpresa) : Euro :=
  ((computabili xs).map (·.imposteRettificate)).foldl (· + ·) 0

/-- @fonte tu_imposte_redditi 333 1
ETR computed per year and per country, only if there is net qualifying
income; = adjusted covered taxes / net qualifying income, possibly
negative (save art. 334 c. 2).
@fonte tu_imposte_redditi 333 5
Each stateless entity is computed on its own (call with a singleton list). -/
def aliquotaEffettiva (xs : List ValoriImpresa) : Option Rapporto :=
  let r := redditoNettoPaese xs
  if r > 0 then some ⟨imposteRettificatePaese xs, r⟩ else none

/-! ## Art. 334 — Top-up tax -/

/-- @fonte tu_imposte_redditi 334 2
Top-up percentage = 15 % − ETR; with net income and negative adjusted taxes
the ETR is taken as zero (the negative amount is carried forward). -/
def aliquotaIntegrativa (etr : Rapporto) : Rapporto :=
  let e : Rapporto := if etr.num < 0 then ⟨0, 1⟩ else etr
  ⟨15 * e.den - 100 * e.num, 100 * e.den⟩

/-- @fonte tu_imposte_redditi 334 2
Third period: the negative adjusted taxes are carried forward and used to
reduce later positive adjusted taxes until exhausted.
@fonte tu_imposte_redditi 334 3
On disposal the carry-forward stays with the selling group, and is used
again if the group re-enters the country. Returns (adjusted taxes after
use, residual carry-forward). -/
def usoImposteNegative (imposte riporto : Euro) (gruppoPresente : Bool) : Euro × Euro :=
  usoEccedenzaNegativa imposte riporto gruppoPresente

/-- @fonte tu_imposte_redditi 334 6
Excess profit = positive part of (net qualifying income − substance-based
income exclusion, art. 335). -/
def profittoEccedente (redditoNetto riduzioneSostanza : Euro) : Euro := max 0 (redditoNetto - riduzioneSostanza)

/-- When a QDMTT is not considered due (c. 4 a)–b)). -/
structure ContestazioneQdmtt where
  contestataDalGruppo : Bool
  dichiarataNonPrelevabile : Bool

/-- @fonte tu_imposte_redditi 334 4
Top-up = excess profit × top-up percentage + additional top-up (art. 336)
− QDMTT (or qualified equivalent), floored at zero; the QDMTT reduces it
only if due, i.e. not a) challenged by the group on legitimacy grounds
(constitutional or international) nor b) declared non-leviable by the
country's tax authority.
@fonte tu_imposte_redditi 334 1
Computed per country when its ETR is below the minimum rate. -/
def imposizioneIntegrativaPaese (etr : Option Rapporto) (redditoNetto riduzioneSostanza addizionale qdmtt : Euro)
    (c : ContestazioneQdmtt) : Euro :=
  let qd := if c.contestataDalGruppo || c.dichiarataNonPrelevabile then 0 else qdmtt
  let base := match etr with
    | some e =>
      let ee : Rapporto := if e.num < 0 then ⟨0, 1⟩ else e
      if Rapporto.lt ee aliquotaMinimaP2 then (aliquotaIntegrativa e).applica (profittoEccedente redditoNetto riduzioneSostanza) else 0
    | none => 0
  max 0 (base + addizionale - qd)

theorem topup_esempio :
    imposizioneIntegrativaPaese (some ⟨50, 1000⟩) 1000 200 0 0 ⟨false, false⟩ = 80 := by decide

/-- Exceptions of c. 5 a)–f) to the QDMTT safe harbour. -/
structure EccezioniSafeHarbourQdmtt where
  trasparentiNonCoperte : Bool         -- a)
  entitaInvestimentoNonCoperte : Bool  -- b)
  senzaFaseIniziale : Bool             -- c) no QDMTT exclusion period analogous to art. 356 (entity not covered)
  jvResponsabilitaAlGruppo : Bool      -- d)
  senzaRegoleArt354 : Bool             -- e)
  cartolarizzazioniNonCoperte : Bool   -- f)

/-- @fonte tu_imposte_redditi 334 5
Election: the top-up is zero if the QDMTT meets the conditions of an
international safe-harbour agreement (art. 339 c. 2), except for the
entities of a)–f). -/
def safeHarbourQdmtt (opzione qdmttConformeAccordo : Bool) (e : EccezioniSafeHarbourQdmtt) : Bool :=
  opzione && qdmttConformeAccordo && !(e.trasparentiNonCoperte || e.entitaInvestimentoNonCoperte
    || e.senzaFaseIniziale || e.jvResponsabilitaAlGruppo || e.senzaRegoleArt354 || e.cartolarizzazioniNonCoperte)

/-- @fonte tu_imposte_redditi 334 7
Top-up of each entity with qualifying income = country top-up (c. 4 first
period) × its income / sum of incomes of the entities in the country (save
art. 336 c. 3).
@fonte tu_imposte_redditi 334 8
Without net income in the year, a recomputed top-up (art. 336 c. 1) is
split on the incomes of the recomputed years (pass those incomes). -/
def imposizioneIntegrativaImpresa (topupPaese redditoImpresa sommaRedditiPositivi : Euro) : Euro :=
  if sommaRedditiPositivi ≤ 0 || redditoImpresa ≤ 0 then 0 else topupPaese * redditoImpresa / sommaRedditiPositivi

/-- @fonte tu_imposte_redditi 334 9
A stateless entity's top-up is computed separately from all others. -/
def imposizioneApolide (etr : Option Rapporto) (reddito riduzione addizionale : Euro) : Euro :=
  imposizioneIntegrativaPaese etr reddito riduzione addizionale 0 ⟨false, false⟩

/-- @fonte tu_imposte_redditi 334 10
A qualified QDMTT not paid within the fourth year after the year due is
added to the IIR due by the Italian parent. -/
def iirMaggiorata (iir qdmttNonPagata : Euro) (anniDallaDebenza : Nat) : Euro :=
  if anniDallaDebenza > 4 then iir + qdmttNonPagata else iir

/-! ## Art. 335 — Substance-based income exclusion -/

/-- @fonte tu_imposte_redditi 335 1 a
«dipendenti ammissibili»: full- or part-time employees and independent
contractors in the ordinary operations under the group's direction and
control. -/
def dipendenteAmmissibile (dipendente prestatoreIndipendenteSottoDirezione : Bool) : Bool :=
  dipendente || prestatoreIndipendenteSottoDirezione

/-- @fonte tu_imposte_redditi 335 1 b
«spese salariali ammissibili»: compensation incl. salaries, wages, direct
and separate benefits (health insurance, pension contributions), payroll and
employment taxes, employer social security contributions. -/
def speseSalariali (retribuzioni benefici impostePayroll contributiDatore : Euro) : Euro :=
  retribuzioni + benefici + impostePayroll + contributiDatore

/-- Kinds of tangible asset, c. 1 c). -/
inductive TipoBeneMateriale
  | immobiliImpianti | risorseNaturali | dirittoUso | licenzaPubblicaInvestimentoSignificativo | altro
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 335 1 c
«immobilizzazioni materiali ammissibili»: 1)–4) located in the country. -/
def beneAmmissibile (t : TipoBeneMateriale) (nelPaese : Bool) : Bool :=
  nelPaese && t != .altro

/-- @fonte tu_imposte_redditi 335 3
Payroll carve-out = 5 % of eligible payroll costs for activities in the
country, except those capitalized in eligible assets (a)) or attributable
to art. 324 excluded income (b)). -/
def riduzioneSalari (speseAmmissibili capitalizzate imputabiliArt324 : Euro) : Euro :=
  pct (speseAmmissibili - capitalizzate - imputabiliArt324) 5 100

/-- @fonte tu_imposte_redditi 335 5
Carrying value = average of opening and closing values in the consolidated
accounts, net of depreciation and impairments, plus capitalized payroll.
@fonte tu_imposte_redditi 335 4
Tangible-asset carve-out = 5 % of that value, except real estate held for
sale, lease or investment (a)) and assets producing art. 324 income (b)). -/
def riduzioneBeni (valoreInizio valoreFine immobiliInvestimentoMedi beniArt324Medi : Euro) : Euro :=
  pct ((valoreInizio + valoreFine) / 2 - immobiliInvestimentoMedi - beniArt324Medi) 5 100

/-- @fonte tu_imposte_redditi 335 2
Net qualifying income is reduced by the sum of the payroll and tangible
carve-outs of every entity in the country, unless the filer elects (art.
352 c. 2) not to apply it for the year.
@fonte tu_imposte_redditi 335 10
Investment entities' carve-outs are not included.
@fonte tu_imposte_redditi 335 9
A stateless entity's carve-out is computed separately. -/
def riduzioneSostanzaPaese (rinuncia : Bool) (perImpresa : List (Bool × Euro × Euro)) : Euro :=
  if rinuncia then 0
  else ((perImpresa.filter fun (inv, _, _) => !inv).map fun (_, s, b) => s + b).foldl (· + ·) 0

/-- @fonte tu_imposte_redditi 335 6
A PE's payroll and assets are those in its separate accounts if located in
its country; they are not counted for the main entity; if the PE's income is
excluded (artt. 326 c. 1, 345 c. 5) they are excluded in the same
proportion. Returns the PE's eligible amount. -/
def importoAmmissibilePE (importoContabilitaSeparata : Euro) (nelPaesePE : Bool) (quotaEsclusa : Rapporto) : Euro :=
  if nelPaesePE then importoContabilitaSeparata - quotaEsclusa.applica importoContabilitaSeparata else 0

/-- @fonte tu_imposte_redditi 335 7
A flow-through entity's payroll and assets not allocated to a PE go a) to
the owners, in the art. 326 c. 4 proportion, if located in the owners'
country; b) to the entity itself if it is the UPE, reduced in proportion to
the income excluded by art. 345 cc. 1–2, if located in its country.
@fonte tu_imposte_redditi 335 8
Anything else is excluded. Amount allocated to one owner (or the UPE). -/
def importoTrasparente (importo : Euro) (capogruppo nelPaeseDestinatario : Bool) (quotaProprietario quotaEsclusa345 : Rapporto) : Euro :=
  if !nelPaeseDestinatario then 0
  else if capogruppo then importo - quotaEsclusa345.applica importo
  else quotaProprietario.applica importo

/-! ## Art. 336 — Additional top-up -/

/-- @fonte tu_imposte_redditi 336 1
When a later adjustment (artt. 323 c. 9, 329 c. 7, 332 cc. 2, 3, 5, 334 c. 10,
347 cc. 4, 6) requires recomputing a prior year, ETR and top-up are
recomputed under artt. 333–335 and any increase is an additional top-up of
the current year (art. 334 c. 4). -/
def imposizioneAddizionaleRicalcolo (topupRicalcolato topupOriginario : Euro) : Euro :=
  max 0 (topupRicalcolato - topupOriginario)

/-- @fonte tu_imposte_redditi 336 2
Without net income, each entity's income for art. 316 c. 2 = its allocated
top-up / 15 %.
@fonte tu_imposte_redditi 336 3
Same for an art. 328 c. 5 additional top-up (first period). -/
def redditoFittizio (imposizioneAttribuita : Euro) : Euro := imposizioneAttribuita * 100 / 15

/-- @fonte tu_imposte_redditi 336 3
The art. 328 c. 5 additional top-up is allocated pro rata to the entities
with adjusted taxes below zero and below income × 15 %, by (income × 15 %
− adjusted taxes). Input: (income or loss, adjusted taxes) per entity;
returns each share. -/
def ripartizioneAddizionale (totale : Euro) (imprese : List (Euro × Euro)) : List Euro :=
  let chiave := fun (x : Euro × Euro) =>
    let atteso := pct x.1 15 100
    if x.2 < 0 && x.2 < atteso then atteso - x.2 else 0
  let somma := (imprese.map chiave).foldl (· + ·) 0
  imprese.map fun x => if somma = 0 then 0 else totale * chiave x / somma

/-- @fonte tu_imposte_redditi 336 4
An entity allocated an additional top-up is a low-taxed entity for capo II. -/
def bassaImposizioneDaAddizionale (addizionaleAttribuita : Euro) (altrimenti : Bool) : Bool :=
  addizionaleAttribuita > 0 || altrimenti

/-! ## Art. 337 — De minimis -/

/-- Values of the country for one year. -/
structure AnnoDeMinimis where
  ricaviRilevanti : Euro   -- c. 3: revenues ± capo III adjustments
  redditoRilevante : Euro  -- c. 4: art. 333 c. 3 net income or loss

/-- Average with the c. 2 exclusion of prior years with no revenues or nil
income (the current year always counts). -/
def mediaDeMinimis (f : AnnoDeMinimis → Euro) (corrente : AnnoDeMinimis) (precedenti : List AnnoDeMinimis) : Euro :=
  let validi := corrente :: (precedenti.take 2).filter fun a => f a != 0
  (validi.map f).foldl (· + ·) 0 / (validi.length : Int)

/-- @fonte tu_imposte_redditi 337 1
Election: top-up zero for the year if a) average revenues < 10 million
euro and b) average income is a loss or below 1 million euro.
@fonte tu_imposte_redditi 337 2
Averages over the year and the two preceding, dropping preceding years with
no revenues / nil income.
@fonte tu_imposte_redditi 337 3
@fonte tu_imposte_redditi 337 4
Revenues adjusted per capo III; income = art. 333 c. 3 net amount.
@fonte tu_imposte_redditi 337 5
Not for stateless entities and investment entities, whose values are left
out (inputs must exclude them). -/
def deMinimis (opzione apolideOInvestimento : Bool) (corrente : AnnoDeMinimis) (precedenti : List AnnoDeMinimis) : Bool :=
  opzione && !apolideOInvestimento
  && mediaDeMinimis (·.ricaviRilevanti) corrente precedenti < 1000000000
  && mediaDeMinimis (·.redditoRilevante) corrente precedenti < 100000000

theorem deminimis_si : deMinimis true false ⟨900000000, 50000000⟩ [⟨0, 0⟩, ⟨1000000000, 0⟩] = true := by decide

/-! ## Art. 338 — Minority-owned entities -/

/-- @fonte tu_imposte_redditi 338 1 a
«impresa partecipata in misura minoritaria»: UPE holds ≤ 30 %. -/
def partecipataMinoritaria (quotaCapogruppoPct : Nat) : Bool := quotaCapogruppoPct ≤ 30

/-- @fonte tu_imposte_redditi 338 1 b
«impresa partecipante di minoranza»: a minority-owned entity with a
controlling interest in another, unless itself controlled by a minority-
owned entity. -/
def partecipanteMinoranza (minoritaria controllaAltraMinoritaria controllataDaMinoritaria : Bool) : Bool :=
  minoritaria && controllaAltraMinoritaria && !controllataDaMinoritaria

/-- @fonte tu_imposte_redditi 338 1 d
«impresa partecipata di minoranza»: a minority-owned entity controlled by a
minority-owning parent.
@fonte tu_imposte_redditi 338 1 c
«sottogruppo di minoranza»: the minority-owning parent plus those
entities. -/
def membroSottogruppo (partecipante minoritaria controllataDaPartecipanteMinoranza : Bool) : Bool :=
  partecipante || (minoritaria && controllataDaPartecipanteMinoranza)

/-- Computation unit for ETR and top-up. -/
inductive PerimetroCalcolo | gruppo | sottogruppo | singolaImpresa
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 338 2
A minority subgroup is computed as a separate group,
@fonte tu_imposte_redditi 338 3
and its values are left out of the group's country computation.
@fonte tu_imposte_redditi 338 4
A minority-owned entity outside a subgroup is computed on its own,
@fonte tu_imposte_redditi 338 5
and left out of the group's computation; not for investment entities.
@fonte tu_imposte_redditi 338 6
These exclusions (cc. 3, 5) do not apply for the de minimis test (art. 337). -/
def perimetroCalcolo (minoritaria membroSottogruppo entitaInvestimento perDeMinimis : Bool) : PerimetroCalcolo :=
  if perDeMinimis || !minoritaria then .gruppo
  else if membroSottogruppo then .sottogruppo
  else if entitaInvestimento then .gruppo else .singolaImpresa

/-- @fonte tu_imposte_redditi 338 7
Artt. 326 cc. 3–4 (flow-through minority parent) and 315 (POPE holdings)
still apply; the minority-owning parent is not a UPE of the subgroup. -/
def controllanteCapogruppoDelSottogruppo (partecipanteMinoranza eCapogruppoAltrimenti : Bool) : Bool :=
  eCapogruppoAltrimenti && !partecipanteMinoranza

/-! ## Artt. 339–339-bis — Safe harbours -/

/-- @fonte tu_imposte_redditi 339 2
An international safe-harbour agreement is a set of rules agreed «da tutti
gli Stati membri dell'Unione europea». -/
def accordoSafeHarbourValido (concordatoDaTuttiGliStatiUe : Bool) : Bool := concordatoDaTuttiGliStatiUe

/-- @fonte tu_imposte_redditi 339 1
Election: the group's top-up in a country is zero if its entities' ETR meets
the conditions of such an agreement. -/
def safeHarbour (opzione accordoValido condizioniRispettate : Bool) : Bool :=
  opzione && accordoValido && condizioniRispettate

/-- @fonte tu_imposte_redditi 339-bis 1
cc. 2–4 supplement the agreed safe harbours and apply to years beginning on
or after 1.1.2026. -/
def regimi339bisApplicabili (inizioEsercizio : Data) : Bool := Data.le ⟨2026, 1, 1⟩ inizioEsercizio

/-- @fonte tu_imposte_redditi 339-bis 2
Election: IIR and UTPR are zero for entities whose UPE is in a country with
a «regime coesistente qualificato» (side-by-side).
@fonte tu_imposte_redditi 339-bis 3
Election: UTPR zero for entities located in a country with a qualified UPE
regime. Returns (IIR zero, UTPR zero). -/
def azzeramento339bis (inizio : Data) (opzioneC2 capogruppoInRegimeCoesistente opzioneC3 paeseRegimeQualificatoCapogruppo : Bool) : Bool × Bool :=
  let ok := regimi339bisApplicabili inizio
  let c2 := ok && opzioneC2 && capogruppoInRegimeCoesistente
  let c3 := ok && opzioneC3 && paeseRegimeQualificatoCapogruppo
  (c2, c2 || c3)

/-- @fonte tu_imposte_redditi 339-bis 5
With the c. 4 election, adjusted covered taxes are increased by the lower of
the qualified tax incentive used and the substance-based cap. -/
def imposteConIncentivo (imposteRettificate incentivoUtilizzato limiteSostanza : Euro) : Euro :=
  imposteRettificate + min incentivoUtilizzato limiteSostanza

/-- @fonte tu_imposte_redditi 339-bis 4
Election: the top-up corresponding to qualified tax incentives is zero, i.e.
the top-up is the one computed with c. 5 taxes; the incentive top-up is
|a) − b)|. Returns (top-up due, top-up waived). -/
def imposizioneConIncentivi (opzione : Bool) (topupConC5 topupSenzaOpzione : Euro) : Euro × Euro :=
  if opzione then (topupConC5, (topupSenzaOpzione - topupConC5).natAbs) else (topupSenzaOpzione, 0)

/-- @fonte tu_imposte_redditi 339-bis 6
Election: QRTCs and MTTCs based on expenditure or production are treated as
qualified incentives: they leave the qualifying income and reduce adjusted
covered taxes (cc. 4–5 apply). Returns (income contribution, tax change). -/
def creditoComeIncentivo (opzione parametratoSpeseOProduzione : Bool) (credito : Euro) : Euro × Euro :=
  if opzione && parametratoSpeseOProduzione then (0, -credito) else (credito, 0)

end LeanLeggi.Codice.ImposteRedditi.ParteD
