import LeanLeggi.Codice.ImposteRedditi.Art340_347
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 348–360
Pillar Two: investment entities, elections, filing, payment, transitional
rules, dispute prevention, entry into force.

@nonnormativo tu_imposte_redditi 351 8 pure delegation to a ministerial decree for the transmission of the return
@nonnormativo tu_imposte_redditi 353 3 pure delegation to a ministerial decree for filing and payment modalities
@nonnormativo tu_imposte_redditi 359 3 pure delegation to a ministerial decree for the MAP procedures
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteD
open LeanLeggi.Codice

/-! ## Art. 348 — Investment entities -/

/-- An investment entity for art. 348. -/
structure EntitaInvestimento where
  redditoRilevante : Euro
  /-- art. 316 allocable share to the UPE, ignoring interests under artt. 349/350 options -/
  quotaCapogruppo : Rapporto
  /-- adjusted covered taxes on the group's share -/
  imposteQuotaGruppo : Euro
  /-- covered taxes allocated to it under art. 331 -/
  imposteArt331 : Euro
  /-- SBIE computed under art. 335 cc. 1–7 on the full payroll and assets -/
  riduzioneSostanzaPiena : Euro

/-- @fonte tu_imposte_redditi 348 5
Group's share of income = income × art. 316 share to the UPE (ignoring
interests under the artt. 349/350 options). -/
def quotaRedditoGruppo (e : EntitaInvestimento) : Euro := e.quotaCapogruppo.applica e.redditoRilevante

/-- @fonte tu_imposte_redditi 348 3
Adjusted taxes = taxes on the group's share + art. 331 taxes; excluding
those on the non-group share. -/
def imposteEntitaInvestimento (e : EntitaInvestimento) : Euro := e.imposteQuotaGruppo + e.imposteArt331

/-- @fonte tu_imposte_redditi 348 6
SBIE per art. 335 cc. 1–7, with payroll and assets counted in the ratio of
the group's share of income to total income. -/
def riduzioneSostanzaInvestimento (e : EntitaInvestimento) : Euro :=
  if e.redditoRilevante = 0 then 0 else e.riduzioneSostanzaPiena * quotaRedditoGruppo e / e.redditoRilevante

/-- @fonte tu_imposte_redditi 348 1
The ETR of an investment entity (not transparent, not under artt. 349–350)
is computed separately from its country.
@fonte tu_imposte_redditi 348 2
ETR = adjusted taxes / group's share of income; several in one country are
aggregated.
@fonte tu_imposte_redditi 348 4
Top-up = (15 % − ETR, if positive) × (group's share − SBIE), aggregated per
country. Unlike art. 334 c. 2, no rule sets a negative ETR to zero here, so
with negative adjusted taxes the top-up rate exceeds 15 %.
@fonte tu_imposte_redditi 348 7
Also for insurance investment entities (allegato B n. 15). -/
def imposizioneEntitaInvestimento (xs : List EntitaInvestimento) : Euro :=
  let r := (xs.map quotaRedditoGruppo).foldl (· + ·) 0
  let i := (xs.map imposteEntitaInvestimento).foldl (· + ·) 0
  let s := (xs.map riduzioneSostanzaInvestimento).foldl (· + ·) 0
  if r > 0 && 100 * i < 15 * r then
    (15 * r - 100 * i) * max 0 (r - s) / (100 * r)
  else 0

theorem investimento_imposte_negative :
    imposizioneEntitaInvestimento [⟨1000, ⟨1, 1⟩, -50, 0, 0⟩] = 200 := by decide

/-! ## Art. 349 — Investment entity as tax transparent -/

/-- @fonte tu_imposte_redditi 349 1
Election: an investment (or insurance investment) entity may be treated as
fiscally transparent if the owner is taxed on a mark-to-market or similar
fair-value basis at a rate ≥ the minimum rate.
@fonte tu_imposte_redditi 349 2
An indirect holder is mark-to-market for the lower entity if it is so for
its direct holding in the upper investment entity. -/
def trasparenzaEntitaInvestimento (opzione marketToMarketDirettoOIndiretto : Bool) (aliquotaTitolarePct : Nat) : Bool :=
  opzione && marketToMarketDirettoOIndiretto && aliquotaTitolarePct ≥ 15

/-- @fonte tu_imposte_redditi 349 3
Five-year election (art. 352 c. 1); on revocation, gains or losses on
disposals use the fair value on the first day of the revocation year. -/
def utileDismissioneDopoRevoca (corrispettivo fairValueInizioAnnoRevoca : Euro) : Euro :=
  corrispettivo - fairValueInizioAnnoRevoca

/-! ## Art. 350 — Taxable distribution method -/

/-- @fonte tu_imposte_redditi 350 1 a
«esercizio di verifica»: the third year before the reference year.
@fonte tu_imposte_redditi 350 1 b
«periodo di verifica»: from the first day of the test year to the last day
of the reference year in which the interest is held. -/
def esercizioVerifica (riferimento : Nat) : Nat := riferimento - 3

/-- @fonte tu_imposte_redditi 350 1 c
«distribuzioni presunte»: undistributed income taxed at the owner under
national law for that year.
@fonte tu_imposte_redditi 350 8
A deemed distribution exists also, in every case, on transfer of a (direct
or indirect) interest outside the group, equal to the share of undistributed
net income attributable to it at the transfer date. -/
def distribuzionePresunta (tassataPressoTitolare : Bool) (redditoNonDistribuito : Euro)
    (trasferimentoFuoriGruppo : Bool) (quotaNonDistribuitoAllaData : Euro) : Euro :=
  (if tassataPressoTitolare then redditoNonDistribuito else 0)
  + (if trasferimentoFuoriGruppo then quotaNonDistribuitoAllaData else 0)

/-- @fonte tu_imposte_redditi 350 2
Election available if owner and entity are jointly taxed on the distributed
and earned income at ≥ 15 %; not for owners that are investment entities.
@fonte tu_imposte_redditi 350 10
Also for insurance investment entities. -/
def opzioneDistribuzioneImponibileAmmessa (aliquotaComplessivaPct : Nat) (titolareEntitaInvestimento : Bool) : Bool :=
  aliquotaComplessivaPct ≥ 15 && !titolareEntitaInvestimento

/-- @fonte tu_imposte_redditi 350 3
Distributions and deemed distributions are included in the income of the
(non-investment) owner that received them, together with the creditable
covered taxes of the entity (in income and in adjusted taxes).
@fonte tu_imposte_redditi 350 4
The entity's income and taxes are excluded from the ETR (except those
creditable taxes). Returns (owner income added, owner taxes added). -/
def distribuzioneImponibile (distribuzioni presunte imposteAccreditabili : Euro) : Euro × Euro :=
  (distribuzioni + presunte + imposteAccreditabili, imposteAccreditabili)

/-- @fonte tu_imposte_redditi 350 6
Undistributed net income of the test year = income of that year reduced, to
not below zero, by a) its covered taxes, b) distributions and deemed
distributions to non-investment-entity holders in the test period, c) losses
of the test period, d) residual losses not yet used for an earlier test year.
@fonte tu_imposte_redditi 350 7
Distributions and losses already used for an earlier test year do not reduce
it again (inputs must exclude them). -/
def redditoNonDistribuito (reddito imposte distribuzioni perditePeriodo perditeResidue : Euro) : Euro :=
  max 0 (reddito - imposte - distribuzioni - perditePeriodo - perditeResidue)

/-- @fonte tu_imposte_redditi 350 5
The owner's share of the test year's undistributed net income is income of
the investment entity for the year, and that × 15 % is a top-up of a
low-taxed entity for capo II.
@fonte tu_imposte_redditi 350 9
Five-year election (art. 352 c. 1); on revocation, the share of undistributed
income for the test year (as of the day before) is income of the revocation
year, × 15 % as top-up. -/
def topupNonDistribuito (quotaTitolare : Rapporto) (nonDistribuito : Euro) : Euro × Euro :=
  let r := quotaTitolare.applica nonDistribuito
  (r, pct r 15 100)

/-! ## Art. 351 — Information return -/

/-- @fonte tu_imposte_redditi 351 1 a
«Accordo qualificato tra autorita' competenti»: bilateral or multilateral
agreement for automatic exchange of the returns.
@fonte tu_imposte_redditi 351 1 b
«comunicazione rilevante»: the form with the c. 5 information.
@fonte tu_imposte_redditi 351 1 c
«impresa locale designata»: Italian entity designated by the other Italian
group entities to file for them. -/
inductive Dichiarante | impresaStessa | impresaLocaleDesignata | capogruppoEstera | impresaDesignataEstera
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 351 2
Each Italian entity (or flow-through entity incorporated in Italy) files,
or the designated local entity files for it.
@fonte tu_imposte_redditi 351 3
No Italian filing if filed a) by the UPE or b) by the designated filing
entity, located in a country with a qualifying competent authority
agreement with Italy for that year. Returns who files. -/
def dichiarante351 (upeInPaeseConAccordo designataEsteraInPaeseConAccordo localeDesignata : Bool) : Dichiarante :=
  if upeInPaeseConAccordo then .capogruppoEstera
  else if designataEsteraInPaeseConAccordo then .impresaDesignataEstera
  else if localeDesignata then .impresaLocaleDesignata else .impresaStessa

/-- @fonte tu_imposte_redditi 351 4
In those cases each Italian entity notifies the Agency of the filer's
identity and country. -/
def obbligoNotificaDichiarante (d : Dichiarante) : Bool := d != .impresaStessa

/-- Contents of the return, c. 5 a)–d). -/
structure ContenutoComunicazione where
  datiIdentificativi : Bool       -- a)
  strutturaSocietaria : Bool      -- b)
  calcoloEtrETopup : Bool         -- c) 1)
  topupJV : Bool                  -- c) 2)
  allocazioneIirUtpr : Bool       -- c) 3)
  elencoOpzioni : Bool            -- d)

/-- @fonte tu_imposte_redditi 351 5
The return must contain a)–d). -/
def comunicazioneCompleta (c : ContenutoComunicazione) : Bool :=
  c.datiIdentificativi && c.strutturaSocietaria && c.calcoloEtrETopup && c.topupJV
  && c.allocazioneIirUtpr && c.elencoOpzioni

/-- Reduced contents, c. 6. -/
structure ContenutoRidotto where
  infoArt315 : Bool   -- a) POPE information, incl. artt. 316–318
  infoArt320 : Bool   -- b) UPE-country UTPR information, incl. art. 321
  infoQdmtt : Bool    -- c)

/-- @fonte tu_imposte_redditi 351 6
If the UPE is in a third country with rules assessed equivalent (art. 52 of
the Directive), the Italian entity or the designated local entity files a
reduced return with a)–c). -/
def comunicazioneRidottaCompleta (c : ContenutoRidotto) : Bool := c.infoArt315 && c.infoArt320 && c.infoQdmtt

/-- @fonte tu_imposte_redditi 351 7
The return and option notices are filed «entro il quindicesimo mese
successivo all'ultimo giorno dell'esercizio» (save art. 358).
@fonte tu_imposte_redditi 358 1
For the transitional year: «entro il diciottesimo mese successivo». Returns
the last month (year, month) for filing. -/
def termineComunicazione (fineEsercizio : Data) (esercizioTransitorio : Bool) : Nat × Nat :=
  meseSuccessivo fineEsercizio.anno fineEsercizio.mese (if esercizioTransitorio then 18 else 15)

theorem termine_2024 : termineComunicazione ⟨2024, 12, 31⟩ true = (2026, 6) := by decide

/-! ## Art. 352 — Elections -/

/-- Kind of election by duration. -/
inductive DurataOpzione | quinquennale | annuale
  deriving DecidableEq, Repr

/-- An election, named as «articolo.comma[.lettera]» exactly as art. 352
cites it (e.g. "323.13", "329.1.b"; "349" for a whole article). -/
abbrev RifOpzione := String

/-- @fonte tu_imposte_redditi 352 1
The five-year elections as listed: «artt. 311, comma 3, 323, commi 3, 7, 13
e 15, 349 e 350». -/
def opzioniQuinquennali352c1 : List RifOpzione := ["311.3", "323.3", "323.7", "323.13", "323.15", "349", "350"]

/-- @fonte tu_imposte_redditi 352 2
The one-year elections as listed: «artt. 323, comma 9, 328, comma 6, 329,
comma 1, lettera b), 332, commi 2 e 3, 335, comma 2, 337, comma 1 e 240,
comma 2» (the last is literally art. 240 c. 2, a coordination rule with no
election: see `AnomalieD`). -/
def opzioniAnnuali352c2 : List RifOpzione :=
  ["323.9", "328.6", "329.1.b", "332.2", "332.3", "335.2", "337.1", "240.2"]

/-- Duration art. 352 gives to an election: `none` if neither c. 1 nor c. 2
lists it. -/
def durataOpzione (o : RifOpzione) : Option DurataOpzione :=
  if opzioniQuinquennali352c1.contains o then some .quinquennale
  else if opzioniAnnuali352c2.contains o then some .annuale else none

/-- @fonte tu_imposte_redditi 352 1
Elections of artt. 311 c. 3, 323 cc. 3, 7, 13, 15, 349, 350 last five
consecutive years and renew automatically unless revoked; a revocation also
lasts five years. Whether an election made in `anno0` (and not revoked) is
locked in year `y`. -/
def opzioneQuinquennaleVincolante (anno0 y : Nat) : Bool := anno0 ≤ y && y < anno0 + 5

/-- @fonte tu_imposte_redditi 352 1
Whether election `o`, first made in `anno0`, binds in year `y` (five-year
elections only). -/
def opzioneListataVincolante (o : RifOpzione) (anno0 y : Nat) : Bool :=
  durataOpzione o == some .quinquennale && opzioneQuinquennaleVincolante anno0 y

/-- @fonte tu_imposte_redditi 352 2
Elections of artt. 323 c. 9, 328 c. 6, 329 c. 1 b), 332 cc. 2–3, 335 c. 2,
337 c. 1 and «240, comma 2» [sic: 347 c. 2] last one year and renew
automatically unless revoked by year end. -/
def opzioneAnnualeVigente (esercitata revocataEntroFineEsercizioPrecedente : Bool) : Bool :=
  esercitata && !revocataEntroFineEsercizioPrecedente

/-- @fonte tu_imposte_redditi 352 3
The listed elections are notified to the tax authority of the filing
entity's country. -/
def opzioniComunicate352c3 : List RifOpzione :=
  ["311.3", "323.3", "323.7", "323.9", "323.13", "323.15", "329.1.b", "332.2", "335.2",
   "337.1", "347.2", "349", "350"]

def opzioneDaComunicare (articolo : RifOpzione) : Bool := opzioniComunicate352c3.contains articolo

/-! ## Art. 353 — Return, payment, assessment, sanctions -/

/-- @fonte tu_imposte_redditi 353 1
The annual tax return is filed by the deadline of the art. 351 c. 7 (or 358)
information return. -/
def termineDichiarazioneP2 (fineEsercizio : Data) (transitorio : Bool) : Nat × Nat :=
  termineComunicazione fineEsercizio transitorio

/-- @fonte tu_imposte_redditi 353 2
Two instalments: 90 % by the eleventh month after year end; the balance by
the last day of the month after the return deadline. Returns ((month of
first instalment, amount), (month of balance, amount)). -/
def rateP2 (fineEsercizio : Data) (transitorio : Bool) (dovuto : Euro) : (Nat × Nat × Euro) × (Nat × Nat × Euro) :=
  let r1 := meseSuccessivo fineEsercizio.anno fineEsercizio.mese 11
  let (ya, ma) := termineDichiarazioneP2 fineEsercizio transitorio
  let r2 := meseSuccessivo ya ma 1
  let acconto := pct dovuto 90 100
  ((r1.1, r1.2, acconto), (r2.1, r2.2, dovuto - acconto))

theorem rate_2025 : rateP2 ⟨2025, 12, 31⟩ false 1000 = ((2026, 11, 900), (2027, 4, 100)) := by decide

/-- @fonte tu_imposte_redditi 353 4
Assessment, sanctions, collection and litigation follow the income tax
rules «in quanto compatibili». -/
def disciplinaProceduraleP2 (regoleImposteRedditi : α) : α := regoleImposteRedditi

/-- @fonte tu_imposte_redditi 353 5
In the first three years of application no sanctions are imposed except for
wilful misconduct or gross negligence. -/
def sanzioneApplicabileP2 (esercizioDiApplicazione : Nat) (doloOColpaGrave : Bool) : Bool :=
  esercizioDiApplicazione > 3 || doloOColpaGrave

/-! ## Art. 354 — Transition: deferred taxes and transferred assets -/

/-- @fonte tu_imposte_redditi 354 1
«esercizio transitorio»: the first year the group is subject to this title,
to the Directive transposition in EU states, or to OECD rules in third
countries, for a country. -/
def esercizioTransitorio (anniSoggezione : List Nat) : Option Nat := anniSoggezione.min?

/-- @fonte tu_imposte_redditi 354 2
From the transition year the opening DTAs and DTLs (also unrecognized DTAs)
are taken into account, without art. 329 cc. 5 and 7.
@fonte tu_imposte_redditi 354 3
They count at the lower of the minimum-rate and nominal-rate values; DTAs
below the minimum rate are recomputed at 15 % to the extent they relate to
a GloBE loss; recognition changes are ignored. Value of one DTA/DTL given
its temporary difference. -/
def valoreFiscalitaDifferitaTransitoria (differenzaTemporanea : Euro) (aliquotaNominale : Rapporto)
    (relativaAPerditaRilevante : Bool) : Euro :=
  let aMinimo := pct differenzaTemporanea 15 100
  let aNominale := aliquotaNominale.applica differenzaTemporanea
  if relativaAPerditaRilevante && Rapporto.lt aliquotaNominale aliquotaMinimaP2 then aMinimo
  else min aMinimo aNominale

/-- @fonte tu_imposte_redditi 354 4
Excluded: DTAs on items excluded by capo III arising from transactions after
30.11.2021, and DTAs from losses more than five years before a new CIT of a
country that had none. -/
def dtaTransitoriaRilevante (elementoEscluso : Bool) (dataTransazione : Data)
    (perditaAnteNuovaImposta : Bool) (anniPrimaNuovaImposta : Nat) : Bool :=
  !(elementoEscluso && Data.lt ⟨2021, 11, 30⟩ dataTransazione)
  && !(perditaAnteNuovaImposta && anniPrimaNuovaImposta > 5)

/-- Kinds of DTA under c. 5. -/
inductive CategoriaDtaTransitoria
  | accordoDiscrezionale     -- a)
  | opzioneRetroattiva       -- b)
  | nuovaImpostaSocieta      -- c)
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 354 6
Uses of a) and b) DTAs from agreements/elections concluded by 18.11.2024
count in years beginning 1.1.2024–31.12.2025, excluding years ending after
30.6.2027; c) DTAs under CIT enacted by 18.11.2024 count in years beginning
1.1.2025–31.12.2026, excluding years ending after 30.6.2028. -/
def utilizzoDtaAmmesso (c : CategoriaDtaTransitoria) (dataAccordoONorma inizio fine : Data) : Bool :=
  Data.le dataAccordoONorma ⟨2024, 11, 18⟩ &&
  match c with
  | .accordoDiscrezionale | .opzioneRetroattiva =>
      Data.le ⟨2024, 1, 1⟩ inizio && Data.lt inizio ⟨2026, 1, 1⟩ && Data.le fine ⟨2027, 6, 30⟩
  | .nuovaImpostaSocieta =>
      Data.le ⟨2025, 1, 1⟩ inizio && Data.lt inizio ⟨2027, 1, 1⟩ && Data.le fine ⟨2028, 6, 30⟩

/-- @fonte tu_imposte_redditi 354 5
For the art. 329 total, the uses of a) DTAs on discretionary agreements made
or changed after 30.11.2021, b) DTAs from retroactive elections made after
30.11.2021, c) DTAs/DTLs from basis set by a new CIT after 30.11.2021 and
before the transition year, are not counted (save c. 6).
@fonte tu_imposte_redditi 354 7
Cap: 20 % of the DTAs originally booked per category, recomputed at the
lower of 15 % and the domestic rate.
@fonte tu_imposte_redditi 354 8
Increases from changes after 18.11.2024 count only up to the cap without the
change. Returns the counted use. -/
def utilizzoDtaRilevante (c : CategoriaDtaTransitoria) (dataAccordoONorma inizio fine : Data)
    (utilizzo dtaOriginariaRicalcolata : Euro) (dtaSenzaModifichePost18_11_2024 : Option Euro) : Euro :=
  if Data.le dataAccordoONorma ⟨2021, 11, 30⟩ then utilizzo
  else if utilizzoDtaAmmesso c dataAccordoONorma inizio fine then
    min utilizzo (pct (dtaSenzaModifichePost18_11_2024.getD dtaOriginariaRicalcolata) 20 100)
  else 0

/-- @fonte tu_imposte_redditi 354 9
Assets transferred between entities after 30.11.2021 and before the
transition year keep the transferor's carrying value at transfer, adjusted
for depreciation, impairment, revaluation and capitalization until the day
before the transition (excluding extra fair-value depreciation); later gains
use it, and DTAs/DTLs are recomputed on it. -/
def valoreImmobilizzazioneTrasferita (dataTrasferimento inizioEsercizioTransitorio : Data)
    (valoreTrasferente rettifiche ammortamentiFairValue valoreContabile : Euro) : Euro :=
  if Data.lt ⟨2021, 11, 30⟩ dataTrasferimento && Data.lt dataTrasferimento inizioEsercizioTransitorio then
    valoreTrasferente + rettifiche + ammortamentiFairValue
  else valoreContabile

/-! ## Art. 355 — Transitional SBIE rates -/

/-- @fonte tu_imposte_redditi 355 1
For art. 335 cc. 3–4 the 5 % rate is replaced by the rate in allegato C for
years beginning in the calendar year indicated.
The table is a parameter here; `Allegati.allegatoCSpeseSalariali` and
`Allegati.allegatoCImmobilizzazioni` (AllegatoC.lean) encode the two tables. -/
def aliquotaSostanzaTransitoria (allegatoC : Nat → Option Rapporto) (annoInizio : Nat) : Rapporto :=
  (allegatoC annoInizio).getD ⟨5, 100⟩

/-! ## Art. 356 — Initial phase exclusion -/

/-- @fonte tu_imposte_redditi 356 3
Initial phase of international activity: a) entities in no more than six
countries and b) net tangible assets outside the reference country (the
one with the highest tangible assets in the first in-scope year) not over
50 million euro. -/
def faseInizialeInternazionale (numeroPaesi : Nat) (beniFuoriPaeseRiferimento : Euro) : Bool :=
  numeroPaesi ≤ 6 && beniFuoriPaeseRiferimento ≤ 5000000000

/-- @fonte tu_imposte_redditi 356 4
The five years run from the start of the first in-scope year; for groups in
scope at 29.12.2023: from 31.12.2023 for the IIR (c. 1 a)) and domestic
groups (c. 1 b)), from 31.12.2024 for the UTPR (c. 2). Start date. -/
def inizioQuinquennio (inizioPrimoEsercizioInAmbito : Data) (inAmbitoAl29_12_2023 perUtpr : Bool) : Data :=
  if inAmbitoAl29_12_2023 then (if perUtpr then ⟨2024, 12, 31⟩ else ⟨2023, 12, 31⟩)
  else inizioPrimoEsercizioInAmbito

/-- @fonte tu_imposte_redditi 356 1
The IIR of an Italian UPE (art. 313 c. 2), or of an Italian intermediate
(art. 314 c. 5) when the UPE is excluded, is zero a) in the first five years
of the initial phase of an MNE group, b) in the first five years from the
first in-scope year for a domestic group.
@fonte tu_imposte_redditi 356 2
With a UPE in a third country, the UTPR (art. 321 c. 2) of Italian entities
is zero in the first five years of the initial phase.
@fonte tu_imposte_redditi 318 6
(Not for the QDMTT.) -/
def esclusioneFaseIniziale (fase : Bool) (inizio oggi : Data) : Bool :=
  fase && Data.le inizio oggi && Data.lt oggi ⟨inizio.anno + 5, inizio.mese, inizio.giorno⟩

/-- @fonte tu_imposte_redditi 356 5
The Italian entity designated for art. 351 informs the Agency of the start
date of the initial phase (or of the domestic group's first in-scope year). -/
def obbligoInformativaFaseIniziale (designataArt351 avvaleEsclusione : Bool) : Bool :=
  designataArt351 && avvaleEsclusione

/-! ## Art. 357 — Member-state deferral -/

/-- @fonte tu_imposte_redditi 357 1
If the UPE is in a member state that deferred IIR and UTPR (art. 50 of the
Directive), Italian entities owe Italy's UTPR (art. 321) for years from
31.12.2023.
@fonte tu_imposte_redditi 360 1
Otherwise artt. 319–321 apply from years beginning on or after 31.12.2024. -/
def utprApplicabileDa (upeInStatoMembroDifferimento : Bool) : Data :=
  if upeInStatoMembroDifferimento then ⟨2023, 12, 31⟩ else ⟨2024, 12, 31⟩

/-- @fonte tu_imposte_redditi 357 2
A designated entity in Italy appointed by that UPE files the return (art.
351 c. 5) with information from the entities in the deferring state. -/
def dichiaranteDifferimento (entitaDesignataInItalia : Bool) : Bool := entitaDesignataInItalia

/-- @fonte tu_imposte_redditi 357 3
For art. 321 c. 5, the UTPR percentage of the deferring member state is zero. -/
def paesiUtprConDifferimento (paesi : List PaeseUtpr) (statoDifferimento : Paese) : List PaeseUtpr :=
  paesi.filter (·.paese != statoDifferimento)

/-! ## Art. 359 — Dispute prevention -/

/-- @fonte tu_imposte_redditi 359 1
On request of an in-scope entity, after checking its technical merit, the
Italian authorities open the treaty MAP to resolve interpretation or
application issues and eliminate double taxation.
@fonte tu_imposte_redditi 359 2
Without an applicable treaty clause, they consult the other states on
reciprocity, after the same check. -/
inductive ProceduraP2 | proceduraAmichevoleConvenzione | consultazioneReciprocita | nessuna
  deriving DecidableEq, Repr

def proceduraControversie (richiesta fondataTecnicamente convenzioneConClausola reciprocita : Bool) : ProceduraP2 :=
  if !(richiesta && fondataTecnicamente) then .nessuna
  else if convenzioneConClausola then .proceduraAmichevoleConvenzione
  else if reciprocita then .consultazioneReciprocita else .nessuna

/-! ## Art. 360 — Entry into force -/

/-- @fonte tu_imposte_redditi 360 1
The title applies to years beginning on or after 31.12.2023; artt.
319–321 from years beginning on or after 31.12.2024, save art. 357 c. 1. -/
def titoloP2Applicabile (t : ImpostaP2) (inizioEsercizio : Data) (upeInStatoMembroDifferimento : Bool) : Bool :=
  match t with
  | .suppletiva => Data.le (utprApplicabileDa upeInStatoMembroDifferimento) inizioEsercizio
  | _ => Data.le ⟨2023, 12, 31⟩ inizioEsercizio

end LeanLeggi.Codice.ImposteRedditi.ParteD
