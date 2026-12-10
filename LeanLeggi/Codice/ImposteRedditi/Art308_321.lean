import LeanLeggi.Codice.ImposteRedditi.VocabolarioD
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 308–321
Global minimum tax (Pillar Two): object, scope, excluded entities,
location, IIR (imposta minima integrativa), QDMTT (imposta minima
nazionale), UTPR (imposta minima suppletiva). Art. 308 c. 1 (definitions of
allegato B) is encoded in `AllegatoB.lean`.

@nonnormativo tu_imposte_redditi 309 3 interpretive canon (OECD Commentary and Administrative Guidance), plus delegation to a ministerial decree and to Department directives
@nonnormativo tu_imposte_redditi 309 4 interpretive canon: accounting terms read consistently with accepted accounting standards
@nonnormativo tu_imposte_redditi 318 9 pure delegation to a ministerial decree («disposizioni attuative»)
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteD
open LeanLeggi.Codice

/-! ## Art. 309 — Object -/

/-- @fonte tu_imposte_redditi 309 1
«e' istituita una imposizione integrativa prelevata attraverso» a) the IIR,
due by Italian parent entities for low-taxed group entities; b) the UTPR,
due by Italian entities of an MNE group when the IIR was not (fully) applied
elsewhere; c) the QDMTT for low-taxed entities located in Italy. Who may be
liable: whether an Italian entity of the given role may owe that tax. -/
def possibileDebitore (t : ImpostaP2) (controllanteInItalia impresaInItalia gruppoMultinazionale : Bool) : Bool :=
  match t with
  | .integrativa => controllanteInItalia
  | .suppletiva => impresaInItalia && gruppoMultinazionale
  | .nazionale => impresaInItalia

/-- @fonte tu_imposte_redditi 309 2
«Ogni esercizio costituisce un autonomo periodo di imposta.» The tax period
of these taxes is the fiscal year itself. -/
def periodoImpostaP2 (esercizio : Nat) : Periodo := esercizio

/-! ## Art. 310 — Scope -/

/-- Consolidated revenues of a prior fiscal year and its length in months. -/
structure EsercizioRicavi where
  ricavi : Euro
  mesi : Nat

/-- @fonte tu_imposte_redditi 310 2
For years shorter or longer than twelve months the threshold «e'
determinata in proporzione». -/
def sogliaProporzionale (mesi : Nat) : Euro := euro750Milioni * mesi / 12

/-- @fonte tu_imposte_redditi 310 5
Revenues in another presentation currency are converted at the average
December exchange rate of the immediately preceding year (ECB, or the
country's central bank). `cambio` = euro per unit, as a ratio. -/
def ricaviInEuro (ricaviValuta : Int) (cambioMedioDicembre : Rapporto) : Euro :=
  cambioMedioDicembre.applica ricaviValuta

/-- @fonte tu_imposte_redditi 310 1
The title applies to entities located in Italy of groups with consolidated
revenues (including excluded entities) «pari o superiori a euro 750 milioni …
in almeno due dei quattro esercizi immediatamente precedenti».
`precedenti` lists the (up to) four preceding years, most recent first.
@fonte tu_imposte_redditi 310 4
Revenues already adjusted under art. 340 for mergers and demergers. -/
def gruppoInAmbito (precedenti : List EsercizioRicavi) : Bool :=
  ((precedenti.take 4).filter fun e => e.ricavi ≥ sogliaProporzionale e.mesi).length ≥ 2

/-- @fonte tu_imposte_redditi 310 3
A newly formed group with no earlier consolidated accounts applies the
title «a partire dal terzo esercizio se raggiunge la soglia … nei due
esercizi precedenti». `n` = index of the year (1 = first); `dueEserciziPrecedenti`
are the two years before it: the threshold must be met in both (not two out
of four as in c. 1). -/
def gruppoNeocostituitoInAmbito (n : Nat) (dueEserciziPrecedenti : List EsercizioRicavi) : Bool :=
  n ≥ 3 && dueEserciziPrecedenti.length == 2 &&
    dueEserciziPrecedenti.all fun e => e.ricavi ≥ sogliaProporzionale e.mesi

theorem neocostituito_serve_soglia_in_entrambi :
    gruppoNeocostituitoInAmbito 3 [⟨euro750Milioni, 12⟩, ⟨0, 12⟩] = false := by decide

theorem ambito_due_su_quattro :
    gruppoInAmbito [⟨euro750Milioni, 12⟩, ⟨0, 12⟩, ⟨euro750Milioni, 12⟩, ⟨0, 12⟩] = true := by decide
theorem ambito_esercizio_breve : gruppoInAmbito [⟨euro750Milioni / 2, 6⟩, ⟨euro750Milioni, 12⟩] = true := by decide

/-! ## Art. 311 — Excluded entities -/

/-- Kinds of entity under c. 1 a). -/
inductive TipoEntitaEsclusa
  | statale | organizzazioneInternazionale | senzaScopoDiLucro | fondoPensione
  /-- 5) investment fund or real-estate vehicle that is the UPE -/
  | fondoOVeicoloImmobiliareCapogruppo
  deriving DecidableEq, Repr

/-- Facts on an entity for art. 311. -/
structure FattiEsclusione where
  tipoA : Option TipoEntitaEsclusa
  /-- value held (percent, after look-through via excluded entities other than
  pension services entities) by c. 1 a) entities -/
  quotaDetenutaDaEntitaAPct : Nat
  /-- b) 1): exclusively or almost exclusively holds assets / invests funds for a) entities -/
  detieneAttivitaPerEntitaA : Bool
  /-- b) 2): only ancillary activities to those of a) entities -/
  soloAttivitaAusiliarie : Bool
  /-- c): substantially all income is dividends or gains excluded under art. 323 c. 2 b), c) -/
  redditoSoloDividendiEsclusi : Bool
  /-- c. 3: election under art. 352 c. 1 not to treat b) and c) entities as excluded -/
  sceltaNonEsclusione : Bool

/-- @fonte tu_imposte_redditi 311 1 a
Entities that qualify as state, international organization, non-profit,
pension fund, or investment fund / real-estate vehicle that is a UPE. -/
def esclusaA (f : FattiEsclusione) : Bool := f.tipoA.isSome

/-- @fonte tu_imposte_redditi 311 1 b
≥ 95 % held by a) entities and holding assets for them or ancillary only. -/
def esclusaB (f : FattiEsclusione) : Bool :=
  f.quotaDetenutaDaEntitaAPct ≥ 95 && (f.detieneAttivitaPerEntitaA || f.soloAttivitaAusiliarie)

/-- @fonte tu_imposte_redditi 311 1 c
≥ 85 % held by a) entities and substantially all income excluded dividends
or gains. -/
def esclusaC (f : FattiEsclusione) : Bool :=
  f.quotaDetenutaDaEntitaAPct ≥ 85 && f.redditoSoloDividendiEsclusi

/-- @fonte tu_imposte_redditi 311 3
The filing entity «puo' scegliere … di non considerare come soggetti
esclusi quelli indicati al comma 1, lettere b) e c)». Final test.
@fonte tu_imposte_redditi 311 2
Activities include those via PEs; an excluded entity is excluded «nel suo
complesso, incluse le sue stabili organizzazioni» (so its PEs inherit). -/
def entitaEsclusa (f : FattiEsclusione) : Bool :=
  esclusaA f || (!f.sceltaNonEsclusione && (esclusaB f || esclusaC f))

/-- @fonte tu_imposte_redditi 311 2
A PE of an excluded entity is excluded too. -/
def stabileOrganizzazioneEsclusa (casaMadre : FattiEsclusione) : Bool := entitaEsclusa casaMadre

/-! ## Art. 312 — Location -/

/-- Facts for the location of a non-transparent entity. -/
structure FattiLocalizzazione where
  /-- countries where tax-resident (seat of management, incorporation, similar) -/
  residenzaFiscale : List Paese
  paeseCostituzione : Paese
  /-- treaty in force between the two countries -/
  convenzione : Bool
  /-- treaty tie-breaker result, if any -/
  residenzaConvenzionale : Option Paese
  /-- treaty requires a mutual agreement that was not reached -/
  accordoNonRaggiunto : Bool
  /-- under the treaty resident in both, no relief method applies -/
  nessunMetodoAntiDoppia : Bool
  /-- covered taxes in each country (excluding CFC taxes) -/
  imposteRilevanti : Paese → Euro
  /-- SBIE reduction in each country (art. 335) -/
  riduzioneSostanza : Paese → Euro
  controllanteCapogruppo : Bool

/-- @fonte tu_imposte_redditi 312 5
Dual location without treaty (or treaty failing): the country with more
covered taxes (CFC taxes excluded); if equal or nil, the one with the larger
SBIE reduction; if equal or nil, stateless — but a UPE is located where
incorporated. -/
def localizzazioneDoppia (f : FattiLocalizzazione) (a b : Paese) : Localizzazione :=
  let ia := f.imposteRilevanti a
  let ib := f.imposteRilevanti b
  if ia > ib then some a else if ib > ia then some b
  else
    let sa := f.riduzioneSostanza a
    let sb := f.riduzioneSostanza b
    if sa > sb then some a else if sb > sa then some b
    else if f.controllanteCapogruppo then some f.paeseCostituzione else none

/-- @fonte tu_imposte_redditi 312 1
An entity other than a transparent one is located where tax-resident; if
nowhere, where incorporated.
@fonte tu_imposte_redditi 312 4
If located in two countries with a treaty, where resident under it; if a
mutual agreement is needed and not reached, or no relief method applies,
c. 5. -/
def localizzazioneEntita (f : FattiLocalizzazione) : Localizzazione :=
  match f.residenzaFiscale with
  | [] => some f.paeseCostituzione
  | [p] => some p
  | a :: b :: _ =>
    if f.convenzione && !f.accordoNonRaggiunto && !f.nessunMetodoAntiDoppia then
      match f.residenzaConvenzionale with
      | some p => some p
      | none => localizzazioneDoppia f a b
    else localizzazioneDoppia f a b

/-- @fonte tu_imposte_redditi 312 2
A transparent entity is stateless unless it is a UPE (located where
incorporated) or subject to an IIR (located where subject); Italian
transparent parent entities are located in Italy. -/
def localizzazioneTrasparente (controllanteCapogruppo controllanteItaliana : Bool) (paeseCostituzione : Paese)
    (paeseIIR : Option Paese) : Localizzazione :=
  if controllanteItaliana then some .italia
  else if controllanteCapogruppo then some paeseCostituzione
  else paeseIIR

/-- Kinds of PE, allegato B n. 53 a)–d) (cited by artt. 312 c. 3 and 325 as
«numero 52»; the definition is `AllegatoB.tipoStabileOrganizzazione`). -/
inductive TipoStabileOrganizzazione
  | convenzionale (paese : Paese)        -- a) recognized and taxed under a treaty
  | presenzaCommerciale (paese : Paese)  -- b) taxed on net income by presence
  | senzaImposta (paese : Paese)         -- c) located where it is
  | esente                               -- d) stateless
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 312 3
Location of a PE by its kind. -/
def localizzazioneStabileOrganizzazione : TipoStabileOrganizzazione → Localizzazione
  | .convenzionale p => some p
  | .presenzaCommerciale p => some p
  | .senzaImposta p => some p
  | .esente => none

/-- @fonte tu_imposte_redditi 312 6
A parent entity located by cc. 4–5 in a country without a QIIR is located
in the other country if that one applies a QIIR that can apply under the
treaty. -/
def localizzazioneControllante (risultato altro : Paese) (risultatoApplicaIIR altroApplicaIIRConvenzione : Bool) : Paese :=
  if !risultatoApplicaIIR && altroApplicaIIRConvenzione then altro else risultato

/-- @fonte tu_imposte_redditi 312 7
On a change of location during the year the entity is located where it was
at the start of the year. -/
def localizzazioneEsercizio (localizzazioneAlGiorno : Nat → Localizzazione) : Localizzazione :=
  localizzazioneAlGiorno 0

/-! ## Artt. 313–315 — IIR -/

/-- Role of an Italian parent entity. -/
inductive RuoloControllante
  | capogruppo
  /-- intermediate held by a UPE in a third country -/
  | intermediaCapogruppoEstera
  /-- intermediate held by a UPE that is an excluded entity -/
  | intermediaCapogruppoEsclusa
  | parzialmentePosseduta
  deriving DecidableEq, Repr

/-- Facts that switch off the IIR for intermediates and POPEs. -/
structure PrecedenzaIIR where
  /-- 314 c. 3 a): UPE subject to a QIIR -/
  capogruppoSoggettaQIIR : Bool
  /-- 314 c. 3 b) and c. 6: another intermediate with a controlling interest is subject to an IIR/QIIR -/
  altraIntermediaControllanteSoggetta : Bool
  /-- 315 c. 3: another POPE, subject to an IIR/QIIR, holds 100 % of this POPE -/
  altraPopeTotalitariaSoggetta : Bool

/-- @fonte tu_imposte_redditi 314 3
cc. 1–2 do not apply if a) the UPE is subject to a QIIR or b) another
intermediate with a controlling interest is subject to an IIR/QIIR.
@fonte tu_imposte_redditi 314 6
cc. 4–5 do not apply if another intermediate subject to an IIR/QIIR holds a
controlling interest.
@fonte tu_imposte_redditi 315 3
cc. 1–2 do not apply if another POPE subject to an IIR/QIIR holds all of
it. -/
def iirApplicabile (r : RuoloControllante) (p : PrecedenzaIIR) : Bool :=
  match r with
  | .capogruppo => true
  | .intermediaCapogruppoEstera => !p.capogruppoSoggettaQIIR && !p.altraIntermediaControllanteSoggetta
  | .intermediaCapogruppoEsclusa => !p.altraIntermediaControllanteSoggetta
  | .parzialmentePosseduta => !p.altraPopeTotalitariaSoggetta

/-- A low-taxed constituent entity held by the parent during the year. -/
structure ImpresaBassaImposizione where
  localizzazione : Localizzazione
  /-- imposizione integrativa of art. 334 relating to the entity -/
  imposizioneIntegrativa : Euro
  /-- quota di attribuzione to the parent (art. 316 c. 2) -/
  quota : Rapporto
  /-- held at any time of the year -/
  detenuta : Bool

/-- @fonte tu_imposte_redditi 313 1
@fonte tu_imposte_redditi 314 1
@fonte tu_imposte_redditi 314 4
@fonte tu_imposte_redditi 315 1
An Italian parent (UPE; intermediate held by a foreign or excluded UPE;
POPE) that held at any time interests in low-taxed entities located in
another country or stateless «deve versare l'imposta minima integrativa in
misura pari all'importo di imposizione integrativa a essa attribuita». -/
def iirImpreseEstere (r : RuoloControllante) (p : PrecedenzaIIR) (imprese : List ImpresaBassaImposizione) : Euro :=
  if iirApplicabile r p then
    ((imprese.filter fun i => i.detenuta && i.localizzazione != some .italia).map fun i =>
      i.quota.applica i.imposizioneIntegrativa).foldl (· + ·) 0
  else 0

/-- @fonte tu_imposte_redditi 313 2
@fonte tu_imposte_redditi 314 2
@fonte tu_imposte_redditi 314 5
@fonte tu_imposte_redditi 315 2
@fonte tu_imposte_redditi 316 4
A parent that is itself low-taxed pays its own whole top-up (316 c. 4 a))
plus the attributed top-up of the Italian low-taxed entities held at any
time (316 c. 4 b)). -/
def iirImpreseItaliane (r : RuoloControllante) (p : PrecedenzaIIR) (bassaImposizioneSe : Bool)
    (imposizioneIntegrativaPropria : Euro) (imprese : List ImpresaBassaImposizione) : Euro :=
  if iirApplicabile r p && bassaImposizioneSe then
    imposizioneIntegrativaPropria +
      ((imprese.filter fun i => i.detenuta && i.localizzazione == some .italia).map fun i =>
        i.quota.applica i.imposizioneIntegrativa).foldl (· + ·) 0
  else 0

/-! ## Art. 316 — Allocation -/

/-- @fonte tu_imposte_redditi 316 2
«La quota di attribuzione … e' pari … al reddito rilevante dell'impresa a
bassa imposizione ridotto dell'importo di tale reddito attribuibile a
partecipazioni detenute da altri soggetti non appartenenti al medesimo
gruppo, diviso per il reddito rilevante». -/
def quotaAttribuzione (redditoRilevante quotaTerzi : Euro) : Rapporto :=
  ⟨redditoRilevante - quotaTerzi, redditoRilevante⟩

/-- @fonte tu_imposte_redditi 316 1
The IIR for a low-taxed entity = top-up (art. 334) × quota di attribuzione. -/
def imposizioneAttribuita (imposizioneIntegrativa redditoRilevante quotaTerzi : Euro) : Euro :=
  (quotaAttribuzione redditoRilevante quotaTerzi).applica imposizioneIntegrativa

/-- @fonte tu_imposte_redditi 316 3
Income attributable to outside owners = what would be attributed to them in
a hypothetical consolidated statement where net income equals qualifying
income, all items are consolidated line by line, all income is from
third-party transactions and every interest not held by the parent is held
outside the group: i.e. income × share not held by the parent.
@parziale reduces the hypothetical consolidation to ordinary proportional ownership (no special classes of shares) -/
def quotaTerziIpotetica (redditoRilevante : Euro) (partecipazioneControllante : Rapporto) : Euro :=
  redditoRilevante - partecipazioneControllante.applica redditoRilevante

theorem attribuzione_80pct :
    imposizioneAttribuita 1000 5000 (quotaTerziIpotetica 5000 ⟨80, 100⟩) = 800 := by decide

/-! ## Art. 317 — Offset -/

/-- @fonte tu_imposte_redditi 317 1
@fonte tu_imposte_redditi 317 2
If the Italian parent holds the low-taxed entity through an intermediate
(c. 1) or a POPE (c. 2) subject to an IIR/QIIR for it, its attributed top-up
«e' ridotta in misura pari alla porzione … attribuita» to that entity. -/
def iirAlNettoScomputo (attribuitaControllante attribuitaTramite : Euro) (tramiteSoggettoIIR : Bool) : Euro :=
  if tramiteSoggettoIIR then max 0 (attribuitaControllante - attribuitaTramite) else attribuitaControllante

/-! ## Art. 318 — QDMTT -/

/-- Inputs for the QDMTT on the Italian entities (all of them, regardless of
ownership: c. 1). -/
structure DatiQdmtt where
  /-- ETR of the Italian entities, JVs (and JV subsidiaries, c. 8-bis) and
  Italian stateless transparent entities -/
  imposteRilevantiRettificate : Euro
  redditoRilevanteNetto : Euro
  /-- excess profit of the country (art. 334) -/
  profittoEccedente : Euro
  /-- additional top-up (art. 336) -/
  imposizioneAddizionale : Euro

/-- @fonte tu_imposte_redditi 318 1
If the ETR is below the minimum rate, a QDMTT is due «pari al prodotto tra il
profitto eccedente del Paese e l'aliquota di imposizione integrativa,
maggiorato dell'imposizione integrativa addizionale» (c. 1 c)); computed
regardless of ownership; foreign covered taxes of owners and main entities
under art. 331 cc. 1, 3–6 are ignored (c. 1 b)), so the inputs are the
Italian-only values (c. 1 a)). -/
def impostaMinimaNazionale (d : DatiQdmtt) : Euro :=
  let r := d.redditoRilevanteNetto
  let base :=
    if r > 0 && 100 * d.imposteRilevantiRettificate < 15 * r then
      -- (15 % − ETR) × excess profit = (15 r − 100 i) × E / (100 r)
      (15 * r - 100 * d.imposteRilevantiRettificate) * d.profittoEccedente / (100 * r)
    else 0
  max 0 base + d.imposizioneAddizionale

theorem qdmtt_10pct : impostaMinimaNazionale ⟨100, 1000, 800, 0⟩ = 40 := by decide

/-- Accounting standard used for the QDMTT. -/
inductive BaseContabileQdmtt
  /-- local statutory accounts (or audited accounts under those standards) -/
  | bilancioLocale
  /-- standards of the UPE's consolidated accounts (art. 322 c. 1 or c. 2) -/
  | principiConsolidato
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 318 2
Computed on the local accounts drawn under the standards adopted under
Italian tax or company law, or audited accounts under those standards.
@fonte tu_imposte_redditi 318 3
If an entity does not meet c. 2, or has a fiscal year different from the
consolidated one, the consolidated standards are used. -/
def baseContabileQdmtt (tutteConformiC2 stessoEsercizioConsolidato : Bool) : BaseContabileQdmtt :=
  if tutteConformiC2 && stessoEsercizioConsolidato then .bilancioLocale else .principiConsolidato

/-- Currency of the QDMTT computation. -/
inductive ValutaQdmtt | euro | valutaPresentazioneConsolidato
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 318 4
In the c. 2 case: in euro if all Italian entities use the euro as functional
currency; otherwise a five-year election between the consolidated
presentation currency and the euro.
@fonte tu_imposte_redditi 318 5
In the c. 3 case: the consolidated presentation currency. -/
def valutaQdmtt (b : BaseContabileQdmtt) (tutteInEuro : Bool) (opzioneQuinquennale : Option ValutaQdmtt) : ValutaQdmtt :=
  match b with
  | .principiConsolidato => .valutaPresentazioneConsolidato
  | .bilancioLocale => if tutteInEuro then .euro else opzioneQuinquennale.getD .euro

/-- @fonte tu_imposte_redditi 318 6
«non si applicano le esclusioni previste nell'articolo 356». -/
def esclusioneFaseInizialeQdmtt (_esclusioneArt356 : Bool) : Bool := false

/-- @fonte tu_imposte_redditi 318 7
Group entities (other than investment entities), JVs and Italian stateless
transparent entities are jointly and severally liable; the group names the
one responsible and the split of the burden. -/
def solidaleQdmtt (entitaDiInvestimento : Bool) : Bool := !entitaDiInvestimento

/-- @fonte tu_imposte_redditi 318 8
@fonte tu_imposte_redditi 319 3
@fonte tu_imposte_redditi 320 4
Recharges of the QDMTT / UTPR between entities «non assumono rilevanza
fiscale»: taxable/deductible amount of a recharge. -/
def rilevanzaRiaddebito (_somma : Euro) : Euro := 0

/-- @fonte tu_imposte_redditi 318 8-bis
The JV provisions apply also to JV subsidiaries located in Italy. -/
def inPerimetroQdmtt (impresaGruppo jv jvSussidiaria trasparenteApolideItaliana : Bool) : Bool :=
  impresaGruppo || jv || jvSussidiaria || trasparenteApolideItaliana

/-! ## Artt. 319–321 — UTPR -/

/-- @fonte tu_imposte_redditi 319 1
If the UPE is in a third country without a QIIR, or is excluded, the
Italian entities (not investment entities) are jointly liable for the UTPR
allocated to Italy under art. 321.
@fonte tu_imposte_redditi 320 1
Same if the UPE is in a low-taxed third country,
@fonte tu_imposte_redditi 320 2
unless the UPE is subject to a QIIR for itself and its low-taxed entities
in its country. -/
def utprApplicabile (capogruppoInPaeseTerzoSenzaQIIR capogruppoEsclusa capogruppoInPaeseTerzoBassaImposizione
    capogruppoSoggettaQIIRPerSe : Bool) : Bool :=
  capogruppoInPaeseTerzoSenzaQIIR || capogruppoEsclusa
  || (capogruppoInPaeseTerzoBassaImposizione && !capogruppoSoggettaQIIRPerSe)

/-- @fonte tu_imposte_redditi 319 2
@fonte tu_imposte_redditi 320 3
The group designates the Italian entity that pays the UTPR and may split
the burden; all non-investment Italian entities remain jointly liable. -/
def solidaleUtpr (entitaDiInvestimento : Bool) : Bool := !entitaDiInvestimento

/-- A low-taxed entity for the UTPR total (art. 321 cc. 2–4). -/
structure ImpresaUtpr where
  imposizioneIntegrativa : Euro
  /-- all UPE interests held through parents applying a QIIR for it (c. 3) -/
  tutteTramiteQIIR : Bool
  /-- top-up due by a parent applying a QIIR for it (c. 4) -/
  iirEquivalenteDovuta : Euro

/-- @fonte tu_imposte_redditi 321 2
@fonte tu_imposte_redditi 321 3
@fonte tu_imposte_redditi 321 4
Total UTPR = sum of the art. 334 top-ups, each zero if all interests are held
through QIIR parents, otherwise reduced by the top-up due under a QIIR. -/
def utprComplessiva (imprese : List ImpresaUtpr) : Euro :=
  (imprese.map fun i => if i.tutteTramiteQIIR then 0 else max 0 (i.imposizioneIntegrativa - i.iirEquivalenteDovuta)).foldl (· + ·) 0

/-- A country with a qualified UTPR. -/
structure PaeseUtpr where
  paese : Paese
  /-- FTE employees incl. contractors ordinarily in the operations (c. 6 a)), with PE
  attribution (b)), excluding investment and transparent entities (e), f)) -/
  dipendenti : Int
  /-- net book value of tangible assets excluding cash, intangibles, financial
  assets (c. 6 c), d)), same exclusions -/
  beniTangibili : Euro
  /-- c. 7: the UTPR of a prior year has not fully generated a cash tax -/
  precedenteNonEsigibile : Bool

/-- @fonte tu_imposte_redditi 321 5
Italy's share = 50 % × (Italian employees / employees in UTPR countries +
Italian tangible assets / tangible assets in UTPR countries).
@fonte tu_imposte_redditi 321 7
A country whose prior-year UTPR did not fully generate a cash tax gets 0 and
its employees and assets are excluded,
@fonte tu_imposte_redditi 321 8
unless that would make every country's share zero (then c. 5 applies as
is). Returns the share as a ratio. -/
def percentualeUtpr (paesi : List PaeseUtpr) (p : Paese) : Rapporto :=
  let tutteZero := paesi.all (·.precedenteNonEsigibile)
  let considerati := if tutteZero then paesi else paesi.filter (!·.precedenteNonEsigibile)
  let escluso := !tutteZero && (paesi.any fun x => x.paese == p && x.precedenteNonEsigibile)
  let dTot := (considerati.map (·.dipendenti)).foldl (· + ·) 0
  let bTot := (considerati.map (·.beniTangibili)).foldl (· + ·) 0
  let dP := ((considerati.filter (·.paese == p)).map (·.dipendenti)).foldl (· + ·) 0
  let bP := ((considerati.filter (·.paese == p)).map (·.beniTangibili)).foldl (· + ·) 0
  if escluso || dTot = 0 || bTot = 0 then ⟨0, 1⟩
  else ⟨dP * bTot + bP * dTot, 2 * dTot * bTot⟩

/-- @fonte tu_imposte_redditi 321 6
For c. 5: employees are FTEs on an annual basis, including contractors
ordinarily in the operations; PE employees and assets go to the PE and not
to the main entity's country; tangible assets exclude cash, intangibles and
financial assets; investment entities are ignored; transparent entities
count only via a PE or, lacking one, the entities of their country of
incorporation. Whether an item counts for the given country. -/
def elementoComputabile (entitaDiInvestimento trasparente attribuitoASOoPaeseCostituzione
    attribuitoAStabileOrganizzazione contoCasaMadre liquiditaOImmaterialeOFinanziario : Bool) : Bool :=
  !entitaDiInvestimento && (!trasparente || attribuitoASOoPaeseCostituzione)
  && !(attribuitoAStabileOrganizzazione && contoCasaMadre) && !liquiditaOImmaterialeOFinanziario

/-- @fonte tu_imposte_redditi 321 1
Italy's UTPR = total UTPR × Italy's percentage. -/
def utprItalia (imprese : List ImpresaUtpr) (paesi : List PaeseUtpr) : Euro :=
  (percentualeUtpr paesi .italia).applica (utprComplessiva imprese)

theorem utpr_meta :
    (percentualeUtpr [⟨.italia, 10, 100, false⟩, ⟨.estero 1, 10, 100, false⟩] .italia).applica 1000 = 500 := by decide

/-- @fonte tu_imposte_redditi 321 9
Election: for years of at most twelve months beginning by 31.12.2025 and
ending before 31.12.2026, the UTPR for the UPE's country is zero if that
country's nominal CIT rate is at least 20 %.
@fonte tu_imposte_redditi 321 9-bis
For groups with years of at most 53 weeks, also for years longer than
twelve months beginning by 31.12.2025 and ending by 3.1.2027. -/
def utprPaeseCapogruppoAzzerata (opzione : Bool) (inizio fine : Data) (mesiOltreDodici esercizio53Settimane : Bool)
    (aliquotaNominalePct : Nat) : Bool :=
  opzione && aliquotaNominalePct ≥ 20 && Data.le inizio ⟨2025, 12, 31⟩ &&
    (if !mesiOltreDodici then Data.lt fine ⟨2026, 12, 31⟩
     else esercizio53Settimane && Data.le fine ⟨2027, 1, 3⟩)

end LeanLeggi.Codice.ImposteRedditi.ParteD
