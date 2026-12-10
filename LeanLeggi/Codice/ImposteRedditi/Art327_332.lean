import LeanLeggi.Codice.ImposteRedditi.Art322_326
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 327–332
Pillar Two: covered taxes, adjusted covered taxes, deferred taxes, GloBE
loss election, allocation of covered taxes, post-filing adjustments.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteD
open LeanLeggi.Codice

/-! ## Art. 327 — Covered taxes -/

/-- Kinds of tax recorded by an entity. -/
inductive TipoImposta
  | redditoContabilizzata    -- c. 1 a)
  | utileDistribuito         -- c. 1 b)
  | sostitutivaDiA           -- c. 1 c)
  | patrimonioEUtili         -- c. 1 d)
  | iir                      -- c. 2 a)
  | qdmtt                    -- c. 2 b)
  | utpr                     -- c. 2 c)
  | accreditabileNonRilevante -- c. 2 d)
  | assicurazioneAssicurati  -- c. 2 e)
  | altra
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 327 1
Covered taxes: a) income taxes in the accounts (also on income of another
entity attributed by an interest), b) distribution taxes, c) taxes in lieu
of a), d) taxes on retained earnings and equity.
@fonte tu_imposte_redditi 327 2
Excluded: a) IIR, b) QDMTT, c) UTPR (and equivalents), d) non-qualifying
refundable imputation tax, e) insurers' taxes on policyholder returns. -/
def impostaRilevante : TipoImposta → Bool
  | .redditoContabilizzata | .utileDistribuito | .sostitutivaDiA | .patrimonioEUtili => true
  | _ => false

/-- @fonte tu_imposte_redditi 327 3
Taxes on local tangible-asset gains under the art. 323 c. 9 election, in the
election year, do not count. -/
def impostaRilevanteImmobili (opzione323c9 annoOpzione : Bool) : Bool := !(opzione323c9 && annoOpzione)

/-! ## Art. 328 — Adjusted covered taxes -/

/-- c. 2 increases. -/
structure Aumenti328 where
  impostePrimaDelleImposte : Euro          -- a)
  anticipatePerditaUtilizzate : Euro       -- b) art. 330 c. 2
  pagateTrattamentoIncerto : Euro          -- c)
  creditoRimborsabileQualificatoRidotto : Euro -- d)

/-- c. 3 decreases. -/
structure Diminuzioni328 where
  correntiSuRedditiEsclusi : Euro          -- a)
  creditiNonQualificati : Euro             -- b)
  rimborsiNonContabilizzati : Euro         -- c)
  creditoNonNegoziabileUtilizzatoOCeduto : Euro -- d)
  creditoNonNegoziabileTitolareSuccessivo : Euro -- e) (already proportioned)
  utileCessioneCreditoNonNegoziabile : Euro -- f)
  trattamentoIncerto : Euro                -- g)
  nonDovuteEntroTreAnni : Euro             -- h)

/-- @fonte tu_imposte_redditi 328 2
Sum of the increases a)–d). -/
def totaleAumenti (a : Aumenti328) : Euro :=
  a.impostePrimaDelleImposte + a.anticipatePerditaUtilizzate + a.pagateTrattamentoIncerto
  + a.creditoRimborsabileQualificatoRidotto

/-- @fonte tu_imposte_redditi 328 3
Sum of the decreases a)–h); a loss of a later holder on a resale of a
non-marketable credit affects only the qualifying income (f) second period).
@fonte tu_imposte_redditi 328 4
With the art. 323 c. 13 election, decrease a) does not apply to the taxes
on the items elected. -/
def totaleDiminuzioni (d : Diminuzioni328) (opzione323c13 : Bool) (imposteSuElementiOpzione : Euro) : Euro :=
  (d.correntiSuRedditiEsclusi - (if opzione323c13 then imposteSuElementiOpzione else 0))
  + d.creditiNonQualificati + d.rimborsiNonContabilizzati + d.creditoNonNegoziabileUtilizzatoOCeduto
  + d.creditoNonNegoziabileTitolareSuccessivo + max 0 d.utileCessioneCreditoNonNegoziabile
  + d.trattamentoIncerto + d.nonDovuteEntroTreAnni

/-- @fonte tu_imposte_redditi 328 1
Adjusted covered taxes = current covered taxes in the accounts ± a) net
cc. 2–3 adjustments, b) total deferred tax adjustment (art. 329), c) covered
taxes booked in equity/OCI on items included in the income and taxed
locally.
@fonte tu_imposte_redditi 328 4
«In nessun caso le imposte rilevanti possono essere considerate piu' di una
volta» (inputs must not overlap). -/
def imposteRilevantiRettificate (correnti : Euro) (a : Aumenti328) (d : Diminuzioni328)
    (opzione323c13 : Bool) (imposteOpzione differite329 impostePatrimonioNetto : Euro) : Euro :=
  correnti + totaleAumenti a - totaleDiminuzioni d opzione323c13 imposteOpzione + differite329 + impostePatrimonioNetto

/-- @fonte tu_imposte_redditi 328 5
With no net qualifying income in a country and negative adjusted taxes below
the expected ones (net loss × 15 %), the absolute difference is an additional
top-up for the year (allocated under art. 336 c. 3), unless
@fonte tu_imposte_redditi 328 6
the filing entity elects to carry it forward as excess negative tax
(then no additional top-up that year). Returns (additional top-up, carry-forward).
«non vi e' un reddito netto rilevante» also covers a nil net result
(`perditaNetta = 0`): the expected taxes are then zero. -/
def imposizioneAddizionale328 (perditaNetta imposteRettificate : Euro) (opzioneRiporto : Bool) : Euro × Euro :=
  let attese := -(pct perditaNetta 15 100)
  if perditaNetta ≥ 0 && imposteRettificate < 0 && imposteRettificate < attese then
    let diff := attese - imposteRettificate
    if opzioneRiporto then (0, diff) else (diff, 0)
  else (0, 0)

theorem addizionale_perdita : imposizioneAddizionale328 1000 (-200) false = (50, 0) := by decide
theorem addizionale_reddito_nullo : imposizioneAddizionale328 0 (-30) false = (30, 0) := by decide

/-- @fonte tu_imposte_redditi 328 7
The election is annual, per country (art. 352 c. 2); the excess must be used
until exhausted to reduce later positive adjusted taxes of that country.
@fonte tu_imposte_redditi 328 8
It stays with the selling group on disposal of entities, and is used again
if the group later re-enters the country. Returns (adjusted taxes after use,
residual excess). -/
def usoEccedenzaNegativa (imposteRettificate eccedenza : Euro) (gruppoPresenteNelPaese : Bool) : Euro × Euro :=
  if gruppoPresenteNelPaese && imposteRettificate > 0 then
    let u := min imposteRettificate eccedenza
    (imposteRettificate - u, eccedenza - u)
  else (imposteRettificate, eccedenza)

/-! ## Art. 329 — Deferred taxes -/

/-- @fonte tu_imposte_redditi 329 1 a
«accantonamenti disconosciuti»: deferred tax changes on uncertain tax
positions and on distributions from group entities. -/
def accantonamentoDisconosciuto (trattamentoIncerto distribuzioneGruppo : Bool) : Bool :=
  trattamentoIncerto || distribuzioneGruppo

/-- @fonte tu_imposte_redditi 329 1 b
«accantonamenti irrilevanti»: DTL increases not expected to be paid in time,
which the filer elects (art. 352 c. 2) to exclude. -/
def accantonamentoIrrilevante (incrementoDTL nonAttesoInTermine opzione : Bool) : Bool :=
  incrementoDTL && nonAttesoInTermine && opzione

/-- Categories of c. 1 d) (recapture exceptions). -/
inductive EccezioneRecupero
  | ammortamentiBeniTangibili | concessioniPubbliche | ricercaESviluppo | dismissioneERipristino
  | fairValueNonRealizzato | conversioneValuta | riserveTecnicheAssicurative
  | plusvalenzeReinvestite | modifichePrincipiSuiPrecedenti
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 329 1 d
Recapture exception categories 1)–9); 5) only if the art. 323 c. 7
election was not made. -/
def eccezioneRecupero (e : EccezioneRecupero) (opzione323c7 : Bool) : Bool :=
  match e with
  | .fairValueNonRealizzato => !opzione323c7
  | _ => true

/-- @fonte tu_imposte_redditi 329 1 c
«recupero delle imposte differite»: DTLs booked in the fifth preceding year,
on differences not yet reversed and not paid, not in an exception category. -/
def dtlDaRecuperare (annoContabilizzazione y : Nat) (nonRiversata nonPagata : Bool)
    (categoria : Option EccezioneRecupero) (opzione323c7 : Bool) : Bool :=
  annoContabilizzazione + 5 == y && nonRiversata && nonPagata &&
    match categoria with
    | none => true
    | some e => !eccezioneRecupero e opzione323c7

/-- @fonte tu_imposte_redditi 329 2
If the nominal rate used is at most the minimum rate, the net deferred tax
change is taken as booked; if higher, recomputed at the minimum rate; then
adjusted by cc. 3–6. Rates as percent ratios. -/
def differiteRicalcolate (variazioneNetta : Euro) (aliquotaNominale : Rapporto) : Euro :=
  if Rapporto.lt aliquotaMinimaP2 aliquotaNominale then
    -- variazioneNetta × 15 % / aliquotaNominale
    if aliquotaNominale.num = 0 then 0
    else variazioneNetta * 15 * aliquotaNominale.den / (100 * aliquotaNominale.num)
  else variazioneNetta

/-- @fonte tu_imposte_redditi 329 3
Increase by a) amounts paid on disallowed and unclaimed accruals and b)
recaptured DTLs paid in the year.
@fonte tu_imposte_redditi 329 4
Decrease by the DTA on a loss that would have been booked if recognition
criteria had been met.
@fonte tu_imposte_redditi 329 6
A DTA booked below the minimum rate and attributable to a GloBE loss may be
recomputed at the minimum rate, reducing the total accordingly. -/
def totaleDifferite329 (base pagatiDisconosciutiIrrilevanti recuperoPagato dtaPerditaNonIscritta
    incrementoDtaRicalcolata : Euro) : Euro :=
  base + pagatiDisconosciutiIrrilevanti + recuperoPagato - dtaPerditaNonIscritta - incrementoDtaRicalcolata

/-- Items excluded from the total under c. 5. -/
structure EsclusioniDifferite where
  suRedditiEsclusiCapoIII : Euro   -- a)
  disconosciutiEIrrilevanti : Euro  -- b)
  iscrizioniCancellazioniDTA : Euro -- c)
  cambioAliquota : Euro             -- d)
  creditiImposta : Euro             -- e)

/-- @fonte tu_imposte_redditi 329 5
The total does not include a)–e): returns the base net change after
removing them. -/
def baseDifferite (variazioneNettaContabile : Euro) (e : EsclusioniDifferite) : Euro :=
  variazioneNettaContabile - e.suRedditiEsclusiCapoIII - e.disconosciutiEIrrilevanti
  - e.iscrizioniCancellazioniDTA - e.cambioAliquota - e.creditiImposta

/-- @fonte tu_imposte_redditi 329 7
A recapture «comporta una riduzione di pari importo delle imposte rilevanti
relative al quinto esercizio a esso anteriore», with recomputation under
art. 336 c. 1. Returns the year to recompute and the new covered taxes. -/
def recuperoDifferite (y : Nat) (imposteQuintoAnterioreEsercizio recupero : Euro) : Nat × Euro :=
  (y - 5, imposteQuintoAnterioreEsercizio - recupero)

/-! ## Art. 330 — GloBE loss election -/

/-- @fonte tu_imposte_redditi 330 1
Alternative to art. 329: a deemed DTA = net GloBE loss × minimum rate for
each loss year; not allowed where an art. 347 distribution regime applies.
@fonte tu_imposte_redditi 330 5
Only in the first art. 351 return including the country.
@fonte tu_imposte_redditi 330 6
For a flow-through UPE, the loss is net of the art. 345 c. 3 reduction. -/
def opzionePerditaAmmessa (regimeArt347 primaComunicazione : Bool) : Bool :=
  !regimeArt347 && primaComunicazione

/-- @fonte tu_imposte_redditi 330 2
The DTA is carried forward
@fonte tu_imposte_redditi 330 3
and each year reduced, up to its balance, by net qualifying income × 15 %;
the reduction increases adjusted covered taxes.
@fonte tu_imposte_redditi 330 4
On revocation the opening balance becomes zero.
Returns (new balance, increase in adjusted taxes). -/
def passoAnticipataPerdita (saldoIniziale perditaNettaAnno redditoNettoAnno : Euro) (revocata : Bool) : Euro × Euro :=
  if revocata then (0, 0)
  else
    let uso := min saldoIniziale (pct (max 0 redditoNettoAnno) 15 100)
    (saldoIniziale - uso + pct (max 0 perditaNettaAnno) 15 100, uso)

theorem perdita_poi_reddito :
    passoAnticipataPerdita (passoAnticipataPerdita 0 1000 0 false).1 0 400 false = (90, 60) := by decide

/-! ## Art. 331 — Allocation of covered taxes -/

/-- Situation of a covered tax booked by one entity on another's income. -/
inductive AllocazioneImposta
  | stabileOrganizzazione       -- c. 1: to the PE
  | entitaTrasparente           -- c. 2: to the owner, for the income allocated by art. 326 c. 4
  | cfc                         -- c. 3: to the controlled entity
  | ibrida                      -- c. 4: to the hybrid entity
  | distribuzione               -- c. 5: to the distributing entity
  deriving DecidableEq, Repr

/-- Entity to which the covered tax is allocated. -/
inductive Destinatario
  | stabileOrganizzazione | impresaProprietaria | controllataCfc | entitaIbrida | entitaDistributrice
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 331 1
Taxes on a PE's income go to the PE.
@fonte tu_imposte_redditi 331 2
Taxes in a fiscally transparent entity's accounts go to the owner for the
income allocated to it.
@fonte tu_imposte_redditi 331 3
CFC taxes go to the controlled entity.
@fonte tu_imposte_redditi 331 4
Taxes of an owner on a hybrid entity's income go to the hybrid (an entity
opaque where located, transparent in the owner's country).
@fonte tu_imposte_redditi 331 5
Taxes on distributions (and on remunerations of an interest that is equity
in the accounts, and on deemed distributions if equity both locally and in
the owner's accounts) go to the distributing entity. -/
def destinatarioImposta : AllocazioneImposta → Destinatario
  | .stabileOrganizzazione => .stabileOrganizzazione
  | .entitaTrasparente => .impresaProprietaria
  | .cfc => .controllataCfc
  | .ibrida => .entitaIbrida
  | .distribuzione => .entitaDistributrice

/-- Amount allocated to the owner of a fiscally transparent entity (c. 2):
taxes in proportion to the income allocated to it under art. 326 c. 4. -/
def impostaAllocataProprietario (imposteEntita redditoEntita redditoAllocato : Euro) : Euro :=
  if redditoEntita = 0 then 0 else imposteEntita * redditoAllocato / redditoEntita

/-- @fonte tu_imposte_redditi 331 6
CFC and hybrid taxes on passive income are pushed down only up to the
lower of those taxes and (top-up rate of the country computed without them,
art. 334 c. 2) × passive income; the rest stays with the owner. Returns
(pushed down, retained). -/
def allocazioneRedditiPassivi (imposteRedditiPassivi redditiPassivi : Euro) (aliquotaIntegrativaSenza : Rapporto) : Euro × Euro :=
  let tetto := aliquotaIntegrativaSenza.applica redditiPassivi
  let giu := min imposteRedditiPassivi (max 0 tetto)
  (giu, imposteRedditiPassivi - giu)

/-- @fonte tu_imposte_redditi 331 7
For c. 6, Italian IRES due under art. 186 (CFC) on passive income = tax due
× gross passive positive items / total positive items of the CFC. -/
def iresCfcSuPassivi (impostaDovuta passiviLordi componentiPositiveTotali : Euro) : Euro :=
  if componentiPositiveTotali = 0 then 0 else impostaDovuta * passiviLordi / componentiPositiveTotali

/-- @fonte tu_imposte_redditi 331 8
If a PE's income is allocated to the main entity (art. 325 c. 5), the PE
country's taxes on it count for the main entity up to that income × the
highest corporate rate in the main entity's country. -/
def impostePEAllaCasaMadre (impostePaesePE redditoAllocato : Euro) (aliquotaMassimaCasaMadre : Rapporto) : Euro :=
  min impostePaesePE (aliquotaMassimaCasaMadre.applica redditoAllocato)

/-! ## Art. 332 — Post-filing adjustments and rate changes -/

/-- Year in which a change counts. -/
inductive EsercizioRilevanza | corrente | precedente
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 332 1
A net increase in a prior year's covered taxes counts in the year booked.
@fonte tu_imposte_redditi 332 2
A net decrease counts in the prior year (art. 336 c. 1 recomputation), unless
the filer elects (art. 352 c. 2), when the country's decrease is below
1 million euro, to treat it in the current year. -/
def rilevanzaModifica (variazione : Euro) (opzione : Bool) : EsercizioRilevanza :=
  if variazione ≥ 0 then .corrente
  else if opzione && -variazione < 100000000 then .corrente else .precedente

/-- @fonte tu_imposte_redditi 332 3
A deferred tax decrease due to a rate cut below the minimum counts in the
year in which the taxes were booked; on election, not if below 1 million
euro for the country. -/
def rilevanzaRiduzioneAliquota (riduzione : Euro) (opzione : Bool) : EsercizioRilevanza :=
  if opzione && riduzione < 100000000 then .corrente else .precedente

/-- @fonte tu_imposte_redditi 332 4
Deferred taxes booked below the minimum rate, after a later rate increase:
the change (computed at a rate not above the minimum) counts only in the
year paid. -/
def rilevanzaAumentoAliquota (pagataNellEsercizio : Bool) (variazione : Euro) : Euro :=
  if pagataNellEsercizio then variazione else 0

/-- @fonte tu_imposte_redditi 332 5
Over 1 million euro of current taxes not paid within the third year after
year-end: ETR and top-up of that year are recomputed excluding the unpaid
amount. Returns the adjusted covered taxes for that year. -/
def imposteDopoMancatoPagamento (imposteRettificate nonPagate : Euro) (anniTrascorsi : Nat) : Euro :=
  if nonPagate > 100000000 && anniTrascorsi > 3 then imposteRettificate - nonPagate else imposteRettificate

end LeanLeggi.Codice.ImposteRedditi.ParteD
