import LeanLeggi.Codice.Versamenti.Art011_032
/-!
# TU versamenti e riscossione (D.Lgs. 33/2025), artt. 33–47
Ritenute alla fonte: lavoro dipendente e assimilati, sanitari, TFR, AVS/LPP,
lavoro autonomo, provvigioni, condominio, bonifici, tartufi, avviamento e
contributi, Stato, premi e vincite, redditi diversi, pignoramento.

The IRPEF schedule of TU imposte sui redditi art. 11 is taken as a
parameter `irpef : Euro → Euro` (gross tax on annual income) and its first
bracket rate as `aliquotaPrimoScaglione` (percent).

Non-normative commi in this file:

@nonnormativo tu_versamenti 35 3 estimate of the cost of c. 1 (financial coverage)
@nonnormativo tu_versamenti 35 4 estimate of the cost of c. 2 (financial coverage)
@nonnormativo tu_versamenti 35 6 financial coverage of cc. 3-4
-/
namespace LeanLeggi.Codice.Versamenti
open LeanLeggi.Codice

/-! ## Art. 33 — Ritenuta sui redditi di lavoro dipendente -/

/-- Withholding agents of art. 33 c. 1. -/
inductive Sostituto
  | enteSocietaArt82 | societaArt5 | imprenditore | impresaAgricola | professionista
  | curatore | commissarioLiquidatore | condominio
  | amministrazioneStato | organoCostituzionale
  | altro
  deriving DecidableEq, Repr

def sostitutoArt33 (s : Sostituto) : Bool :=
  match s with
  | .amministrazioneStato | .organoCostituzionale | .altro => false
  | _ => true

/-- @fonte tu_versamenti 33 1
The listed agents paying employment income (TU redditi art. 53 cc. 1–12)
withhold «a titolo di acconto … con obbligo di rivalsa»; if the cash paid at
the same time does not cover the withholding on benefits in kind, «il
sostituito e' tenuto a versare al sostituto» the difference.
Returns (withheld from cash, to be paid by the employee). -/
def ritenutaConCapienza (ritenuta pagamentoInDenaro : Euro) : Euro × Euro :=
  let trattenuta := min ritenuta (max 0 pagamentoInDenaro)
  (trattenuta, ritenuta - trattenuta)

/-- @fonte tu_versamenti 33 2
Those who pay contributions on employment abroad (art. 53 c. 11) «devono in
ogni caso operare le relative ritenute». -/
def obbligoRitenutaEstero (adempieContributiLavoroEstero : Bool) : Bool := adempieContributiLavoroEstero

/-- @fonte tu_versamenti 33 3 a
Ordinary pay: IRPEF rates on the pay period's taxable amount, scaling the
annual brackets to the period (`periodiAnno` = pay periods per year) and
the art. 12–13 credits likewise. Family credits (art. 12) only if the
employee declares entitlement, conditions and tax codes (the declaration
lasts for later years). -/
def ritenutaPeriodoPaga (irpef : Euro → Euro) (imponibilePeriodo : Euro) (periodiAnno : Nat)
    (detrazioniLavoroAnnue detrazioniFamiliariAnnue : Euro) (dichiarazioneFamiliari : Bool) : Euro :=
  let p : Int := periodiAnno
  let lorda := irpef (imponibilePeriodo * p) / p
  let detr := (detrazioniLavoroAnnue + (if dichiarazioneFamiliari then detrazioniFamiliariAnnue else 0)) / p
  max 0 (lorda - detr)

/-- @fonte tu_versamenti 33 3 b
Additional monthly payments: IRPEF rates «ragguagliando a mese i
corrispondenti scaglioni annui», no credits. -/
def ritenutaMensilitaAggiuntiva (irpef : Euro → Euro) (importo : Euro) : Euro :=
  irpef (importo * 12) / 12

/-- @fonte tu_versamenti 33 3 c
Arrears of earlier years (TU redditi art. 19 c. 1 b): art. 23 criteria,
taking as net income the total employment income paid by the agent in the
previous two years, i.e. the average rate on half of it; then the credits.
@parziale art. 23 criteria are rendered as the average rate on the yearly average of the biennium -/
def ritenutaArretrati (irpef : Euro → Euro) (arretrati redditoBiennio detrazioni : Euro) : Euro :=
  let media := redditoBiennio / 2
  if media ≤ 0 then 0 else max 0 (arretrati * irpef media / media - detrazioni)

/-- @fonte tu_versamenti 33 3 d
TFR and equivalent indemnities: art. 21 of TU redditi criteria (separate
taxation), taken as parameter. -/
def ritenutaTFR (impostaArt21 : Euro → Euro) (parteImponibile : Euro) : Euro :=
  impostaArt21 parteImponibile

/-- @fonte tu_versamenti 33 3 e
Sums paid to the employee's heirs (not art. 19 c. 1 a): «con l'aliquota
stabilita per il primo scaglione di reddito». -/
def ritenutaEredi (aliquotaPrimoScaglione : Int) (parteImponibile : Euro) : Euro :=
  pct parteImponibile aliquotaPrimoScaglione 100

/-- Facts for the year-end adjustment of art. 33 c. 4. -/
structure Conguaglio where
  ritenuteOperate : Euro
  /-- tax on the year's total, after credits of artt. 12, 13 and 14 for
  charges withheld by the employer -/
  impostaDovuta : Euro
  retribuzioniDisponibili : Euro
  /-- tax paid abroad definitively, per foreign state, and the Italian tax on
  that state's income: (estero, quotaItaliana) -/
  impostePerStato : List (Euro × Euro)

/-- Foreign tax credit in the adjustment: per state, the tax paid abroad up
to the Italian tax on that income («separatamente per ciascuno Stato»). -/
def creditoEstero (c : Conguaglio) : Euro :=
  somma (c.impostePerStato.map fun (e, q) => min e q)

/-- @fonte tu_versamenti 33 4
By 28 February (or at termination) the agent adjusts withholdings on a) and b)
to the year's tax, net of foreign tax credits. If pay is insufficient, the
employee may pay the agent or authorise withholding from later pay periods
with interest «in ragione dello 0,50 per cento mensile»; what remains
unwithheld is notified and paid by the employee «entro il 15 gennaio
dell'anno successivo». Returns (adjustment due (+) or refund (−), withheld
now, residual). -/
def conguaglioFineAnno (c : Conguaglio) : Euro × Euro × Euro :=
  let diff := c.impostaDovuta - creditoEstero c - c.ritenuteOperate
  if diff ≤ 0 then (diff, 0, 0)
  else
    let tratt := min diff (max 0 c.retribuzioniDisponibili)
    (diff, tratt, diff - tratt)

/-- Deferred residual with 0.50% monthly interest for `mesi` months. -/
def residuoDifferito (residuo : Euro) (mesi : Nat) : Euro :=
  residuo + residuo * 50 * (mesi : Int) / 10000

theorem art33_interesse : residuoDifferito 100000 2 = 101000 := by decide

/-- @fonte tu_versamenti 33 5
The employee may ask that income from earlier employments be included,
handing in the certificazione unica «entro il 12 del mese di gennaio» of the
next year; not for pension payers. -/
def includeRedditiPrecedenti (richiesta : Bool) (consegna : Data) (annoPercezione : Nat) (sostitutoPensioni : Bool) : Bool :=
  richiesta && !sostitutoPensioni && Data.leq consegna ⟨annoPercezione + 1, 1, 12⟩

/-! ## Art. 34 — Redditi assimilati -/

/-- @fonte tu_versamenti 34 1
Art. 33 agents paying income assimilated to employment (TU redditi art. 52
c. 1) withhold on account on the taxable part (art. 54), with art. 33 cc.
3–5 applying; on art. 19 c. 1 c) indemnities the withholding is 20%. -/
def ritenutaAssimilati (ritenutaArt33 : Euro) (indennitaArt19c : Bool) (parteImponibile : Euro) : Euro :=
  if indennitaArt19c then pct parteImponibile 20 100 else ritenutaArt33

/-- @fonte tu_versamenti 34 2
On art. 54 c. 1 e) fees: final withholding at the first bracket rate «maggiorata
delle addizionali vigenti». -/
def ritenutaCompensi54e (aliquotaPrimoScaglione addizionali : Int) (parteImponibile : Euro) : Euro :=
  pct parteImponibile (aliquotaPrimoScaglione + addizionali) 100

/-- @fonte tu_versamenti 34 3
On art. 52 c. 1 d) income paid to non-residents: final withholding «nella
misura del 30 per cento». -/
def ritenutaAssimilatiNonResidenti (parteImponibile : Euro) : Euro := pct parteImponibile 30 100

/-- @fonte tu_versamenti 34 4
Supplementary pensions (art. 52 c. 1 m): withholding at the rate of TU
redditi artt. 258 and 259 cc. 1–2 (parameter, percent). -/
def ritenutaPensioniComplementari (aliquotaArt258_259 : Int) (parteImponibile : Euro) : Euro :=
  pct parteImponibile aliquotaArt258_259 100

/-! ## Art. 35 — Prestazioni aggiuntive del personale sanitario -/

/-- @fonte tu_versamenti 35 1
Fees for additional services of the Area Sanità CCNL (art. 89 c. 2) are
subject to a substitute tax «pari al 15 per cento» in place of IRPEF and
regional and municipal surcharges. -/
def sostitutivaSanitari (compenso : Euro) : Euro := pct compenso 15 100

/-- @fonte tu_versamenti 35 2
Same 15% substitute tax for additional services of the Comparto Sanità CCNL
(art. 7 c. 1 d). -/
def sostitutivaComparto (compenso : Euro) : Euro := pct compenso 15 100

/-- @fonte tu_versamenti 35 5
The substitute taxes apply to fees paid «a partire dall'8 giugno 2024»,
applied by the withholding agent; income-tax rules govern assessment etc. -/
def sostitutivaApplicabile (erogazione : Data) : Bool := Data.leq ⟨2024, 6, 8⟩ erogazione

/-! ## Art. 36 — Rivalutazioni dei fondi TFR -/

/-- @fonte tu_versamenti 36 1
Revaluations of TFR funds: substitute tax «nella misura del 17 per cento». -/
def sostitutivaRivalutazioniTFR (rivalutazioni : Euro) : Euro := pct rivalutazioni 17 100

/-- @fonte tu_versamenti 36 2
The agents of artt. 33 and 44 apply it yearly, balance by 16 February of the
next year, charged against the fund; an advance is due by 16 December equal
to 17% of 90% of the previous year's revaluations, or (option) of 90% of the
current year's. Returns (acconto, saldo) for the year. -/
def accontoSaldoTFR (rivalutazioniAnnoPrecedente rivalutazioniAnno : Euro) (accontoPrevisionale : Bool) : Euro × Euro :=
  let base := if accontoPrevisionale then rivalutazioniAnno else rivalutazioniAnnoPrecedente
  let acconto := sostitutivaRivalutazioniTFR (pct base 90 100)
  (acconto, sostitutivaRivalutazioniTFR rivalutazioniAnno - acconto)

def scadenzeTFR (anno : Nat) : Data × Data := (⟨anno, 12, 16⟩, ⟨anno + 1, 2, 16⟩)

/-- @fonte tu_versamenti 36 3
The TFR tax credit of l. 662/1996 art. 3 c. 213 «e' utilizzabile» to pay it. -/
def sostitutivaTFRNetta (dovuta creditoL662 : Euro) : Euro := max 0 (dovuta - creditoL662)

/-! ## Art. 37 — Rendite AVS e LPP svizzere -/

/-- @fonte tu_versamenti 37 1
AVS pensions paid in Italy through Italian institutions: «ritenuta unica del
5 per cento»; they no longer go in the tax return. -/
def ritenutaAVS (rendita : Euro) : Euro := pct rendita 5 100

/-- @fonte tu_versamenti 37 2
Italian intermediaries apply the same 5% to LPP sums (including Swiss early
retirement benefits). -/
def ritenutaLPP (somma : Euro) : Euro := pct somma 5 100

/-- @fonte tu_versamenti 37 3
AVS/LPP sums received by residents without an Italian intermediary bear a
substitute tax at the same rate (5%). -/
def sostitutivaAVSLPPDiretta (somma : Euro) : Euro := pct somma 5 100

/-! ## Art. 38 — Lavoro autonomo -/

/-- What is being paid, for art. 38. -/
inductive CompensoAutonomo
  | lavoroAutonomo                 -- including occasional, obblighi di fare/non fare
  | amministratoreCondominio
  | somme55c2a (parteImponibile : Bool)
  | somme55c2b
  | indennita19ce
  | corrispettivoImpresa
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 38 1
Residents: 20% on account on self-employment fees (also paid by the
condominio to its administrator, on art. 55 c. 2 a) taxable part and on the
whole of b)); «elevata al 20 per cento» on art. 19 c. 1 c) and e)
indemnities; on business consideration for goods and services: 0.5% in 2028
and 1% from 2029, unless the payee is in the concordato preventivo biennale
or adempimento collaborativo, or payment is by the art. 41 bank transfer.
Returns the rate in tenths of percent. -/
def aliquotaArt38Millesimi (c : CompensoAutonomo) (anno : Nat) (concordatoOCollaborativo bonificoArt41 : Bool) : Int :=
  match c with
  | .corrispettivoImpresa =>
    if concordatoOCollaborativo || bonificoArt41 then 0
    else if anno == 2028 then 5 else if anno ≥ 2029 then 10 else 0
  | _ => 200

def ritenutaArt38Residenti (c : CompensoAutonomo) (importo : Euro) (anno : Nat) (concordatoOCollaborativo bonificoArt41 : Bool) : Euro :=
  pct importo (aliquotaArt38Millesimi c anno concordatoOCollaborativo bonificoArt41) 1000

theorem art38_2028 : ritenutaArt38Residenti .corrispettivoImpresa (euro 1000) 2028 false false = 500 := by decide
theorem art38_2029 : ritenutaArt38Residenti .corrispettivoImpresa (euro 1000) 2029 false false = 1000 := by decide

/-- @fonte tu_versamenti 38 2
Non-residents (save c. 4): 30% final withholding, also on business services;
excluded: self-employment performed abroad and fees to Italian permanent
establishments. -/
def ritenutaArt38NonResidenti (importo : Euro) (prestazioneAllEstero aStabileOrganizzazione : Bool) : Euro :=
  if prestazioneAllEstero || aStabileOrganizzazione then 0 else pct importo 30 100

/-- @fonte tu_versamenti 38 3
cc. 1–2 do not apply to fees «di importo inferiore a 25,82 euro» paid by
art. 82 c. 1 c) entities (non-commercial bodies) for occasional
self-employment, unless an advance on larger fees. -/
def esenteSottoSoglia (importo : Euro) (enteNonCommercialeArt82c : Bool) (occasionale accontoMaggiori : Bool) : Bool :=
  enteNonCommercialeArt82c && occasionale && !accontoMaggiori && importo < 2582

/-- @fonte tu_versamenti 38 4
Non-residents: 30% final on the taxable part of art. 25 c. 3 c) fees, and on
fees for the use of industrial, commercial or scientific equipment located
in Italy; excluded: fees to Italian permanent establishments. -/
def ritenutaArt38c4 (parteImponibile : Euro) (aStabileOrganizzazione : Bool) : Euro :=
  if aStabileOrganizzazione then 0 else pct parteImponibile 30 100

/-! ## Art. 39 — Provvigioni -/

/-- @fonte tu_versamenti 39 1
Art. 33 agents other than farms paying commissions (commissione, agenzia,
mediazione, rappresentanza, procacciamento) withhold on account at the
first-bracket rate of TU redditi art. 11. -/
def obbligatoArt39 (s : Sostituto) : Bool := sostitutoArt33 s && s != .impresaAgricola

/-- @fonte tu_versamenti 39 2
Base: 50% of the commissions, or 20% if the payee declares continuous use of
employees or third parties. -/
def ritenutaProvvigioni (aliquotaPrimoScaglione : Int) (provvigioni : Euro) (dipendentiOTerzi : Bool) : Euro :=
  let base := pct provvigioni (if dipendentiOTerzi then 20 else 50) 100
  pct base aliquotaPrimoScaglione 100

theorem art39_esempio : ritenutaProvvigioni 23 (euro 1000) false = 11500 := by decide

/-- @fonte tu_versamenti 39 3
Credit for the withholding: in the accrual period if already withheld when
the return is filed, or alternatively in the period of withholding; if
withheld later, in the period of withholding. Returns the period. -/
def periodoScomputo (periodoCompetenza periodoRitenuta : Nat) (operataEntroDichiarazione sceltaCompetenza : Bool) : Nat :=
  if operataEntroDichiarazione && sceltaCompetenza then periodoCompetenza else periodoRitenuta

/-- @fonte tu_versamenti 39 4
When commissions are retained by the payee, it remits the withholding to the
principal; for payment terms the withholding counts as made the month after;
errors may be corrected up to the third month of the next year.
Returns (month of deemed withholding, last month for corrections) as
(year, month). -/
def provvigioniTrattenute (anno mese : Nat) : (Nat × Nat) × (Nat × Nat) :=
  (meseSuccessivo anno mese, (anno + 1, 3))

/-- Payees excluded by art. 39 c. 5. -/
inductive PercettoreEscluso
  | rivenditoreDocumentiViaggio | agenziaViaggi | distribuzionePellicole
  | bancaFinanziariaLeasing | mediatoreProduttoriAgricoliIttici | commissionarioMercati
  | consorzioCooperativaSenzaLucro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 39 5
cc. 1–4 do not apply to the listed payees (travel documents and agencies, but
only for those sales; film distributors; banks and financial companies for
placement, securities and currency dealing, funding and lending; agricultural
and fish brokers; market commission agents; non-profit consortia). -/
def provvigioneSoggettaRitenuta (escluso : Option PercettoreEscluso) (attivitaEsente : Bool) : Bool :=
  match escluso with
  | none => true
  | some _ => !attivitaEsente

/-- @fonte tu_versamenti 39 6
Door-to-door sellers (D.Lgs. 114/1998 art. 19): final withholding on
commissions «ridotto del 22 per cento»; agency mandates follow cc. 1–5. -/
def ritenutaVenditeDomicilio (aliquotaPrimoScaglione : Int) (provvigioni : Euro) (mandatoAgenzia : Bool) (dipendentiOTerzi : Bool) : Euro :=
  if mandatoAgenzia then ritenutaProvvigioni aliquotaPrimoScaglione provvigioni dipendentiOTerzi
  else pct (provvigioni - pct provvigioni 22 100) aliquotaPrimoScaglione 100

/-- @fonte tu_versamenti 39 7
The c. 2 declaration «non potra' avere limiti di tempo e sara' valida fino a
revoca ovvero fino alla perdita dei requisiti». -/
def dichiarazioneC2Valida (presentata revocata requisitiPersi : Bool) : Bool :=
  presentata && !revocata && !requisitiPersi

/-- @fonte tu_versamenti 39 8
cc. 1–7 also apply to commissions paid to Italian permanent establishments
of non-residents (save TU sanzioni art. 69-octies). -/
def art39Applicabile (residente stabileOrganizzazione : Bool) : Bool := residente || stabileOrganizzazione

/-! ## Art. 40 — Condominio -/

/-- @fonte tu_versamenti 40 1
The condominio withholds «del 4 per cento» on account on consideration for
works or services contracts performed by a business. -/
def ritenutaCondominio (corrispettivo : Euro) (nellEsercizioDiImpresa : Bool) : Euro :=
  if nellEsercizioDiImpresa then pct corrispettivo 4 100 else 0

/-- @fonte tu_versamenti 40 2
The 4% applies even if the consideration is redditi diversi of TU redditi
art. 76 c. 1 s). -/
def ritenutaCondominioRedditiDiversi (corrispettivo : Euro) : Euro := pct corrispettivo 4 100

/-- @fonte tu_versamenti 40 3
The condominio pays when withholdings reach 500 euro, and anyway by 16 June
and 16 December; December withholdings by 16 January. Returns whether
payment is due in month `mese` (on the 16th) for withholdings accumulated. -/
def versamentoCondominioDovuto (accumulato : Euro) (mese : Nat) (ritenuteDicembre : Bool) : Bool :=
  accumulato ≥ euro 500 || mese == 6 || mese == 12 || (mese == 1 && ritenuteDicembre)

/-- @fonte tu_versamenti 40 4
The condòmini pay by bank or postal accounts in their name, or by other
traceable means set by DM. -/
def pagamentoCondominiAmmesso (contoIntestato altraModalitaDM : Bool) : Bool := contoIntestato || altraModalitaDM

/-! ## Art. 41 — Bonifici per oneri deducibili o detraibili -/

/-- @fonte tu_versamenti 41 1
From 1 July 2010 banks and Poste withhold «dell'11 per cento» on account
when crediting bank transfers made to obtain deductions or credits; paid via
art. 3. -/
def ritenutaBonifico (accredito : Euro) : Euro := pct accredito 11 100

/-! ## Art. 42 — Raccoglitori occasionali di tartufi -/

/-- @fonte tu_versamenti 42 1
Final withholding at the first-bracket rate on the price «ridotto del 22 per
cento» paid to occasional truffle gatherers without a VAT number. -/
def ritenutaTartufi (aliquotaPrimoScaglione : Int) (corrispettivi : Euro) (identificatoIva : Bool) : Euro :=
  if identificatoIva then 0 else pct (corrispettivi - pct corrispettivi 22 100) aliquotaPrimoScaglione 100

/-! ## Art. 43 — Avviamento e contributi pubblici -/

/-- @fonte tu_versamenti 43 1
Compensation for loss of goodwill (l. 19/1963): 15% on account. -/
def ritenutaAvviamento (compenso : Euro) : Euro := pct compenso 15 100

/-- Facts on a contribution for art. 43 cc. 2–5. -/
structure Contributo where
  importo : Euro
  aImpresa : Bool
  perBeniStrumentali : Bool
  /-- to public transport firms (l. 151/1981) to cover deficits (c. 3) -/
  copreDisavanziTrasporto : Bool := false
  /-- State aid to transport under concession or government management (c. 4) -/
  interventoTrasportoConcessione : Bool := false
  /-- from CONI, federations or recognised bodies to amateur sports clubs (c. 5) -/
  coniADilettanti : Bool := false

/-- @fonte tu_versamenti 43 2
Regions, provinces, municipalities, other public and private bodies withhold
4% on account on contributions to businesses, except those for capital goods. -/
def ritenutaContributi (c : Contributo) : Euro :=
  if c.aImpresa && !c.perBeniStrumentali && !c.copreDisavanziTrasporto &&
      !c.interventoTrasportoConcessione && !c.coniADilettanti then pct c.importo 4 100 else 0

/-- Target of the renvoi in art. 43 cc. 3 and 4, as written: «comma 2 e …
articolo 44, comma 4» ((article, comma)). -/
def rinvioArt43c3c4 : Nat × Nat := (44, 4)

/-- @fonte tu_versamenti 43 3
No 4% on contributions by public bodies to public transport firms
(l. 151/1981) to cover deficits (applied in `ritenutaContributi`). -/
theorem esclusioneDisavanziTrasporto (c : Contributo) (h : c.copreDisavanziTrasporto = true) :
    ritenutaContributi c = 0 := by simp [ritenutaContributi, h]

/-- @fonte tu_versamenti 43 4
State aid to transport firms under concession or government management «non
sono considerati contributi» for c. 2. -/
theorem esclusioneTrasportoConcessione (c : Contributo) (h : c.interventoTrasportoConcessione = true) :
    ritenutaContributi c = 0 := by simp [ritenutaContributi, h]

/-- @fonte tu_versamenti 43 5
No 4% on contributions from CONI, national federations and recognised bodies
to amateur sports clubs. -/
theorem esclusioneConi (c : Contributo) (h : c.coniADilettanti = true) :
    ritenutaContributi c = 0 := by simp [ritenutaContributi, h]

/-! ## Art. 44 — Ritenute dello Stato -/

/-- @fonte tu_versamenti 44 1 a
Fixed and continuous pay: art. 33 c. 3 criteria. -/
def ritenutaStatoFissa (irpef : Euro → Euro) (imponibilePeriodo : Euro) (periodiAnno : Nat)
    (detrLav detrFam : Euro) (dich : Bool) : Euro :=
  ritenutaPeriodoPaga irpef imponibilePeriodo periodiAnno detrLav detrFam dich

/-- @fonte tu_versamenti 44 1 b
Additional months, other non-fixed sums and art. 53 cc. 7–10 indemnities:
the rate of «scaglione di reddito piu' elevato della categoria o classe di
stipendio» of the payee, or failing that the first-bracket rate. -/
def ritenutaStatoVariabile (aliquotaScaglioneClasse : Option Int) (aliquotaPrimoScaglione : Int) (importo : Euro) : Euro :=
  pct importo (aliquotaScaglioneClasse.getD aliquotaPrimoScaglione) 100

/-- @fonte tu_versamenti 44 1 c
Arrears: art. 23 criteria on the biennium's employment income «al netto delle
deduzioni di cui agli articoli 11 e 12, commi 1 e 2» (sic; art. 33 c. 3 c)
speaks of detrazioni of artt. 12–13).
@parziale same rendering as art. 33 c. 3 c); the cross-reference is suspect -/
def ritenutaStatoArretrati (irpef : Euro → Euro) (arretrati redditoBiennio deduzioni : Euro) : Euro :=
  ritenutaArretrati irpef arretrati (redditoBiennio - deduzioni) 0

/-- @fonte tu_versamenti 44 1 d
TFR: criteria of TU redditi «articolo 20» (sic; art. 33 c. 3 d) says 21),
taken as parameter. -/
def ritenutaStatoTFR (impostaArt20 : Euro → Euro) (parteImponibile : Euro) : Euro := impostaArt20 parteImponibile

/-- Articles of TU imposte sui redditi cited for the criteria on TFR (art. 33
c. 3 d) and art. 44 c. 1 d)) and on arrears (art. 33 c. 3 c) and art. 44 c. 1
c)), exactly as the two provisions cite them. -/
def rinvioTFR_33 : Nat := 21
def rinvioTFR_44 : Nat := 20
def rinvioArretrati_33 : List Nat := [12, 13]
def rinvioArretrati_44 : List Nat := [11, 12]

/-- @fonte tu_versamenti 44 1 e
Sums to heirs: first-bracket rate. -/
def ritenutaStatoEredi (aliquotaPrimoScaglione : Int) (parteImponibile : Euro) : Euro :=
  ritenutaEredi aliquotaPrimoScaglione parteImponibile

/-- @fonte tu_versamenti 44 2
Paying offices adjust «entro il 28 febbraio o entro due mesi dalla data di
cessazione» (if earlier); other payers report sums by 12 January; any
shortfall at termination is withheld from other sums paid by reason of the
ended relationship. Returns the adjustment deadline as (year, month, day)
given the termination date (if in the year). -/
def scadenzaConguaglioStato (anno : Nat) (cessazione : Option Data) : Data :=
  match cessazione with
  | none => ⟨anno + 1, 2, 28⟩
  | some c =>
    let (a1, m1) := meseSuccessivo c.anno c.mese
    let (a2, m2) := meseSuccessivo a1 m1
    ⟨a2, m2, c.giorno⟩

/-- @fonte tu_versamenti 44 3
Chamber, Senate, Constitutional Court, Presidency and special-statute
regional legislatures withhold on account with c. 1 criteria, also on the
art. 52 c. 1 i) indemnities and life annuities (on their taxable part). -/
def ritenutaOrganiCostituzionali (ritenutaCriteriComma1 : Euro) : Euro := ritenutaCriteriComma1

/-- @fonte tu_versamenti 44 4
If cash paid does not cover withholding on values of cc. 1–3, the payee pays
the difference to the agent. -/
def capienzaStato (ritenuta pagamentoInDenaro : Euro) : Euro × Euro :=
  ritenutaConCapienza ritenuta pagamentoInDenaro

/-- @fonte tu_versamenti 44 5
The administrations of cc. 1 and 3 also apply the withholdings of artt. 34,
38, 39, 43 and 48. -/
def articoliApplicatiDalloStato : List Nat := [34, 38, 39, 43, 48]

/-! ## Art. 45 — Premi e vincite -/

/-- Kinds of prize for art. 45. -/
inductive Premio
  | operazioneAPremio (redditoLavoroDipendente : Bool)
  | lotteriaBeneficenza          -- 10%
  | giocoSpettacolo              -- 20%
  | altro                        -- 25%
  | giocoStato                   -- c. 4: included in State levy
  | giocoConiMasaf               -- c. 5: included in imposta unica
  | scommessaTotalizzatore       -- c. 6: included in diritti erariali
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 45 2
Rate: 10% for authorised charity lotteries, raffles and stalls; 20% for games
at radio-TV shows, sports events and other events based on skill or chance;
25% in every other case. -/
def aliquotaPremio : Premio → Int
  | .lotteriaBeneficenza => 10
  | .giocoSpettacolo => 20
  | .giocoStato | .giocoConiMasaf | .scommessaTotalizzatore => 0
  | _ => 25

/-- @fonte tu_versamenti 45 1
Final withholding on prizes and winnings paid by the State, public or private
legal persons and art. 33 agents, unless other withholdings apply. Prize
promotions: no withholding if the year's total to the same person «non supera
l'importo di 25,82 euro», otherwise on the whole; the threshold does not apply
to prizes forming employment income. -/
def ritenutaPremio (p : Premio) (valore totaleAnnoStessoSoggetto : Euro) (altraRitenuta : Bool) : Euro :=
  if altraRitenuta then 0 else
  match p with
  | .operazioneAPremio false => if totaleAnnoStessoSoggetto ≤ 2582 then 0 else pct valore 25 100
  | _ => pct valore (aliquotaPremio p) 100

/-- @fonte tu_versamenti 45 3
Non-cash prizes: if the payer exercises recourse, the winner may ask for a
pre-set lower-value prize differing by the tax on the original; differences
settled in cash. Returns the cash adjustment owed by the winner (+) or to
the winner (−). -/
def conguaglioPremioInNatura (valoreOriginale valoreAlternativo imposta : Euro) : Euro :=
  imposta - (valoreOriginale - valoreAlternativo)

/-- @fonte tu_versamenti 45 4
Withholding on State lotto, national lotteries, skill games and pools «e'
compresa nel prelievo operato dallo Stato». -/
theorem giocoStatoNessunaRitenutaSeparata (v t : Euro) : ritenutaPremio .giocoStato v t false = 0 := by
  simp [ritenutaPremio, aliquotaPremio, pct]

/-- @fonte tu_versamenti 45 5
Skill games and pools run by CONI and the agriculture ministry: included in
the imposta unica. -/
theorem giocoConiNessunaRitenutaSeparata (v t : Euro) : ritenutaPremio .giocoConiMasaf v t false = 0 := by
  simp [ritenutaPremio, aliquotaPremio, pct]

/-- @fonte tu_versamenti 45 6
Totalizator and fixed-odds betting: included in the diritti erariali. -/
theorem scommesseNessunaRitenutaSeparata (v t : Euro) : ritenutaPremio .scommessaTotalizzatore v t false = 0 := by
  simp [ritenutaPremio, aliquotaPremio, pct]

/-- @fonte tu_versamenti 45 7
Horse-racing prizes (MASAF under l. 315/1942, FISE): withholding at the art.
43 c. 2 rate (4%), on account for commercial businesses (TU redditi art. 64),
final for others. Returns (amount, on account?). -/
def ritenutaPremiIppici (premio : Euro) (impresaCommerciale : Bool) : Euro × Bool :=
  (pct premio 4 100, impresaCommerciale)

/-- @fonte tu_versamenti 45 8
Breeding incentives paid by MASAF: 4% on account; the contributions stay in
income under their category. -/
def ritenutaIncentiviAllevamento (contributo : Euro) : Euro := pct contributo 4 100

/-! ## Art. 46 — Redditi diversi (art. 76 c. 1 u) -/

/-- @fonte tu_versamenti 46 1
Withholding at the first-bracket rate plus surcharges; final up to
20,658.28 euro of taxable part, on account above. The final part still
counts for bracket determination. Returns (final part tax, on-account tax). -/
def ritenutaRedditiDiversiU (aliquotaPrimoScaglione addizionali : Int) (parteImponibile : Euro) : Euro × Euro :=
  let r := aliquotaPrimoScaglione + addizionali
  let soglia : Euro := 2065828
  let fin := min parteImponibile soglia
  (pct fin r 100, pct (max 0 (parteImponibile - soglia)) r 100)

/-! ## Art. 47 — Pignoramento -/

/-- @fonte tu_versamenti 47 1
Withholding rules (and l. 413/1991 art. 11 cc. 5–7, 9) also apply to
payments by attachment; a third party that is a withholding agent applies
«la ritenuta nella misura del 20 per cento». -/
def ritenutaPignoramento (pagamento : Euro) (sommaSoggettaRitenuta terzoSostituto : Bool) : Euro :=
  if sommaSoggettaRitenuta && terzoSostituto then pct pagamento 20 100 else 0

end LeanLeggi.Codice.Versamenti
