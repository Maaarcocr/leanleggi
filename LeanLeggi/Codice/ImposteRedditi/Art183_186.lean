import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
/-!
# TU imposte sui redditi (D.Lgs. 117/2026): artt. 183–186
Permanent establishment, branch exemption, foreign tax credit, CFC.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 183 — Stabile organizzazione -/
namespace A183

/-- Kinds of place for c. 2 and c. 4. -/
inductive Sede
  | a_direzione | b_succursale | c_ufficio | d_officina | e_laboratorio | f_estrazione
  /-- g) significant and continuous economic presence without physical substance -/
  | g_presenzaEconomicaSignificativa
  | cantiere (mesi : Nat)
  /-- c. 4 a)–f): storage, display, delivery, processing by others, purchasing
  or information, other auxiliary activity, combination -/
  | esclusa
  | altraSedeFissa
  deriving DecidableEq

/-- Facts for the PE test. -/
structure Fatti where
  sede : Sede
  /-- c. 1: fixed place through which the business is carried on in Italy -/
  sedeFissaDiAffari : Bool
  /-- c. 5: the c. 4 activities are preparatory or auxiliary -/
  preparatorioAusiliario : Bool
  /-- c. 6: anti-fragmentation: the same or a closely related enterprise has a
  PE at the same or another place in Italy, or the combined activity is not
  preparatory/auxiliary, with complementary functions -/
  frammentazione : Bool

/-- @fonte tu_imposte_redditi 183 1
«una sede fissa di affari per mezzo della quale l'impresa non residente
esercita in tutto o in parte la sua attivita' sul territorio dello Stato»
(save art. 187).
@fonte tu_imposte_redditi 183 2 a
@fonte tu_imposte_redditi 183 2 b
@fonte tu_imposte_redditi 183 2 c
@fonte tu_imposte_redditi 183 2 d
@fonte tu_imposte_redditi 183 2 e
@fonte tu_imposte_redditi 183 2 f
@fonte tu_imposte_redditi 183 2 g
@fonte tu_imposte_redditi 183 2
The positive list.
@fonte tu_imposte_redditi 183 3
A building or installation site (or supervision) only if it lasts «superiore
a tre mesi».
@fonte tu_imposte_redditi 183 4
The negative list a)–f),
@fonte tu_imposte_redditi 183 5
only if preparatory or auxiliary,
@fonte tu_imposte_redditi 183 6
and not in case of fragmentation among closely related enterprises.
@fonte tu_imposte_redditi 183 4 a
@fonte tu_imposte_redditi 183 4 b
@fonte tu_imposte_redditi 183 4 c
@fonte tu_imposte_redditi 183 4 d
@fonte tu_imposte_redditi 183 4 e
@fonte tu_imposte_redditi 183 4 f -/
def stabileOrganizzazioneMateriale (f : Fatti) : Bool :=
  match f.sede with
  | .cantiere m => m > 3
  | .esclusa => f.sedeFissaDiAffari && (!f.preparatorioAusiliario || f.frammentazione)
  | .altraSedeFissa => f.sedeFissaDiAffari
  | _ => true

/-- @fonte tu_imposte_redditi 183 9
Closely related: control of one over the other or common control; in any case
holdings «piu' del 50 per cento» (votes and capital for companies), directly
or indirectly. Shares in parts per million. -/
def strettamenteCorrelato (controlloDiFatto : Bool) (partecipazioneReciproca partecipazioneComune : Nat) : Bool :=
  controlloDiFatto || partecipazioneReciproca > 500000 || partecipazioneComune > 500000

/-- Facts on an agent for cc. 7–13. -/
structure Agente where
  /-- habitually concludes contracts, or plays the principal role leading to
  them without material modification, in the name of the enterprise or for
  transfer/use of its goods or supply of its services -/
  concludeContratti : Bool
  /-- activities limited to the c. 4 ones -/
  soloAttivitaComma4 : Bool
  /-- c. 8 independent agent acting in the ordinary course of its business -/
  indipendente : Bool
  /-- acts exclusively or almost exclusively for closely related enterprises -/
  esclusivoPerCorrelate : Bool
  /-- c. 10–11 investment-vehicle safe harbour met -/
  safeHarbourVeicolo : Bool
  /-- c. 13 ship agent or maritime broker -/
  raccomandatarioMarittimo : Bool

/-- @fonte tu_imposte_redditi 183 7
Dependent-agent PE: an agent habitually concluding (or principally preparing)
contracts for the enterprise creates a PE for all its activities, unless they
are limited to c. 4 activities.
@fonte tu_imposte_redditi 183 8
Not for an independent agent in its ordinary business, but an agent acting
exclusively or almost so for closely related enterprises is not independent.
@fonte tu_imposte_redditi 183 13
A ship agent or maritime broker managing the ships does not by itself create
a PE. -/
def stabileOrganizzazionePersonale (a : Agente) : Bool :=
  a.concludeContratti && !a.soloAttivitaComma4 && !a.raccomandatarioMarittimo &&
    !((a.indipendente && !a.esclusivoPerCorrelate) || a.safeHarbourVeicolo)

/-- Conditions of the investment-management safe harbour, c. 11. -/
structure Veicolo where
  /-- a) vehicle and subsidiaries in white-list States (art. 71 c. 4 c) TU versamenti) -/
  a_listaBianca : Bool
  /-- b) independence requirements of the c. 12 decree -/
  b_indipendenza : Bool
  /-- c) the manager holds no board seats and at most 25 % of the results
  (group included), in parts per million -/
  c_nessunaCarica : Bool
  c_partecipazioneRisultati : Nat
  /-- d) arm's-length remuneration documented under art. 27 c. 8 TU sanzioni -/
  d_remunerazioneDocumentata : Bool

/-- @fonte tu_imposte_redditi 183 10
An asset manager acting for a non-resident investment vehicle (even with
discretion) on financial instruments and credits is independent if c. 11
holds:
@fonte tu_imposte_redditi 183 11
@fonte tu_imposte_redditi 183 11 a
@fonte tu_imposte_redditi 183 11 b
@fonte tu_imposte_redditi 183 11 c
«non detenga una partecipazione ai risultati economici … superiore al 25 per
cento»
@fonte tu_imposte_redditi 183 11 d -/
def safeHarbour (v : Veicolo) : Bool :=
  v.a_listaBianca && v.b_indipendenza && v.c_nessunaCarica && v.c_partecipazioneRisultati ≤ 250000 &&
    v.d_remunerazioneDocumentata

/-- @fonte tu_imposte_redditi 183 15
«Al ricorrere delle condizioni di cui al comma 11, la sede fissa d'affari a
disposizione di un'impresa residente che vi svolge la propria attivita',
utilizzando il proprio personale, non si considera, ai fini del comma 1, a
disposizione del veicolo … per il solo fatto che l'attivita' dell'impresa
residente reca un beneficio al predetto veicolo.»
Returns whether the fixed place counts as at the vehicle's disposal for c. 1:
`aDisposizioneAltrimenti` is whether it is at its disposal on grounds other
than the mere benefit. -/
def sedeADisposizioneVeicolo (v : Veicolo) (attivitaPropriaConProprioPersonale beneficioPerVeicolo
    aDisposizioneAltrimenti : Bool) : Bool :=
  if safeHarbour v && attivitaPropriaConProprioPersonale then aDisposizioneAltrimenti
  else aDisposizioneAltrimenti || beneficioPerVeicolo

theorem beneficio_non_basta (v : Veicolo) (h : safeHarbour v = true) :
    sedeADisposizioneVeicolo v true true false = false := by
  simp [sedeADisposizioneVeicolo, h]

/-- @fonte tu_imposte_redditi 183 14
Control between a non-resident and a resident enterprise «non costituisce di
per se' motivo sufficiente» for a PE. -/
def peDaSoloControllo (_controllo : Bool) : Bool := false

end A183

/-!
@nonnormativo tu_imposte_redditi 183 12 pure delegation: «Con decreto del Ministro … sono stabilite le disposizioni di attuazione della disciplina dei commi 10 e 11»
@nonnormativo tu_imposte_redditi 184 11 administrative duty of the Agenzia to publish examples of abusive schemes; no rule on the taxpayer
@nonnormativo tu_imposte_redditi 186 16 optional delegation: «possono essere adottate … disposizioni attuative del presente articolo»
-/

/-! ## Art. 184 — Branch exemption -/
namespace A184

/-- @fonte tu_imposte_redditi 184 1
A resident enterprise may opt to exempt profits and losses of «tutte le
proprie stabili organizzazioni all'estero».
@fonte tu_imposte_redditi 184 3
For PEs meeting art. 186 c. 4 the option requires the art. 186 c. 8 exemption;
@fonte tu_imposte_redditi 184 4
otherwise art. 186 (CFC) applies to them.
Returns (exempt?, CFC applies?). -/
def regimePE (opzione cfcCondizioni esimente186c8 : Bool) : Bool × Bool :=
  if !opzione then (false, false)
  else if cfcCondizioni && !esimente186c8 then (false, true)
  else (true, false)

/-- @fonte tu_imposte_redditi 184 2
«L'opzione e' irrevocabile ed e' esercitata al momento di costituzione della
stabile organizzazione, con effetto dal medesimo periodo d'imposta.»
@fonte tu_imposte_redditi 184 6
«Per le stabili organizzazioni gia' esistenti alla data del 7 ottobre 2015,
l'opzione … viene esercitata entro il secondo periodo d'imposta successivo a
quello in corso alla data del 7 ottobre 2015, con effetto dal periodo
d'imposta in corso a quello di esercizio della stessa.»
Periods are numbered consecutively; `periodo2015` is the one in progress at
7.10.2015, `costituzione` is `none` for a PE already existing then. Returns
the first period of effect, or `none` if the option is late. -/
def decorrenzaOpzione (periodo2015 : Nat) (costituzione : Option Nat) (periodoEsercizio : Nat) :
    Option Nat :=
  match costituzione with
  | some c => if periodoEsercizio == c then some c else none
  | none => if periodoEsercizio ≤ periodo2015 + 2 then some periodoEsercizio else none

/-- @fonte tu_imposte_redditi 184 2
Irrevocability: once in effect the option stays for all later periods. -/
def esenteNelPeriodo (decorrenza : Option Nat) (periodo : Nat) : Bool :=
  match decorrenza with
  | some d => d ≤ periodo
  | none => false

/-- @fonte tu_imposte_redditi 184 6
«L'esercizio dell'opzione non determina in se' alcun realizzo di plusvalenze e
minusvalenze.» -/
def realizzoDaOpzione : Bool := false

theorem opzione_tardiva : decorrenzaOpzione 2015 none 2018 = none := by decide

/-- @fonte tu_imposte_redditi 184 5
For exempt PEs in privileged regimes (art. 162 c. 1) not under art. 186,
artt. 49 c. 4 and 98 c. 4 apply (as for dividends). -/
def regimeDividendiParadiso (esente paradiso cfc : Bool) : Bool := esente && paradiso && !cfc

/-- @fonte tu_imposte_redditi 184 7
Profits and losses of each PE in the five periods before the option are shown;
a net loss is recaptured: later PE profits are taxable up to it; carried-
forward foreign tax excess (art. 185 c. 6) is credited.
@fonte tu_imposte_redditi 184 8
Also on transfer of the PE to a group company with the option;
@fonte tu_imposte_redditi 184 9
the transferor states the net loss of the five previous periods in the deed.
Returns (taxable profit now, residual loss to recapture). -/
def recapture (utilePE perditaNettaResidua : Euro) : Euro × Euro :=
  let t := min (max 0 utilePE) perditaNettaResidua; (t, perditaNettaResidua - t)

/-- Net result of the five years before the option (positive = net loss). -/
def perditaNettaCinqueAnni (risultati : List Euro) : Euro :=
  max 0 (- somma (risultati.take 5))

/-- @fonte tu_imposte_redditi 184 10
The PE income is shown separately and determined under art. 150 criteria (also
dealings with the head office and group), with art. 27 c. 8 TU sanzioni. -/
def redditoPESeparato (redditoArt150 : Euro) : Euro := redditoArt150

end A184

/-! ## Art. 185 — Credito d'imposta per i redditi prodotti all'estero -/
namespace A185

/-- @fonte tu_imposte_redditi 185 1
Foreign taxes paid definitively are deductible from net tax «fino alla
concorrenza della quota d'imposta corrispondente al rapporto tra i redditi
prodotti all'estero e il reddito complessivo al netto delle perdite».
@fonte tu_imposte_redditi 185 2
Foreign income by reciprocal criteria to art. 25.
@fonte tu_imposte_redditi 185 3
Separately for each State.
@fonte tu_imposte_redditi 185 10
If the foreign income enters only partly, the foreign tax is reduced pro rata.
Returns the credit for one State. -/
def credito (impostaEstera impostaNettaItaliana redditoEstero redditoComplessivoNetto : Euro)
    (quotaImponibile : Quota) : Euro :=
  let estera := applicaQuota impostaEstera quotaImponibile
  let redditoEsteroImp := applicaQuota redditoEstero quotaImponibile
  if redditoComplessivoNetto ≤ 0 then 0
  else min estera (impostaNettaItaliana * redditoEsteroImp / redditoComplessivoNetto)

theorem credito_esempio : credito 300 2400 1000 10000 (1, 1) = 240 := by decide

/-- @fonte tu_imposte_redditi 185 4
The credit is computed in the return of the period of the foreign income if
paid definitively before filing; otherwise c. 7.
@fonte tu_imposte_redditi 185 5
It may be taken in the accrual period if paid by the filing deadline of the
next period's return, stating the unpaid taxes credited.
@fonte tu_imposte_redditi 185 7
If the Italian tax is already liquidated, a new liquidation is made and the
credit is taken in the return where claimed; after the assessment deadline,
only the foreign tax proportional to the income taxed in Italy.
Returns the period in whose return the credit is taken. -/
def periodoDetrazione (periodoReddito : Nat) (pagatoPrimaDichiarazione pagatoEntroDichiarazioneSuccessivaEIndicato : Bool)
    (periodoRichiesta : Nat) : Nat :=
  if pagatoPrimaDichiarazione || pagatoEntroDichiarazioneSuccessivaEIndicato then periodoReddito else periodoRichiesta

/-- @fonte tu_imposte_redditi 185 6
Excess foreign tax over the Italian share is a credit up to the Italian
excess of the previous eight years on income from the same State, or carried
forward eight years; also for members of national and worldwide groups (save
art. 142 c. 6). `eccedenzeItalianePregresse` = per-year headroom of the last 8
years. Returns (credit used now via carry-back, excess carried forward). -/
def eccedenza (impostaEstera quotaItaliana : Euro) (eccedenzeItalianePregresse : List Euro) : Euro × Euro :=
  let ecc := max 0 (impostaEstera - quotaItaliana)
  let disponibile := somma ((eccedenzeItalianePregresse.take 8).map (max 0))
  let u := min ecc disponibile
  (u, ecc - u)

/-- @fonte tu_imposte_redditi 185 8
«La detrazione non spetta in caso di omessa presentazione della dichiarazione
o di omessa indicazione dei redditi prodotti all'estero». -/
def spetta (dichiarazionePresentata redditoIndicato : Bool) : Bool := dichiarazionePresentata && redditoIndicato

/-- @fonte tu_imposte_redditi 185 9
For art. 5 partnerships and transparent companies (artt. 124, 125), the
credit goes to each partner in the profit-share proportion. -/
def quotaSocio (creditoSocieta : Euro) (quota : Quota) : Euro := applicaQuota creditoSocieta quota

end A185

/-! ## Art. 186 — Imprese estere controllate (CFC) -/
namespace A186

/-- @fonte tu_imposte_redditi 186 1
Applies to natural persons, art. 5 partnerships, art. 82 c. 1 a), b), c)
subjects and Italian PEs of d) subjects that control non-residents. -/
def soggettoControllante (personaFisica art5 art82abc pe82d : Bool) : Bool :=
  personaFisica || art5 || art82abc || pe82d

/-- @fonte tu_imposte_redditi 186 2 a
Controlled: controlled under art. 2359 c.c., also through trustees, or
@fonte tu_imposte_redditi 186 2 b
over 50 % of profits held, directly or via controlled companies.
@fonte tu_imposte_redditi 186 2
@fonte tu_imposte_redditi 186 3 a
Also foreign PEs of such controlled entities,
@fonte tu_imposte_redditi 186 3 b
and foreign PEs of residents that opted for art. 184.
@fonte tu_imposte_redditi 186 3 -/
def controllato (controllo2359 : Bool) (quotaUtiliPpm : Nat) (peDiControllataOBranchExemption : Bool) : Bool :=
  controllo2359 || quotaUtiliPpm > 500000 || peDiControllataOBranchExemption

/-- Passive income categories of c. 4 b). -/
inductive Provento
  | interessi | royalties | dividendiPlusvalenze | leasing | finanziarieAssicurative
  | compravenditaInfragruppoBassoValore | serviziInfragruppoBassoValore | attivo
  deriving DecidableEq

/-- Facts on the controlled entity. -/
structure Controllata where
  /-- current + deferred taxes in its accounts, including the national QDMTT
  share of c. 5 -/
  imposte : Euro
  utileAnteImposte : Euro
  bilancioRevisionato : Bool
  /-- effective foreign tax and virtual Italian tax (Agenzia method) -/
  impostaEsteraEffettiva : Euro
  impostaVirtualeItaliana : Euro
  /-- proceeds by category -/
  proventi : List (Provento × Euro)

/-- @fonte tu_imposte_redditi 186 4 a
ETR = (current + deferred taxes) / pre-tax profit, on audited accounts; if
accounts are not audited, or the ETR is below 15 %, the controller checks
whether the foreign effective tax is «inferiore alla meta'» of the virtual
Italian one.
@fonte tu_imposte_redditi 186 5
The national QDMTT (annex B) due by the controlled entity counts, allocated
by local law or by relevant income share (input in `imposte`).
@parziale the Italian virtual tax method is set by Agenzia measure (input) -/
def condizioneA (c : Controllata) : Bool :=
  let etrSopra15 := c.utileAnteImposte > 0 && 100 * c.imposte ≥ 15 * c.utileAnteImposte
  if c.bilancioRevisionato && etrSopra15 then false
  else 2 * c.impostaEsteraEffettiva < c.impostaVirtualeItaliana

/-- @fonte tu_imposte_redditi 186 4 b
«oltre un terzo dei proventi» falls in the passive categories 1)–7).
@fonte tu_imposte_redditi 186 4
The CFC rule applies when a) and b) hold together. -/
def condizioneB (c : Controllata) : Bool :=
  let tot := somma (c.proventi.map (·.2))
  let passivi := somma ((c.proventi.filter (·.1 != .attivo)).map (·.2))
  3 * passivi > tot

/-- @fonte tu_imposte_redditi 186 6
Simplified option: the ETR is deemed ≥ 15 % if the controller pays 15 % of the
net accounting profit (before taxes, write-downs and provisions), not
deductible; three-year irrevocable option, tacitly renewed, for all controlled
entities meeting b).
@fonte tu_imposte_redditi 186 7
Only with audited accounts. Returns the amount payable under the option. -/
def impostaSemplificata (utileNetto imposte svalutazioni accantonamenti : Euro) (revisionato : Bool) : Option Euro :=
  if revisionato then some (pct (max 0 (utileNetto + imposte + svalutazioni + accantonamenti)) 15 100) else none

/-- @fonte tu_imposte_redditi 186 8
Not applicable if the controller proves «un'attivita' economica effettiva,
mediante l'impiego di personale, attrezzature, attivi e locali» (ruling
possible; for cooperative-compliance taxpayers regardless of a) and b)).
@fonte tu_imposte_redditi 186 15
With a positive ruling the exemption need not be proved again in audits. -/
def applica (c : Controllata) (opzioneSemplificata esimente : Bool) : Bool :=
  !esimente && condizioneB c && (!opzioneSemplificata && condizioneA c)

/-- @fonte tu_imposte_redditi 186 9
Income imputed in the controller's period in progress at the CFC's year end,
pro rata of profit participation (to resident intermediate holders pro rata).
@fonte tu_imposte_redditi 186 10
Income computed under IRES rules except artt. 95 c. 4, 301 and art. 49 TU
adempimenti.
@fonte tu_imposte_redditi 186 11
Separate taxation at the controller's average rate, «non inferiore
all'aliquota ordinaria» IRES.
@fonte tu_imposte_redditi 186 12
Foreign taxes and the QDMTT are credited under art. 185.
Returns the CFC tax due. Rates in basis points. -/
def impostaCfc (redditoCfc : Euro) (quotaUtili : Quota) (aliquotaMediaBp : Int) (imposteEstereEQdmtt : Euro) : Euro :=
  let imputato := applicaQuota redditoCfc quotaUtili
  let aliquota := max aliquotaMediaBp 2400
  max 0 (imputato * aliquota / 10000 - imposteEstereEQdmtt)

/-- @fonte tu_imposte_redditi 186 13
Distributed profits are not taxed up to the income already taxed under c. 11
(not for foreign OICR, where the tax paid increases the cost of the units);
foreign taxes on such profits are creditable up to the c. 11 tax net of c. 12
credits. Returns (taxable dividend, increase of cost for OICR). -/
def dividendo (utili redditiGiaTassati impostaPagata : Euro) (oicr : Bool) : Euro × Euro :=
  if oicr then (utili, impostaPagata) else (max 0 (utili - redditiGiaTassati), 0)

/-- @fonte tu_imposte_redditi 186 14
Before an assessment the Agenzia must give «novanta giorni» to prove the
exemption and motivate rejection; holdings in CFCs meeting a) and b) must be
reported in the return unless the rule was applied or a ruling disapplied
it. -/
def obbligoSegnalazione (c : Controllata) (applicata interpelloFavorevole : Bool) : Bool :=
  condizioneA c && condizioneB c && !applicata && !interpelloFavorevole

def terminePerProve : Nat := 90

end A186

end LeanLeggi.Codice.ImposteRedditi.ParteB
