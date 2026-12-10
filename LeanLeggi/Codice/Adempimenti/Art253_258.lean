import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 253–258
Income tax assessment: natural persons (analytic and synthetic), business
income from accounts, entities, presumed distributions, tax consolidation,
ex officio assessment.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 253 — Persone fisiche -/

/-- @fonte tu_adempimenti 253 1
Rectification when declared total income is below actual income, or
deductions from income or from tax claimed do not exist or are not due. -/
def rettificaPersonaFisica (dichiarato effettivo deduzioniDichiarate deduzioniSpettanti
    detrazioniDichiarate detrazioniSpettanti : Euro) : Bool :=
  dichiarato < effettivo || deduzioniDichiarate > deduzioniSpettanti ||
  detrazioniDichiarate > detrazioniSpettanti

/-- @fonte tu_adempimenti 253 2
One act for IRPEF, but with analytic reference to each category of art. 6
TU redditi: the act lists the adjustment per category. -/
def attoUnico (rettifichePerCategoria : List (Categoria × Euro)) : Euro × List (Categoria × Euro) :=
  (rettifichePerCategoria.foldl (fun s p => s + p.2) 0, rettifichePerCategoria)

/-- Kinds of evidence. -/
inductive Prova
  | dichiarazione | anniPrecedenti | datiArt252
  | presunzioneSemplice (grave preciso concordante : Bool)
  | presunzioneSemplicissima
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 253 3
Incompleteness, falsity or inaccuracy may be inferred from the return,
from earlier returns, from art. 252 data, also by simple presumptions «purche'
… gravi, precise e concordanti». -/
def provaAmmessaAnalitico : Prova → Bool
  | .presunzioneSemplice g p c => g && p && c
  | .presunzioneSemplicissima => false
  | _ => true

/-- Facts for the synthetic determination. -/
structure Sintetico where
  dichiarato : Euro
  /-- income inferred from expenses of the period (c. 4) or from the DM
  indices of spending capacity (c. 5) -/
  accertabile : Euro
  /-- annual assegno sociale -/
  assegnoSociale : Euro
  /-- c. 6 a): expenses financed by other-period, exempt, withheld or excluded income, or by others -/
  finanziamentoAltriRedditi : Euro
  /-- c. 6 b): proven different amount of the expenses (reduction) -/
  minoriSpese : Euro
  /-- c. 6 c): savings of earlier years used -/
  risparmioPregresso : Euro

/-- @fonte tu_adempimenti 253 6
Synthetic determination only if assessable income exceeds the declared by
at least one fifth and, in any case, by at least ten times the annual
assegno sociale. -/
def sinteticoAmmesso (s : Sintetico) : Bool :=
  let eccedenza := s.accertabile - s.dichiarato
  5 * eccedenza ≥ s.dichiarato && eccedenza ≥ 10 * s.assegnoSociale

/-- @fonte tu_adempimenti 253 4
@fonte tu_adempimenti 253 5
@fonte tu_adempimenti 253 6 a
@fonte tu_adempimenti 253 6 b
@fonte tu_adempimenti 253 6 c
The office «puo' sempre» determine total income synthetically from
expenses of any kind in the period (c. 4) or from DM indices of spending
capacity (c. 5, biennial DM); the taxpayer may prove a) other financing,
b) different amounts, c) savings of earlier years. Returns the synthetic
income after the taxpayer's proofs, if admissible. -/
def redditoSintetico (s : Sintetico) : Option Euro :=
  if sinteticoAmmesso s then
    some (max s.dichiarato (s.accertabile - s.finanziamentoAltriRedditi - s.minoriSpese - s.risparmioPregresso))
  else none

theorem sintetico_soglia :
    sinteticoAmmesso ⟨2000000, 2500000, 60000, 0, 0, 0⟩ = false := by decide

/-- @fonte tu_adempimenti 253 7
Before a synthetic assessment the office must invite the taxpayer to
appear (in person or through a representative) and then start the
accertamento con adesione (art. 349). -/
def sinteticoProceduraRegolare (invitoComparizione avvioAdesione : Bool) : Bool :=
  invitoComparizione && avvioAdesione

/-- @fonte tu_adempimenti 253 8
@fonte tu_adempimenti 258 4
From synthetically determined income only the art. 10 TU redditi charges are
deductible; tax deductions for charges borne are allowed. -/
def imponibileSintetico (sintetico oneriArt10 : Euro) : Euro := max 0 (sintetico - oneriArt10)

/-! ## Art. 254 — Scritture contabili -/

/-- Grounds for analytic rectification of business income (c. 1). -/
structure FattiAnalitico where
  difformitaBilancio : Bool           -- a)
  erroreCapoVITUIR : Bool             -- b)
  provaCertaDiretta : Bool            -- c) verbali, questionari, documents, others' returns
  daIspezioneScritture : Bool         -- d)
  presunzioniGPC : Bool               -- d) second period

/-- @fonte tu_adempimenti 254 1 a
@fonte tu_adempimenti 254 1 b
@fonte tu_adempimenti 254 1 c
@fonte tu_adempimenti 254 1 d
Analytic rectification of individual business income in cases a)–d);
undeclared assets / non-existent liabilities may be inferred from grave,
precise and concordant simple presumptions. -/
def rettificaAnalitica (f : FattiAnalitico) : Bool :=
  f.difformitaBilancio || f.erroreCapoVITUIR || f.provaCertaDiretta || f.daIspezioneScritture ||
  f.presunzioniGPC

/-- Grounds for inductive assessment (c. 2). -/
structure FattiInduttivo where
  redditoNonIndicato : Bool                  -- a)
  scrittureNonTenuteOSottratte : Bool        -- b)
  forzaMaggiore : Bool                       -- b)
  irregolaritaGraviNumeroseRipetute : Bool   -- c)
  /-- c): warehouse errors within normal tolerances do not count -/
  soloErroriMagazzinoInTolleranza : Bool
  inottemperanzaInviti : Bool                -- d)

/-- @fonte tu_adempimenti 254 2 a
@fonte tu_adempimenti 254 2 b
@fonte tu_adempimenti 254 2 c
@fonte tu_adempimenti 254 2 d
Inductive assessment (disregarding accounts, presumptions without the GPC
requirements) when: a) income not declared; b) mandatory records not kept,
withheld, or unavailable by force majeure; c) omissions or irregularities so
serious, numerous and repeated as to make the accounts unreliable
(warehouse records within tolerance are not irregular); d) invitations
under art. 159 c. 2 c)–f) ignored. -/
def accertamentoInduttivo (f : FattiInduttivo) : Bool :=
  f.redditoNonIndicato || f.scrittureNonTenuteOSottratte || f.forzaMaggiore ||
  (f.irregolaritaGraviNumeroseRipetute && !f.soloErroriMagazzinoInTolleranza) ||
  f.inottemperanzaInviti

/-- @fonte tu_adempimenti 254 3
cc. 1–2 also apply to minor businesses and professionals (accounts of
artt. 23 and 26); for art. 23 c. 4 subjects that did not keep the accounts
of its cc. 1–2, income is always determined under c. 2. -/
def metodoMinori (soggettoArt23c4 adempimentiContabili : Bool) (f : FattiInduttivo) : Bool :=
  (soggettoArt23c4 && !adempimentiContabili) || accertamentoInduttivo f

/-! ## Art. 255 -/

/-- @fonte tu_adempimenti 255 1
Positive components directly related to non-deducted expenses for goods or
services not actually exchanged do not form the assessed income, within the
non-deducted amount. Returns the positive component excluded. -/
def positiviEsclusi (positiviAfferenti negativiNonAmmessi : Euro) : Euro :=
  min positiviAfferenti negativiNonAmmessi

/-! ## Art. 256 — Soggetti diversi dalle persone fisiche -/

/-- Kind of partnership (c. 2). -/
inductive TipoSocietaPersone | sncSasEquiparate | sempliciEquiparate
  deriving DecidableEq, Repr

/-- Rules applied to the rectification. -/
inductive RegolaRettifica | art254Impresa | art253PersoneFisiche
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 256 1
IRES rectification: one act, unitary reference to total taxable income but
keeping land income separate; art. 254 rules on business income apply. -/
def rettificaIres (redditoComplessivo redditiFondiari : Euro) : Euro × Euro :=
  (redditoComplessivo, redditiFondiari)

/-- @fonte tu_adempimenti 256 2
Art. 5 partnerships: one act for the partners' taxes; c. 1 rules for snc,
sas and similar; art. 253 rules for società semplici and similar. -/
def regolaSocietaPersone : TipoSocietaPersone → RegolaRettifica
  | .sncSasEquiparate => .art254Impresa
  | .sempliciEquiparate => .art253PersoneFisiche

/-! ## Art. 256-bis — Ristretta base -/

/-- @fonte tu_adempimenti 256-bis 1 a
@fonte tu_adempimenti 256-bis 1 b
For closely held companies, distribution of the assessed profits to the
shareholders is presumed (rebuttable) «esclusivamente» if a) undeclared
unrecorded positive components, or b) non-existent negative components,
are established on certain and precise elements. -/
def presunzioneDistribuzione (ristrettaBase positiviNonContabilizzati negativiInesistenti
    provaContraria : Bool) : Bool :=
  presunzione (ristrettaBase && (positiviNonContabilizzati || negativiInesistenti)) provaContraria

/-- @fonte tu_adempimenti 256-bis 2
Presumed profits are taxable on the shareholders under artt. 49, 70 and 98
TU redditi, pro rata. -/
def utilePresuntoSocio (utile : Euro) (quota : Int × Int) (presunta : Bool) : Euro :=
  if presunta then utile * quota.1 / quota.2 else 0

/-! ## Art. 257 — Consolidato -/

/-- @fonte tu_adempimenti 257 1
@fonte tu_adempimenti 257 4
Own returns of consolidated companies and the parent: office competent at
the filing date; the consolidated return and other adjustments: office
competent for the parent at the filing date. -/
def ufficioConsolidato (dichiarazioneConsolidato : Bool) (ufficioSocieta ufficioConsolidante : String) : String :=
  if dichiarazioneConsolidato then ufficioConsolidante else ufficioSocieta

/-- @fonte tu_adempimenti 257 2
One act notified to both the subsidiary and the parent, determining the
higher tax on the global income and penalties; they are necessary joint
parties; payment by either extinguishes the debt. -/
def estinzioneAttoUnico (pagatoConsolidata pagatoConsolidante dovuto : Euro) : Bool :=
  pagatoConsolidata + pagatoConsolidante ≥ dovuto

/-- @fonte tu_adempimenti 257 3
The parent may ask, within the appeal term, that unused consolidated losses
be set against the higher income up to their amount; the appeal term is
suspended for sixty days for both; the office recalculates within sixty
days of the application. Returns (residual higher income, losses used,
suspension days). -/
def scomputoPerditeConsolidato (maggioreImponibile perditeNonUtilizzate : Euro) (istanza : Bool) :
    Euro × Euro × Nat :=
  if istanza then
    let usate := min maggioreImponibile perditeNonUtilizzate
    (maggioreImponibile - usate, usate, 60)
  else (maggioreImponibile, 0, 0)

/-- @fonte tu_adempimenti 257 5
Until the art. 293 term, the assessment of the global income may be
supplemented or increased by new notices on the results of cc. 1–4 checks. -/
def integrazioneConsolidatoAmmessa (oggi termineArt293 : Data) : Bool := Data.le oggi termineArt293

/-! ## Art. 258 — Accertamento d'ufficio -/

/-- @fonte tu_adempimenti 258 1
Ex officio assessment when the return is omitted or null (parte I, titolo
III, capo I). -/
def accertamentoDUfficio (omessa nulla : Bool) : Bool := omessa || nulla

/-- @fonte tu_adempimenti 258 2
In those cases income is determined on any data, also with presumptions
lacking the art. 253 c. 3 requirements, disregarding the return and the
accounts even if regular. -/
def provaAmmessaDUfficio (_ : Prova) : Bool := true

/-- @fonte tu_adempimenti 258 3
Land income «in ogni caso» on cadastral results. -/
def redditoFondiarioDUfficio (catastale _dichiarato : Euro) : Euro := catastale

end LeanLeggi.Codice.Adempimenti.ParteB
