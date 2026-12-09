import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), IRES: artt. 105–108
Interest limitation (ATAD), taxes and contributions.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 105 — Interessi passivi -/
namespace A105

/-- State of the interest-limitation computation for one period. -/
structure Periodo where
  /-- interest expense of the period, incl. capitalised under art. 119 c. 1 b) -/
  interessiPassivi : Euro
  /-- taxable interest income of the period (c. 3) -/
  interessiAttivi : Euro
  /-- interest income carried forward (c. 6) -/
  attiviRiportati : Euro
  /-- non-deducted interest expense carried forward (c. 5) -/
  passiviRiportati : Euro
  /-- ROL of the period (c. 4) -/
  rol : Euro
  /-- 30 % ROL carried forward from previous periods, oldest first, with age
  in periods (c. 7: up to five) -/
  rolRiportato : List (Nat × Euro)

/-- @fonte tu_imposte_redditi 105 4
«Per risultato operativo lordo della gestione caratteristica si intende la
differenza tra il valore e i costi della produzione di cui all'articolo 2425
… lettere A) e B), con esclusione delle voci di cui al numero 10), lettere a)
e b), e dei canoni di locazione finanziaria di beni strumentali», at tax
values (IAS: corresponding items). -/
def rol (valoreProduzione costiProduzione ammortamenti canoniLeasing : Euro) : Euro :=
  valoreProduzione - (costiProduzione - ammortamenti - canoniLeasing)

/-- 30 % of ROL usable from carry-forwards, only those within five periods. -/
def rolRiportabileUtile (r : List (Nat × Euro)) : Euro := somma ((r.filter (·.1 ≤ 5)).map (·.2))

/-- @fonte tu_imposte_redditi 105 1 a
interest expense is deductible up to interest income of the period
@fonte tu_imposte_redditi 105 1 b
and interest income carried forward under c. 6
@fonte tu_imposte_redditi 105 2
«L'eccedenza … e' deducibile nel limite … tra il 30 per cento del risultato
operativo lordo … del periodo d'imposta e il 30 per cento del [ROL] riportato
da periodi d'imposta precedenti»; the current 30 % is used first, then the
carried-forward one from the oldest.
Returns the deductible interest (of the period and carried forward). -/
def deducibile (p : Periodo) : Euro :=
  let totPassivi := p.interessiPassivi + p.passiviRiportati
  let attivi := p.interessiAttivi + p.attiviRiportati
  let eccedenza := max 0 (totPassivi - attivi)
  let capienzaRol := pct (max 0 p.rol) 30 100 + rolRiportabileUtile p.rolRiportato
  min totPassivi attivi + min eccedenza capienzaRol

/-- @fonte tu_imposte_redditi 105 5
Non-deducted interest is deducted in later periods for the positive difference
between a) interest income plus 30 % ROL of that period and b) its interest
expense.
@fonte tu_imposte_redditi 105 5 a
@fonte tu_imposte_redditi 105 5 b
Returns the carried-forward interest still non-deducted at the end. -/
def passiviDaRiportare (p : Periodo) : Euro :=
  max 0 (p.interessiPassivi + p.passiviRiportati - deducibile p)

/-- @fonte tu_imposte_redditi 105 6
If interest income exceeds expense of the period plus carried-forward
expense, «l'eccedenza puo' essere riportata nei periodi d'imposta
successivi». -/
def attiviDaRiportare (p : Periodo) : Euro :=
  max 0 (p.interessiAttivi + p.attiviRiportati - p.interessiPassivi - p.passiviRiportati)

/-- @fonte tu_imposte_redditi 105 7
If 30 % of ROL exceeds the c. 2 excess plus the carried-forward expense, the
surplus «puo' essere portata a incremento del risultato operativo lordo dei
successivi cinque periodi d'imposta». -/
def rolDaRiportare (p : Periodo) : Euro :=
  let eccedenza := max 0 (p.interessiPassivi - p.interessiAttivi - p.attiviRiportati)
  max 0 (pct (max 0 p.rol) 30 100 - eccedenza - p.passiviRiportati)

theorem esempio_rol :
    deducibile ⟨200, 50, 0, 0, 300, []⟩ = 140 ∧ passiviDaRiportare ⟨200, 50, 0, 0, 300, []⟩ = 60 := by decide

/-- Facts on a long-term public infrastructure project loan, cc. 8–11. -/
structure Infrastruttura where
  /-- a) loan for a long-term public infrastructure project (Parte V d.lgs.
  50/2016, c. 11 a)), not secured by other assets of the operator or by third
  parties (c. 11 b): for a project company any guarantee is allowed) -/
  prestitoNonGarantitoAltrimenti : Bool
  societaDiProgetto : Bool
  /-- b) operator tax resident in the EU -/
  gestoreUE : Bool
  /-- c) project assets in the EU -/
  beniUE : Bool

/-- @fonte tu_imposte_redditi 105 8
Cc. 1–7 do not apply to interest with all of a), b), c).
@fonte tu_imposte_redditi 105 8 a
@fonte tu_imposte_redditi 105 8 b
@fonte tu_imposte_redditi 105 8 c
@fonte tu_imposte_redditi 105 11 a
@fonte tu_imposte_redditi 105 11 b
For a project company set up for segregation, interest on its loans is fully
deductible «anche qualora assistiti da garanzie diverse» (Parti III–V d.lgs.
50/2016). -/
def esclusoInfrastruttura (i : Infrastruttura) : Bool :=
  (i.prestitoNonGarantitoAltrimenti || i.societaDiProgetto) && i.gestoreUE && i.beniUE

/-- @fonte tu_imposte_redditi 105 9
Excluded interest: with segregation or project-only repayment, the interest
on those loans; otherwise total interest × project revenues (or WIP increase)
/ total revenues. -/
def interessiInfrastruttura (segregazione : Bool) (interessiPrestitiProgetto interessiTotali
    ricaviProgetto ricaviTotali : Euro) : Euro :=
  if segregazione then interessiPrestitiProgetto
  else if ricaviTotali = 0 then 0 else interessiTotali * ricaviProgetto / ricaviTotali

/-- @fonte tu_imposte_redditi 105 10
«il risultato operativo lordo … e' determinato senza tenere conto del valore e
dei costi della produzione afferenti al progetto». -/
def rolSenzaProgetto (rolTotale valoreProgetto costiProgetto : Euro) : Euro :=
  rolTotale - (valoreProgetto - costiProgetto)

/-- Sector for cc. 12–18. -/
inductive Settore
  /-- financial intermediaries other than SGR and SIM -/
  | intermediario
  /-- insurers and parents of insurance groups -/
  | assicurazione
  /-- SGR of common funds and SIM (d.lgs. 58/1998): financial intermediaries
  too, with the 96 % cap of c. 13 -/
  | sgrOSim
  | altro
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 105 12
«Le disposizioni dei commi da 1 a 7 non si applicano agli intermediari
finanziari, alle imprese di assicurazione nonche' alle societa' capogruppo di
gruppi assicurativi.» SGR and SIM are financial intermediaries (c. 16 «a
eccezione di quelli indicati nel comma 13, primo periodo» confirms they are
among them), so they too are outside cc. 1–7 and fall under c. 13. -/
def applicaRol (s : Settore) : Bool := s == .altro

/-- @fonte tu_imposte_redditi 105 13
Insurers, insurance-group parents, SGR and SIM deduct interest «nei limiti del
96 per cento del loro ammontare».
@fonte tu_imposte_redditi 105 16 a
Financial intermediaries: 96 % for the period after the one at 31.12.2025,
@fonte tu_imposte_redditi 105 16 b
97 % (after 31.12.2026),
@fonte tu_imposte_redditi 105 16 c
98 % (after 31.12.2027),
@fonte tu_imposte_redditi 105 16 d
99 % (after 31.12.2028). From the period after 31.12.2029 no cap is stated.
`anno` = calendar year of the period. Returns the deductible part. -/
def deducibileFinanziari (s : Settore) (anno : Nat) (interessi : Euro) : Euro :=
  match s with
  | .assicurazione | .sgrOSim => pct interessi 96 100
  | .intermediario =>
    if anno = 2026 then pct interessi 96 100
    else if anno = 2027 then pct interessi 97 100
    else if anno = 2028 then pct interessi 98 100
    else if anno = 2029 then pct interessi 99 100
    else interessi
  | .altro => interessi

/-- @fonte tu_imposte_redditi 105 13
In the national tax group, intra-group interest of the c. 13 subjects is fully
deductible up to the interest those subjects accrue to outsiders; the parent
takes it as a downward adjustment in the group return (art. 131).
@fonte tu_imposte_redditi 105 17
The same second period applies to the intermediaries of c. 16.
Returns the extra deduction in the group return. -/
def recuperoConsolidato (interessiInfragruppoIndeducibili interessiVersoTerzi : Euro) : Euro :=
  min interessiInfragruppoIndeducibili interessiVersoTerzi

/-- @fonte tu_imposte_redditi 105 14
In the national tax group, a member's excess non-deductible interest (not
from before entry) reduces group income up to other members' ROL surplus
(a)) or excess interest income (b)), both not from before entry. -/
def compensazioneGruppo (eccedenzaPassivi rolEccedenteAltri attiviEccedentiAltri : Euro) : Euro :=
  min eccedenzaPassivi (rolEccedenteAltri + attiviEccedentiAltri)

/-- @fonte tu_imposte_redditi 105 14 a
@fonte tu_imposte_redditi 105 14 b
Only amounts arisen after entry into the group count. -/
def ammessoInGruppo (periodoFormazione periodoIngresso : Nat) : Bool := periodoFormazione ≥ periodoIngresso

/-- @fonte tu_imposte_redditi 105 15
«Resta ferma l'applicazione prioritaria delle regole di indeducibilita'
assoluta» of artt. 99 c. 2, 119 c. 8 and 267 c. 1: those interests are removed
before the limitation. -/
def passiviSoggettiALimite (interessi indeducibiliAssoluti : Euro) : Euro := interessi - indeducibiliAssoluti

/-- @fonte tu_imposte_redditi 105 3
The rules cover items «qualificati come tali dai principi contabili» and
confirmed by the decrees of artt. 164–167, arising from a transaction with
financial cause or with a significant financing component; interest income
counts «nella misura in cui sono imponibili»; equity-instrument returns count
if taxable/deductible; for suppliers of the public administration, statutory
late-payment interest (art. 5 d.lgs. 231/2002) counts as income. -/
def interesseRilevante (qualificatoDaiPrincipi causaFinanziaria imponibileODeducibile : Bool) : Bool :=
  qualificatoDaiPrincipi && causaFinanziaria && imponibileODeducibile

/-- Interest income relevant under c. 3. -/
def attiviRilevanti (attiviImponibili moraPA : Euro) (operaConPA : Bool) : Euro :=
  attiviImponibili + (if operaConPA then moraPA else 0)

/-- @fonte tu_imposte_redditi 105 18
For the IRAP of financial intermediaries (art. 6 d.lgs. 446/1997) interest
expense counts «nella misura di cui al comma 16». -/
def interessiIrap (anno : Nat) (interessi : Euro) : Euro := deducibileFinanziari .intermediario anno interessi

/-- @fonte tu_imposte_redditi 105 19 a
@fonte tu_imposte_redditi 105 19 b
@fonte tu_imposte_redditi 105 19 c
@fonte tu_imposte_redditi 105 19 d
Advances for the periods in progress at 31.12.2027–2030: the «imposta del
periodo precedente» is the one that would arise without the c. 16 letter of
that previous period (i.e. with interest fully deductible), and the current
period's letter is ignored. Returns the previous-period tax to use. -/
def impostaPrecedentePerAcconto (annoPeriodo : Nat) (impostaEffettiva impostaConInteressiPieni : Euro) : Euro :=
  if 2027 ≤ annoPeriodo && annoPeriodo ≤ 2030 then impostaConInteressiPieni else impostaEffettiva

end A105

/-! ## Art. 106 — Interessi su finanziamenti ipotecari di immobili locati -/
namespace A106

/-- @fonte tu_imposte_redditi 106 1
Until the reforms proposed by the study commission, interest on mortgage
loans on buildings for rent is not relevant for art. 105 for companies
«che svolgono in via effettiva e prevalente attivita' immobiliare»: assets
mostly at normal value of buildings for rent and «ricavi … per almeno i due
terzi da canoni di locazione o affitto di aziende» mostly made of buildings.
@parziale the commission (deadline 30 June 2008) is spent -/
def immobiliarePrevalente (attivo valoreNormaleImmobiliLocazione ricavi canoni : Euro) : Bool :=
  2 * valoreNormaleImmobiliLocazione > attivo && 3 * canoni ≥ 2 * ricavi

/-- Interest subject to art. 105 after this exclusion. -/
def interessiPerArt105 (immobiliare : Bool) (interessi interessiIpotecariLocazione : Euro) : Euro :=
  if immobiliare then interessi - interessiIpotecariLocazione else interessi

end A106

/-! ## Art. 107 — Interessi sulle liquidazioni IVA trimestrali -/
namespace A107

/-- @fonte tu_imposte_redditi 107 1
«Gli interessi di cui all'articolo 7, comma 3, del [d.P.R.] n. 542 [quarterly
VAT interest] non sono deducibili». -/
def deducibile (_interessiIvaTrimestrale : Euro) : Euro := 0

end A107

/-! ## Art. 108 — Oneri fiscali e contributivi -/
namespace A108

inductive Imposta | sui_redditi | conRivalsa | altra
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 108 1
Income taxes and taxes with recharge (even optional) are not deductible;
«Le altre imposte sono deducibili nell'esercizio in cui avviene il
pagamento.» Returns the deduction in the year (paid amount). -/
def deducibile (i : Imposta) (pagatoNellEsercizio : Euro) : Euro :=
  if i == .altra then pagatoNellEsercizio else 0

/-- @fonte tu_imposte_redditi 108 2
From the period at 31.12.2008, «un importo pari al 10 per cento dell'imposta
regionale sulle attivita' produttive» is deductible, as a flat share relating
to net interest expense (only if there is net interest expense).
@fonte tu_imposte_redditi 108 3
From the period at 31.12.2012, the IRAP on the taxable share of personnel cost
(net of the IRAP deductions listed) is deductible.
Both only for IRAP paid (c. 1 cash basis). -/
def deduzioneIrap (irapPagata irapSuCostoPersonale : Euro) (interessiPassiviNetti : Bool) : Euro :=
  (if interessiPassiviNetti then pct irapPagata 10 100 else 0) + irapSuCostoPersonale

/-- @fonte tu_imposte_redditi 108 4
Provisions for taxes not yet definitively assessed are deductible within the
amount matching returns filed, assessments and tax-court decisions. -/
def accantonamentoImposte (accantonato importoDaDichiarazioniAccertamentiSentenze : Euro) : Euro :=
  min accantonato importoDaDichiarazioniAccertamentiSentenze

/-- @fonte tu_imposte_redditi 108 5
Union and trade association contributions «sono deducibili nell'esercizio in
cui sono corrisposti, se e nella misura in cui sono dovuti, in base a formale
deliberazione». -/
def contributoAssociativo (corrisposto dovutoDaDelibera : Euro) : Euro := min corrisposto dovutoDaDelibera

end A108

end LeanLeggi.Codice.ImposteRedditi.ParteB
