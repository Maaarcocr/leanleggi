import LeanLeggi.Codice.ImposteRedditi.Art173
/-!
# TU imposte sui redditi (D.Lgs. 117/2026): artt. 174–182
Contributions, share exchanges, professional reorganisations, intra-group
losses, liquidation.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 174 — Applicazione analogica -/
namespace A174

/-- @fonte tu_imposte_redditi 174 1
Artt. 172 and 173 apply, as far as applicable, to mergers and demergers «di
enti diversi dalle societa'». -/
def applicaArtt172_173 (fusioneOScissione : Bool) : Bool := fusioneOScissione

end A174

/-! ## Art. 175 — Conferimenti di partecipazioni di controllo o di collegamento -/
namespace A175

/-- @fonte tu_imposte_redditi 175 1
For contributions of control or associate holdings between residents in
business, the realisation value is the value booked by the contributor for
the shares received or, if higher, the value booked by the recipient for the
holdings contributed (pex cases apart).
@fonte tu_imposte_redditi 175 2
Also when lower than the tax cost; but if lower than normal value too, the
realisation value is the lower of tax cost and normal value.
@fonte tu_imposte_redditi 175 3
Not when non-pex holdings are exchanged for holdings that are pex-eligible
(ignoring art. 96 c. 1 a)): then normal value (art. 9). -/
def valoreRealizzo (valoreConferente valoreConferitario costoFiscale valoreNormale : Euro)
    (scambioNonPexContraPex : Bool) : Euro :=
  if scambioNonPexContraPex then valoreNormale
  else
    let v := max valoreConferente valoreConferitario
    if v < costoFiscale && v < valoreNormale then min costoFiscale valoreNormale else v

theorem realizzo_sotto_costo : valoreRealizzo 50 60 100 80 false = 80 := by decide

end A175

/-! ## Art. 176 — Conferimenti di aziende -/
namespace A176

/-- @fonte tu_imposte_redditi 176 1
Contributions of businesses between residents «non costituiscono realizzo»;
the contributor takes the business's last tax value for the shares received;
the recipient steps into its tax position (goodwill included), with a
reconciliation schedule.
@fonte tu_imposte_redditi 176 2
Also if contributor or recipient is non-resident, for businesses in Italy.
@fonte tu_imposte_redditi 176 3
For a sole trader's only business, later sale of the shares follows artt. 76
c. 1 d) and 77, with cost = last tax value of the business.
Returns (gain realised, cost of shares received). -/
def conferimentoNeutrale (ultimoValoreFiscaleAzienda : Euro) (aziendaInItalia : Bool) : Option (Euro × Euro) :=
  if aziendaInItalia then some (0, ultimoValoreFiscaleAzienda) else none

/-- @fonte tu_imposte_redditi 176 4
The recipient may opt (in the return of the year) for a substitute tax on
the higher book values of tangible and intangible fixed assets: «18 e … 3 per
cento» (IRES and IRAP, plus surcharges and the regional IRAP differentials);
if sold before the third period after the option, the cost is reduced and the
tax credited; values recognised from the option period; paid in one
instalment by the balance deadline. Returns (IRES-substitute, IRAP-substitute). -/
def impostaSostitutiva (maggioriValori : Euro) (maggiorazioniIrapBp : Int) : Euro × Euro :=
  (pct maggioriValori 18 100, pct maggioriValori (300 + maggiorazioniIrapBp) 10000)

/-- Recapture on early sale (c. 4 second period): returns (cost used for the
gain, substitute tax credited). -/
def realizzoAnticipato (costoAffrancato maggioriValori maggiorAmmortamento impostaVersata : Euro)
    (periodiDallOpzione : Nat) : Euro × Euro :=
  if periodiDallOpzione < 3 then (costoAffrancato - maggioriValori - maggiorAmmortamento, impostaVersata)
  else (costoAffrancato, 0)

/-- @fonte tu_imposte_redditi 176 5
For art. 10-bis l. 212/2000, a neutral or substitute-tax contribution followed
by the sale of the shares with pex (art. 96 or 69) «non rileva». -/
def abusivo (_conferimentoESuccessivaCessione : Bool) : Bool := false

/-- @fonte tu_imposte_redditi 176 6
The recipient holds the business also for the contributor's period; shares
received (or in art. 188 operations) are financial fixed assets where the
business or the exchanged holdings were. -/
def periodoPossesso (possessoConferente possessoConferitaria : Nat) : Nat :=
  possessoConferente + possessoConferitaria

/-- @fonte tu_imposte_redditi 176 7
The tax-suspended excess of old art. 109 c. 4 b) TUIR relating to the
business is not taxed on the contributor and passes to the recipient if it
sets up the suspension constraint. Returns the amount taxed on the
contributor. -/
def eccedenzaSospesa (eccedenza : Euro) (vincoloIstituito : Bool) : Euro :=
  if vincoloIstituito then 0 else eccedenza

/-- @fonte tu_imposte_redditi 176 8
Art. 173 c. 10 applies to the recipient as beneficiary, with net equity from
the last accounts before the contribution. -/
def perditeConferitaria (p : A172.Perdite) : Euro := A173.perditeRiportabili p none

end A176

/-! ## Art. 177 — Scambi di partecipazioni -/
namespace A177

/-- @fonte tu_imposte_redditi 177 1
A share exchange by which an art. 82 c. 1 a), b) company acquires or
increases control of another, giving its own shares, «non da' luogo a
componenti positivi o negativi» if the cost of the shares given passes to
those received; cash adjustments are income (pex art. 96 or art. 69 apart).
Returns (income, cost of shares received). -/
def permuta (costoDate conguaglio : Euro) (costoTrasferito : Bool) : Option (Euro × Euro) :=
  if costoTrasferito then some (conguaglio, costoDate) else none

/-- @fonte tu_imposte_redditi 177 2
Contributions by which the recipient acquires or increases control: the
realisation value is the net-equity increase of the recipient; also below
tax cost, but if below normal value too, the lower of cost and normal value;
@fonte tu_imposte_redditi 177 2 a
if normal value < realisation value, the loss deductible is cost − realisation
value;
@fonte tu_imposte_redditi 177 2 b
if normal value > realisation value, cost − normal value.
Returns (realisation value, deductible loss). -/
def conferimentoControllo (incrementoPN costoFiscale valoreNormale : Euro) (pex : Bool) : Euro × Euro :=
  let r := if incrementoPN < costoFiscale && incrementoPN < valoreNormale then min costoFiscale valoreNormale
           else incrementoPN
  let minus :=
    if pex || r ≥ costoFiscale then 0
    else if valoreNormale < r then costoFiscale - r else costoFiscale - valoreNormale
  (r, max 0 minus)

/-- Facts for c. 3 (qualified holdings without control). -/
structure Qualificata where
  quotata : Bool
  /-- voting rights and capital share in basis points -/
  votiBp : Nat
  capitaleBp : Nat
  /-- b) recipient owned only by the contributor (and family, art. 5 c. 5) -/
  conferitariaUnipersonale : Bool

/-- @fonte tu_imposte_redditi 177 3
C. 2 applies without control if both:
@fonte tu_imposte_redditi 177 3 a
votes over 2 % / 20 % or capital over 5 % / 25 % (listed / other);
@fonte tu_imposte_redditi 177 3 b
recipient wholly owned by the contributor (with family members). -/
def qualificata (q : Qualificata) : Bool :=
  (q.votiBp > (if q.quotata then 200 else 2000) || q.capitaleBp > (if q.quotata then 500 else 2500)) &&
    q.conferitariaUnipersonale

/-- @fonte tu_imposte_redditi 177 4
For unlisted holding companies (art. 161 c. 1 b), c) 1)), the c. 3 thresholds
must be met by the holdings (direct or via controlled holding companies) whose
book value exceeds half of all holdings, with demultiplication. -/
def soglieHolding (valoreQualificate valoreTotale : Euro) : Bool := 2 * valoreQualificate > valoreTotale

/-- @fonte tu_imposte_redditi 177 5
After a c. 3 contribution, the recipient's art. 96 c. 1 a) holding period is
extended «fino al sessantesimo mese precedente». Returns months required. -/
def mesiPossessoPex (conferimentoComma3 : Bool) : Nat := if conferimentoComma3 then 60 else 12

/-- @fonte tu_imposte_redditi 177 6
Art. 175 c. 3 applies (non-pex for pex exchanges: normal value). -/
def valoreRealizzoScambio (incrementoPN costoFiscale valoreNormale : Euro) (nonPexContraPex : Bool) : Euro :=
  if nonPexContraPex then valoreNormale else (conferimentoControllo incrementoPN costoFiscale valoreNormale false).1

end A177

/-! ## Art. 178 — Operazioni straordinarie e attività professionali -/
namespace A178

inductive Operazione
  /-- c. 1: contribution of a professional practice into an STP (l. 183/2011) -/
  | conferimentoSTP
  /-- c. 2 a) into other regulated professional companies -/
  | a_altreSocietaProfessionali
  /-- c. 2 b) into professional associations / società semplici -/
  | b_associazioni
  /-- c. 2 c) transformations, mergers, demergers among them -/
  | c_operazioniTraStudi
  /-- c. 2 d) transfer of the practice by death or gift -/
  | d_successioneDonazione
  | altra
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 178 1
Contributing an organised professional practice (clients included) to an
STP «non costituiscono realizzo»; shares received take the net tax values; the
recipient steps in, with reconciliation schedule.
@fonte tu_imposte_redditi 178 2 a
@fonte tu_imposte_redditi 178 2 b
@fonte tu_imposte_redditi 178 2 c
@fonte tu_imposte_redditi 178 2 d
Also for these operations.
@fonte tu_imposte_redditi 178 3
Also when, within five years of the succession, the heirs' associated practice
ends and only one heir continues. Returns (gain, value of shares received). -/
def neutrale (o : Operazione) (valoriFiscaliAttivita valoriFiscaliPassivita : Euro) : Option (Euro × Euro) :=
  if o == .altra then none else some (0, valoriFiscaliAttivita - valoriFiscaliPassivita)

def proseguimentoErede (anniDallaSuccessione : Nat) (unSoloErede : Bool) : Bool :=
  anniDallaSuccessione ≤ 5 && unSoloErede

/-- @fonte tu_imposte_redditi 178 4
On passing from self-employment (art. 56) to business income (artt. 65, 92),
or vice versa, items already taxed under the former regime do not count again;
art. 170 cc. 3–4 apply, also to mergers and demergers. Returns the amount to
include in the new regime. -/
def componenteNelNuovoRegime (importo giaConcorso : Euro) : Euro := importo - giaConcorso

/-- @fonte tu_imposte_redditi 178 5
For art. 10-bis l. 212/2000 these operations and the later sale of the shares
«non rilevano». -/
def abusivo (_operazione : Operazione) : Bool := false

end A178

/-! ## Art. 179 — Riporto delle perdite infragruppo -/
namespace A179

/-- @fonte tu_imposte_redditi 179 1
The limits of artt. 93 c. 3, 172 cc. 7–8, 173 c. 10, 176 c. 8 do not apply
within a group (control art. 2359 c. 1 n. 1 and c. 2 c.c., one controls the
others or all are controlled by the same subject), only for losses of periods
in which the companies were already in the group, or earlier losses that
already passed those limits on entry or later.
@fonte tu_imposte_redditi 179 3
Also for carried-forward interest (art. 105 c. 5) and excess ACE. -/
def limitiDisapplicati (stessoGruppo : Bool) (periodoPerdita periodoIngressoGruppo : Nat)
    (giaSottopostaAiLimiti : Bool) : Bool :=
  stessoGruppo && (periodoPerdita ≥ periodoIngressoGruppo || giaSottopostaAiLimiti)

/-- @fonte tu_imposte_redditi 179 2
The decree defines group membership periods and coordination, «precisando, in
ogni caso, che»:
@fonte tu_imposte_redditi 179 2 b
1) losses that passed the limits count as formed at entry or at the merger;
2) the oldest losses are used first; 3) losses exceeding net equity are deemed
formed first by losses other than this article's.
@fonte tu_imposte_redditi 179 2 a
@parziale group-period criteria are left to the decree
Returns the order of use (oldest first) of losses by period. -/
def ordineUtilizzo (perdite : List (Nat × Euro)) : List (Nat × Euro) :=
  perdite.mergeSort fun a b => a.1 ≤ b.1

end A179

/-! ## Art. 180 — Liquidazione ordinaria -/
namespace A180

/-- @fonte tu_imposte_redditi 180 1
Income from the start of the year to the start of liquidation is computed on
a separate P&L (art. 75 if applicable), matching the art. 2277 c.c. account;
for sole traders the start date is the one declared under art. 68 TU IVA. -/
def inizioLiquidazione (impresaIndividuale : Bool) (dataDichiarataIva dataDeliberaOAltro : Giorno) : Giorno :=
  if impresaIndividuale then dataDichiarataIva else dataDeliberaOAltro

/-- @fonte tu_imposte_redditi 180 2
Sole traders, snc and sas: liquidation income from the final balance sheet
(also under art. 75);
@fonte tu_imposte_redditi 180 2 a
if longer than the starting year, each intermediate year's income (net of
earlier liquidation losses) is taxed on the owner, family members or partners;
@fonte tu_imposte_redditi 180 2 b
if it lasts no more than three years: 1) income can be re-determined backwards
offsetting residual losses; 2) separate taxation (artt. 19, 23) may be asked;
@fonte tu_imposte_redditi 180 2 c
a final loss follows art. 8.
@fonte tu_imposte_redditi 180 3
IRES companies: final balance; intermediate years taxed on their accounts net
of previous losses (also pre-liquidation); if it lasts no more than five years
the income can be re-determined backwards.
Returns whether backward re-determination is allowed. -/
def rideterminazioneAmmessa (societaIres : Bool) (eserciziDurata : Nat) : Bool :=
  eserciziDurata ≤ (if societaIres then 5 else 3)

/-- Backward re-determination: starting from the last year, each year's income
is reduced by the residual losses (positive incomes, negative = loss). -/
def ridetermina (redditi : List Euro) : List Euro :=
  let step := fun (acc : List Euro × Euro) (r : Euro) =>
    let (out, perdite) := acc
    if r < 0 then (0 :: out, perdite - r)
    else let u := min r perdite; ((r - u) :: out, perdite - u)
  (redditi.reverse.foldl step ([], 0)).1

theorem ridetermina_esempio : ridetermina [100, 50, -120] = [30, 0, 0] := by decide

end A180

/-! ## Art. 181 — Liquidazione giudiziale e coatta -/
namespace A181

/-- @fonte tu_imposte_redditi 181 1
Income from the start of the year to the declaration/order is computed on the
receiver's balance sheet; for sole traders, snc, sas it is taxed on the
owner, family or partners in the period of the declaration. -/
def periodoImputazione (periodoDichiarazione : Nat) : Nat := periodoDichiarazione

/-- @fonte tu_imposte_redditi 181 2
Income over the whole procedure «e' costituito dalla differenza tra il residuo
attivo e il patrimonio netto … all'inizio del procedimento», at tax values;
net equity is nil if liabilities ≥ assets.
@fonte tu_imposte_redditi 181 3
For sole traders, snc and sas, decreased by the proceeds of personal assets
and increased by personal debts paid by the receiver; taxed on the owner or
partners in the closing period (losses: art. 8); assets outside the
procedure (art. 146 CCII) keep their own obligations. -/
def redditoProcedura (residuoAttivo attivitaIniziali passivitaIniziali : Euro)
    (personaleOSocPersone : Bool) (cessioniBeniPersonali debitiPersonaliPagati : Euro) : Euro :=
  let pn := max 0 (attivitaIniziali - passivitaIniziali)
  let base := residuoAttivo - pn
  if personaleOSocPersone then base - cessioniBeniPersonali + debitiPersonaliPagati else base

end A181

/-! ## Art. 182 — Applicazione analogica -/
namespace A182

/-- @fonte tu_imposte_redditi 182 1
Artt. 180 and 181 apply, as far as applicable, to liquidation of «enti
diversi dalle societa'». -/
def applicaArtt180_181 (liquidazioneEnte : Bool) : Bool := liquidazioneEnte

end A182

end LeanLeggi.Codice.ImposteRedditi.ParteB
