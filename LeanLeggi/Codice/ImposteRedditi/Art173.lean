import LeanLeggi.Codice.ImposteRedditi.Art172
/-!
# TU imposte sui redditi (D.Lgs. 117/2026): art. 173 — Scissione di società
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

namespace A173

/-- @fonte tu_imposte_redditi 173 1
Total or partial demerger «non da' luogo a realizzo ne' a distribuzione di
plusvalenze e minusvalenze» (inventories and goodwill included). -/
def realizzo (_scissione : Bool) : Bool := false

/-- @fonte tu_imposte_redditi 173 2
Surplus or deficit from exchange or cancellation (art. 2506-ter c.c.) is
ignored; higher values from the deficit are not taxable; assets keep the
last tax value, shown in a reconciliation schedule. -/
def valoreFiscaleBeneficiaria (_valoreBilancio ultimoValoreFiscale : Euro) : Euro := ultimoValoreFiscale

/-- @fonte tu_imposte_redditi 173 3
Exchange of holdings is no realisation for the shareholders; cash
adjustments follow art. 49 c. 7 and artt. 69, 96. -/
def conguaglioSoci (conguaglio : Euro) : Euro := conguaglio

/-- @fonte tu_imposte_redditi 173 4
Tax positions of the demerged company (incl. art. 95 c. 4 instalments), as at
the end of its last period before effectiveness, except offsettable tax
excesses and non-incentive refund claims, go to the beneficiaries (and to the
demerged company in a partial demerger) «in proporzione delle rispettive quote
del patrimonio netto contabile trasferite o rimaste», unless linked to
specific assets, in which case they follow them. -/
def quotaPosizione (posizione pnTrasferito pnTotale : Euro) (connessaAElementiTrasferiti : Option Bool) : Euro :=
  match connessaAElementiTrasferiti with
  | some true => posizione
  | some false => 0
  | none => if pnTotale = 0 then 0 else posizione * pnTrasferito / pnTotale

/-- Add `v` to the layer of year `a`, creating it if needed. -/
def aggiungiStrato : List (Nat × Euro) → Nat × Euro → List (Nat × Euro)
  | [], x => [x]
  | y :: ys, x => if y.1 == x.1 then (y.1, y.2 + x.2) :: ys else y :: aggiungiStrato ys x

/-- @fonte tu_imposte_redditi 173 7
«Se gli effetti della scissione sono fatti retroagire a norma del comma 11, per
i beni di cui agli articoli 101 e 103 le disposizioni del comma 4 trovano
applicazione sommando proporzionalmente le voci individuate per periodo di
formazione in capo alla societa' scissa all'inizio del periodo d'imposta alle
corrispondenti voci, ove esistano, all'inizio del periodo medesimo presso le
societa' beneficiarie.» Layers are (year of formation, value); the demerged
company's layers are taken at the beneficiary's c. 4 share
`pnTrasferito / pnTotale` and added year by year to the beneficiary's. -/
def stratiRetrodatazione (stratiScissa stratiBeneficiaria : List (Nat × Euro))
    (pnTrasferito pnTotale : Euro) : List (Nat × Euro) :=
  let quota := stratiScissa.map fun x => (x.1, if pnTotale = 0 then 0 else x.2 * pnTrasferito / pnTotale)
  quota.foldl aggiungiStrato stratiBeneficiaria

theorem strati_esempio :
    stratiRetrodatazione [(2020, 100), (2021, 50)] [(2021, 10)] 1 2 = [(2021, 35), (2020, 50)] := by decide

/-- @fonte tu_imposte_redditi 173 5
Advance-payment obligations (own taxes and withholdings) stay with the
demerged company in a partial demerger, pass to beneficiaries in a total one,
pro rata of net equity. Returns one beneficiary's share. -/
def acconti (accontoTotale pnBeneficiaria pnTotale : Euro) (totale : Bool) : Euro :=
  if !totale || pnTotale = 0 then 0 else accontoTotale * pnBeneficiaria / pnTotale

/-- @fonte tu_imposte_redditi 173 6
Tax value of provisions «si considera gia' dedotto» by beneficiaries (and the
demerged company) pro rata of the related assets received. -/
def fondoGiaDedotto (fondo quotaElementi : Euro) (totaleElementi : Euro) : Euro :=
  if totaleElementi = 0 then 0 else fondo * quotaElementi / totaleElementi

/-- @fonte tu_imposte_redditi 173 8
Partial or non-retroactive demergers into existing companies: tax costs at the
effective date;
@fonte tu_imposte_redditi 173 8 a
inventories received are deemed drawn pro rata from the opening layers and
the year's excess;
@fonte tu_imposte_redditi 173 8 b
depreciation, art. 111 c. 11 costs, multi-year costs and provisions split by
days of possession. Returns the demerged company's share of a yearly quota. -/
def quotaRagguagliata (quotaAnnua : Euro) (giorniPossesso giorniPeriodo : Int) : Euro :=
  if giorniPeriodo = 0 then 0 else quotaAnnua * giorniPossesso / giorniPeriodo

/-- @fonte tu_imposte_redditi 173 9
Tax-suspended reserves must be rebuilt by beneficiaries pro rata (c. 4), or by
those receiving the specific assets; art. 172 cc. 5–6 apply. Returns the
amount taxed on a beneficiary. -/
def riserveSospensione (riservaQuota ricostituita : Euro) (tassabileSoloSeDistribuita : Bool) : Euro :=
  A172.riserveSospensione riservaQuota ricostituita tassabileSoloSeDistribuita

/-- @fonte tu_imposte_redditi 173 10
Art. 172 cc. 7–9 apply to the losses, carried interest and ACE excess of
demerging companies, with net equity from the last accounts or, if lower,
the demerger plan or statement. -/
def perditeRiportabili (p : A172.Perdite) (pnProgettoScissione : Option Euro) : Euro :=
  let p' := match pnProgettoScissione with
    | some v => { p with situazionePatrimoniale := some (match p.situazionePatrimoniale with
                                                           | some s => min s v | none => v) }
    | none => p
  A172.perditeRiportabili p'

/-- @fonte tu_imposte_redditi 173 11
Effects run under art. 2506-quater c. 1 c.c.; back-dating only for total
demergers when the last periods of the demerged and beneficiaries close on
the same date. -/
def retrodatazioneAmmessa (totale chiusureCoincidenti : Bool) : Bool := totale && chiusureCoincidenti

/-- @fonte tu_imposte_redditi 173 12
Pre-demerger tax obligations stay with the demerged company (partial) or go
to the designated beneficiary (total).
@fonte tu_imposte_redditi 173 13
Checks are run on the demerged or designated company (office of the demerged
company); if no designation, the first named beneficiary; others are jointly
liable and may take part in the proceedings. Returns the index of the
designated beneficiary. -/
def designata (designataNellAtto : Option Nat) : Nat := designataNellAtto.getD 0

/-- @fonte tu_imposte_redditi 173 14
On request, the demerged or designated company must say where the books are
kept; with third parties, the art. 161 c. 11 TU adempimenti attestation is
shown; failure triggers that article's c. 5 (wired in
`Collegamenti.Redditi.scrittureUtilizzabiliScissione`). -/
def adempiuto (indicaLuoghi attestazioneTerzi : Bool) (pressoTerzi : Bool) : Bool :=
  indicaLuoghi && (!pressoTerzi || attestazioneTerzi)

/-- @fonte tu_imposte_redditi 173 15
«Nei confronti della societa' soggetta all'imposta sulle societa' beneficiaria
della scissione di una societa' non soggetta a tale imposta e nei confronti
della societa' del secondo tipo beneficiaria della scissione di una societa'
del primo tipo si applicano anche, in quanto compatibili, l'articolo 170,
commi 3, 4 e 5, considerando a tal fine la societa' scissa come trasformata per
la quota di patrimonio netto trasferita alla beneficiaria.» Returns the net
equity treated as transformed (none: not a mixed demerger). -/
def comeTrasformazione (scissaSoggettaIres beneficiariaSoggettaIres : Bool) (pnTrasferito : Euro) :
    Option Euro :=
  if scissaSoggettaIres != beneficiariaSoggettaIres then some pnTrasferito else none

/-- @fonte tu_imposte_redditi 173 16
Beneficiaries may use the art. 176 c. 4 substitute tax for the higher values. -/
def affrancamentoAmmesso (opzioneArt176c4 : Bool) : Bool := opzioneArt176c4

/-- What is spun off in a scorporo (art. 2506.1 c.c.). -/
inductive Oggetto
  | azienda
  /-- holdings with the art. 96 requirements (except c. 1 a)) -/
  | partecipazioniPex
  /-- other assets, or holdings without art. 96 c. 1 c), d) -/
  | altro
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 173 17
Scorporo to a new company: the article applies except cc. 3, 7, 9, 10, with:
@fonte tu_imposte_redditi 173 17 a
the demerged company takes as value of the shares received the net tax value
of the assets and liabilities spun off;
@fonte tu_imposte_redditi 173 17 b
the beneficiary keeps their tax values (goodwill too);
@fonte tu_imposte_redditi 173 17 c
holding periods carry over both ways;
@fonte tu_imposte_redditi 173 17 d
shares received are financial fixed assets (business) or keep the holding
period (pex holdings); otherwise pex only when the requirements mature;
@fonte tu_imposte_redditi 173 17 e
c. 4 shares use the net book value spun off over the equity;
@fonte tu_imposte_redditi 173 17 f
reserves keep their regime; the beneficiary's equity is capital/art. 49 c. 5.
Returns (value of shares received, holdings immediately pex-eligible?). -/
def scorporoNuova (o : Oggetto) (valoreFiscaleAttivita valoreFiscalePassivita : Euro) : Euro × Bool :=
  (valoreFiscaleAttivita - valoreFiscalePassivita, o != .altro)

/-- @fonte tu_imposte_redditi 173 18
Scorporo to an existing company: the article applies except cc. 3, 7, 9; for
non-business assets, the shares get pex when requirements mature and if held
«almeno dall'inizio del terzo periodo d'imposta anteriore» to the sale. -/
def pexScorporoPreesistente (o : Oggetto) (requisitiMaturati : Bool) (periodiPossesso : Nat) : Bool :=
  match o with
  | .altro => requisitiMaturati && periodiPossesso ≥ 3
  | _ => true

/-- @fonte tu_imposte_redditi 173 19
EU/EEA company spinning off its Italian PE (or a branch) to a resident:
@fonte tu_imposte_redditi 173 19 a
if the shares stay in the PE, cc. 17 or 18 apply (PE = demerged company,
endowment = equity);
@fonte tu_imposte_redditi 173 19 b
otherwise cc. 1–16 (except 3 and 7) plus c. 17 b), c), d) 1) or c. 18 second
period; the foreign company takes the net tax value; the beneficiary's equity
increase not used to rebuild reserves is capital (art. 49 c. 5).
Returns which regime applies. -/
inductive RegimeSO | comma17o18 | commi1_16ConIntegrazioni
  deriving DecidableEq

def regimeSO (partecipazioniNellaSO : Bool) : RegimeSO :=
  if partecipazioniNellaSO then .comma17o18 else .commi1_16ConIntegrazioni

/-- @fonte tu_imposte_redditi 173 20
For art. 10-bis l. 212/2000, «non rileva la scissione avente a oggetto
un'azienda e la successiva cessione della partecipazione ricevuta». -/
def abusivo (oggettoAzienda : Bool) (abusoAltrimenti : Bool) : Bool := !oggettoAzienda && abusoAltrimenti

/-- @fonte tu_imposte_redditi 173 21
Payment obligations of companies extinguished by the demerger stay with them
until effectiveness, then pass to the beneficiary. Returns true when the
beneficiary is liable. -/
def obbligatoBeneficiaria (data efficacia : Giorno) : Bool := data ≥ efficacia

end A173

end LeanLeggi.Codice.ImposteRedditi.ParteB
