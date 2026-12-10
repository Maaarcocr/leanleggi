import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
/-!
# TU imposte sui redditi (D.Lgs. 117/2026): art. 172 — Fusione di società
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

namespace A172

/-- @fonte tu_imposte_redditi 172 1
«La fusione tra piu' societa' non costituisce realizzo ne' distribuzione delle
plusvalenze e minusvalenze» (including inventories and goodwill). -/
def realizzo (_fusione : Bool) : Bool := false

/-- @fonte tu_imposte_redditi 172 2
Merger surplus or deficit is ignored; higher values booked by allocating the
deficit are not taxable, but assets keep «l'ultimo valore riconosciuto ai
fini delle imposte sui redditi», shown in a reconciliation schedule.
Returns (taxable income from the merger, fiscal value of an asset). -/
def valoriFusione (_valoreBilancio ultimoValoreFiscale : Euro) : Euro × Euro := (0, ultimoValoreFiscale)

/-- @fonte tu_imposte_redditi 172 3
Exchange of the original holdings is neither realisation nor distribution
nor revenue for the shareholders; a cash adjustment follows art. 49 c. 7 and,
if applicable, artt. 69 and 96. Returns the cash adjustment taxable as such. -/
def conguaglioSoci (conguaglio : Euro) : Euro := conguaglio

/-- @fonte tu_imposte_redditi 172 4
«Dalla data in cui ha effetto la fusione la societa' risultante dalla fusione o
incorporante subentra negli obblighi e nei diritti delle societa' fuse o
incorporate relativi alle imposte sui redditi, salvo quanto stabilito nei
commi 5 e 7.» Returns whether, at day `oggi`, a right or obligation of a
merged company is the survivor's: from the effective date, except
tax-suspended reserves (c. 5) and losses (c. 7), which follow their own
rules. -/
def subentro (oggi dataEfficacia : Giorno) (riservaComma5OPerditaComma7 : Bool) : Bool :=
  oggi ≥ dataEfficacia && !riservaComma5OPerditaComma7

/-- @fonte tu_imposte_redditi 172 5
Tax-suspended reserves of the merged companies are taxed on the survivor «se
e nella misura in cui non siano state ricostituite», using the merger surplus
first; reserves taxable only on distribution are taxed only when the surplus
or excess capital increase is distributed; those already in capital are taxed
on capital reduction. Returns the amount taxed at the merger. -/
def riserveSospensione (riserva ricostituita : Euro) (tassabileSoloSeDistribuita : Bool) : Euro :=
  if tassabileSoloSeDistribuita then 0 else max 0 (riserva - ricostituita)

/-- @fonte tu_imposte_redditi 172 6
Capital increase and surplus beyond the c. 5 reserves take the tax regime of
the merged company's capital and reserves that formed them pro rata; capital
and capital reserves up to the cancelled holding's value are deemed not to
form the cancellation surplus. Returns the surplus part with the regime of
profit reserves. -/
def quotaUtiliNellAvanzo (avanzo riserveUtiliIncorporata patrimonioIncorporata : Euro) : Euro :=
  if patrimonioIncorporata = 0 then 0 else avanzo * riserveUtiliIncorporata / patrimonioIncorporata

/-- Facts for the loss carry-over in mergers, c. 7. -/
structure Perdite where
  perdite : Euro
  valoreEconomicoPerizia : Option Euro
  patrimonioContabile : Euro
  /-- art. 2501-quater statement, if lower -/
  situazionePatrimoniale : Option Euro
  conferimenti24Mesi : Euro
  /-- a) vitality test on the last full year -/
  ricaviUltimo : Euro
  costoLavoroUltimo : Euro
  /-- b) the same on the stub period, annualised -/
  ricaviInterinaliAnnui : Euro
  costoLavoroInterinaliAnnui : Euro
  mediaRicavi : Euro
  mediaCostoLavoro : Euro

/-- @fonte tu_imposte_redditi 172 7 a
Vitality on the year before the merger: revenues and payroll «superiore al 40
per cento» of the two-year average;
@fonte tu_imposte_redditi 172 7 b
and on the stub period up to the day before effectiveness, annualised. -/
def vitalita (p : Perdite) : Bool :=
  100 * p.ricaviUltimo > 40 * p.mediaRicavi && 100 * p.costoLavoroUltimo > 40 * p.mediaCostoLavoro &&
  100 * p.ricaviInterinaliAnnui > 40 * p.mediaRicavi && 100 * p.costoLavoroInterinaliAnnui > 40 * p.mediaCostoLavoro

/-- @fonte tu_imposte_redditi 172 7
Losses of all merging companies (also the acquirer) carry over up to the
economic value of net equity per sworn appraisal, less twice the
contributions of the last 24 months; without appraisal, up to book equity (or
the lower art. 2501-quater statement) net of those contributions; subject to
the a), b) vitality tests. Returns the losses usable by the survivor. -/
def perditeRiportabili (p : Perdite) : Euro :=
  if !vitalita p then 0 else
  let limite := match p.valoreEconomicoPerizia with
    | some v => v - 2 * p.conferimenti24Mesi
    | none =>
      let pn := match p.situazionePatrimoniale with
        | some s => min p.patrimonioContabile s
        | none => p.patrimonioContabile
      pn - p.conferimenti24Mesi
  min p.perdite (max 0 limite)

/-- @fonte tu_imposte_redditi 172 8
With back-dating under c. 11, the c. 7 limits also apply to the loss the
merged company would have made on its own in the stub period.
@fonte tu_imposte_redditi 172 9
Cc. 7–8 also apply to carried-forward interest (art. 105 c. 5) and excess
ACE. Returns the total of those items usable. -/
def altreEccedenze (p : Perdite) (perditaInterinale interessiRiportati eccedenzaAce : Euro) (retrodatazione : Bool) : Euro :=
  let tot := p.perdite + (if retrodatazione then perditaInterinale else 0) + interessiRiportati + eccedenzaAce
  perditeRiportabili { p with perdite := tot }

/-- @fonte tu_imposte_redditi 172 10
The merged companies' income for the stub period up to the day before
effectiveness is determined on a separate P&L under their own rules. -/
def periodoAnteFusione (inizioPeriodo efficacia : Giorno) : Giorno × Giorno := (inizioPeriodo, efficacia - 1)

/-- @fonte tu_imposte_redditi 172 11
Tax effects may be back-dated to a date «non anteriore a quella in cui si e'
chiuso l'ultimo esercizio» of each merged company, or the acquirer's if
closer. -/
def retrodatazioneAmmessa (data : Giorno) (chiusureUltimiEsercizi : List Giorno) (chiusuraIncorporante : Giorno) : Bool :=
  let limite := (chiusureUltimiEsercizi.foldl max chiusuraIncorporante)
  data ≥ limite

/-- @fonte tu_imposte_redditi 172 12
Payment obligations (incl. advances and withholdings) of the extinguished
companies stay with them until effectiveness (art. 2504-bis c. 2 c.c.), then
pass to the survivor. Returns who pays (true = survivor). -/
def obbligato (data efficacia : Giorno) : Bool := data ≥ efficacia

/-- @fonte tu_imposte_redditi 172 13
The survivor may use the art. 176 c. 4 substitute tax to have the higher
values booked recognised. -/
def affrancamentoAmmesso (opzioneArt176c4 : Bool) : Bool := opzioneArt176c4

end A172

end LeanLeggi.Codice.ImposteRedditi.ParteB
