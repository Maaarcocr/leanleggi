import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
/-!
# TU imposte sui redditi (D.Lgs. 117/2026): artt. 164–171
Derivazione rafforzata, vehicles, step-up of holdings, transformations.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 164 — Derivazione rafforzata IAS -/
namespace A164

/-- @fonte tu_imposte_redditi 164 2
L. 244/2007 art. 1 cc. 58–59 and the c. 1 decree apply from the period after
31.12.2007; for earlier periods the effects of conduct based on correct IAS
application are saved if consistent with c. 58. Returns whether a past IAS
treatment is saved. -/
def comportamentoFattoSalvo (anno : Nat) (coerenteConComma58 : Bool) : Bool :=
  anno ≥ 2008 || coerenteConComma58

end A164

/-!
@nonnormativo tu_imposte_redditi 164 1 delegation to a ministerial decree, with the criteria a)–i) it must follow; no rule addressed to taxpayers
@nonnormativo tu_imposte_redditi 165 1 power of the Minister to issue IRES/IRAP coordination rules «ove necessario»
@nonnormativo tu_imposte_redditi 166 3 delegation: decrees revising those issued under artt. 164 c. 1 and 165 c. 1
@nonnormativo tu_imposte_redditi 167 1 power of the Minister to issue coordination rules within 150 days of new accounting standards
-/

/-! ## Art. 166 — Derivazione rafforzata OIC -/
namespace A166

/-- @fonte tu_imposte_redditi 166 1
Tax references to items A) and B) of art. 2425 c.c. mean those items «al netto
dei componenti positivi e negativi di natura straordinaria derivanti da
trasferimenti di azienda o di rami di azienda». -/
def componentiAB (valoreProduzione costiProduzione straordinariPositivi straordinariNegativi : Euro) : Euro × Euro :=
  (valoreProduzione - straordinariPositivi, costiProduzione - straordinariNegativi)

/-- @fonte tu_imposte_redditi 166 2
For IAS adopters, old art. 108 c. 3 last period TUIR (pre-1.3.2017) still
applies to expenses incurred up to the year at 31.12.2015. -/
def regimePrevigente (ias : Bool) (annoSpesa : Nat) : Bool := ias && annoSpesa ≤ 2015

end A166

/-! ## Art. 168 — Mezzi di trasporto a motore -/
namespace A168

/-- Vehicle use. -/
inductive Uso
  /-- a) 1) tourist aircraft, pleasure boats, cars, campers, mopeds,
  motorcycles used exclusively as instrumental assets in the business -/
  | a1_strumentaleEsclusivo
  /-- a) 2) public-use vehicles -/
  | a2_usoPubblico
  /-- b) other cars, campers, mopeds, motorcycles -/
  | b_altro
  /-- c) given to employees for mixed use for most of the period -/
  | c_promiscuoDipendenti
  deriving DecidableEq

inductive Veicolo | autovettura | motociclo | ciclomotore | altro
  deriving DecidableEq

/-- Cost ceiling (purchase) of letter b), in cents. -/
def tettoCosto (v : Veicolo) (agente : Bool) : Euro :=
  match v with
  | .autovettura => if agente then 2582284 else 1807599
  | .motociclo => 413166
  | .ciclomotore => 206583
  | .altro => 0

/-- Ceiling on yearly rental/hire costs of letter b), in cents. -/
def tettoNoleggio (v : Veicolo) (agente : Bool) : Euro :=
  match v with
  | .autovettura => if agente then 516457 else 361520
  | .motociclo => 77469
  | .ciclomotore => 41317
  | .altro => 0

/-- @fonte tu_imposte_redditi 168 1
Vehicle costs are deductible only within letters a), b), c):
@fonte tu_imposte_redditi 168 1 a
in full for exclusively instrumental vehicles and public-use vehicles;
@fonte tu_imposte_redditi 168 1 b
20 % (80 % for agents), on costs capped at 18,075.99 euro (25,822.84 for
agents) for cars, 4,131.66 motorcycles, 2,065.83 mopeds; rentals capped at
3,615.20 (5,164.57 agents), 774.69, 413.17 per year; professionals: one
vehicle (per partner for associations);
@fonte tu_imposte_redditi 168 1 c
70 % for vehicles given to employees for mixed use for most of the period.
`costoRilevante` is the depreciation/charge on the cost capped by `tettoCosto`
(or the rent capped by `tettoNoleggio`, pro rata per year). -/
def deducibile (u : Uso) (agente : Bool) (spesaRilevante : Euro) : Euro :=
  match u with
  | .a1_strumentaleEsclusivo | .a2_usoPubblico => spesaRilevante
  | .b_altro => pct spesaRilevante (if agente then 80 else 20) 100
  | .c_promiscuoDipendenti => pct spesaRilevante 70 100

/-- Depreciation on a capped cost for letter b). -/
def ammortamentoRilevante (v : Veicolo) (agente : Bool) (costo quotaAmmortamento : Euro) : Euro :=
  if costo = 0 then 0 else quotaAmmortamento * min costo (tettoCosto v agente) / costo

theorem auto_esempio :
    deducibile .b_altro false (ammortamentoRilevante .autovettura false 3615198 722040) = 72204 := by decide

/-- @fonte tu_imposte_redditi 168 2
Fuel is deductible as in c. 1 only if paid «esclusivamente mediante carte di
credito, carte di debito o carte prepagate» of reporting operators. -/
def carburante (u : Uso) (agente pagamentoElettronico : Bool) (spesa : Euro) : Euro :=
  if pagamentoElettronico then deducibile u agente spesa else 0

/-- @fonte tu_imposte_redditi 168 3
Gains and losses on these vehicles count «nella stessa proporzione esistente
tra l'ammontare dell'ammortamento fiscalmente dedotto e quello
complessivamente effettuato». -/
def plusvalenzaRilevante (plus ammortamentoDedotto ammortamentoTotale : Euro) : Euro :=
  if ammortamentoTotale = 0 then plus else plus * ammortamentoDedotto / ammortamentoTotale

/-- @fonte tu_imposte_redditi 168 4
For art. 111 c. 12 (leasing), the cost of letter b) vehicles is taken within
the depreciation limits. -/
def costoPerLeasing (v : Veicolo) (agente : Bool) (costo : Euro) : Euro := min costo (tettoCosto v agente)

end A168

/-! ## Art. 169 — Rideterminazione dei valori di acquisto di partecipazioni -/
namespace A169

/-- @fonte tu_imposte_redditi 169 1
For gains under art. 76 c. 1 d), e), holdings owned at 1 January may take the
normal value at that date instead of cost, if taxed by a substitute tax by 30
November: unlisted at the pro-rata net equity per sworn appraisal; listed at
the December average (art. 9 c. 4 a)). -/
def valoreNormale (quotato : Bool) (mediaDicembre patrimonioNettoPerizia : Euro) (quota : Quota) : Euro :=
  if quotato then mediaDicembre else applicaQuota patrimonioNettoPerizia quota

/-- @fonte tu_imposte_redditi 169 2
Substitute tax «pari al 21 per cento», 36 % for unlisted holdings in
privileged-tax entities (art. 162 c. 1), paid by 30 November. -/
def impostaSostitutiva (valore : Euro) (nonQuotataParadiso : Bool) : Euro :=
  pct valore (if nonQuotataParadiso then 36 else 21) 100

/-- @fonte tu_imposte_redditi 169 3
Up to three equal annual instalments from 30 November, with 3 % yearly
interest on the later ones; not for the 36 % case. Returns the list of
payments (instalment + interest). -/
def rate (imposta : Euro) (n : Nat) (nonQuotataParadiso : Bool) : List Euro :=
  let n' : Nat := if nonQuotataParadiso || n = 0 then 1 else min n 3
  let q := imposta / (n' : Int)
  (List.range n').map fun (i : Nat) =>
    (if i = 0 then imposta - q * ((n' : Int) - 1) else q + pct q (3 * (i : Int)) 100)

theorem rate_esempio : rate 300 3 false = [100, 103, 106] := by decide

/-- @fonte tu_imposte_redditi 169 4
The appraised value refers to the whole equity; the appraisal and payment
receipts are kept and shown on request; it must be drawn and sworn by 30
November. Dates as day of year. -/
def periziaTempestiva (giornoGiuramento : Nat) (bisestile : Bool) : Bool :=
  giornoGiuramento ≤ (if bisestile then 335 else 334)

/-- @fonte tu_imposte_redditi 169 5
Appraisal paid by the company: deductible in five equal yearly parts; paid by
the holders: added to their cost pro rata of what each bore. -/
def costoPerizia (pagataDallaSocieta : Bool) (spesa : Euro) : Euro :=
  if pagataDallaSocieta then spesa / 5 else spesa

/-- @fonte tu_imposte_redditi 169 6
The stepped-up value «non consente il realizzo di minusvalenze utilizzabili
ai sensi dell'articolo 77, comma 6». -/
def minusvalenzaUtilizzabile (corrispettivo valoreAssunto : Euro) (rideterminato : Bool) : Euro :=
  if rideterminato then 0 else max 0 (valoreAssunto - corrispettivo)

/-- @fonte tu_imposte_redditi 169 7
Intermediaries applying the substitute tax (artt. 306–307) use the new value
for unlisted holdings only if they receive the appraisal before the sale. -/
def valoreUsatoDallIntermediario (costo nuovoValore : Euro) (periziaRicevutaPrima : Bool) : Euro :=
  if periziaRicevutaPrima then nuovoValore else costo

/-- @fonte tu_imposte_redditi 169 8
Not for gains of non-resident companies without an Italian PE under art. 77
c. 3. -/
def applicabile (nonResidenteSenzaSO : Bool) : Bool := !nonResidenteSenzaSO

end A169

/-! ## Art. 170 — Trasformazione della società -/
namespace A170

/-- @fonte tu_imposte_redditi 170 1
«La trasformazione della societa' non costituisce realizzo ne' distribuzione
delle plusvalenze e minusvalenze». -/
def realizzo (_trasformazione : Bool) : Bool := false

/-- @fonte tu_imposte_redditi 170 2
«In caso di trasformazione di una societa' soggetta all'imposta di cui alla
parte I, titolo II, in societa' non soggetta a tale imposta, o viceversa, il
reddito del periodo compreso tra l'inizio del periodo di imposta e la data in
cui ha effetto la trasformazione e' determinato secondo le disposizioni
applicabili prima della trasformazione in base alle risultanze di apposito
conto economico.» Returns whether IRES rules govern the income of day `g`
(`none` when there is no IRES ↔ non-IRES change, so c. 2 does not apply). -/
def regolePeriodoAnte (soggettaPrima soggettaDopo : Bool) (g dataEffetto : Giorno) : Option Bool :=
  if soggettaPrima == soggettaDopo then none
  else some (if g < dataEffetto then soggettaPrima else soggettaDopo)

/-- A separate P&L for the stub period is needed exactly when c. 2 applies. -/
def contoEconomicoSeparato (soggettaPrima soggettaDopo : Bool) : Bool := soggettaPrima != soggettaDopo

/-- @fonte tu_imposte_redditi 170 3
Partnership → IRES company: reserves of profits already imputed to partners
(art. 5), booked with their origin, are not taxed on distribution, and their
capitalisation does not trigger art. 49 c. 6. -/
def riservaTassabileDopoTrasformazione (imputataAiSoci iscrittaConOrigine : Bool) : Bool :=
  !(imputataAiSoci && iscrittaConOrigine)

/-- @fonte tu_imposte_redditi 170 4
IRES company → partnership: pre-transformation reserves (except art. 49 c. 5
ones) are imputed to partners
@fonte tu_imposte_redditi 170 4 a
when distributed or used other than to cover losses, if booked with origin;
@fonte tu_imposte_redditi 170 4 b
in the period after the transformation otherwise.
@fonte tu_imposte_redditi 170 5
They are taxed as distributions of art. 82 company reserves.
Returns the period of imputation. -/
def periodoImputazione (iscrittaConOrigine : Bool) (periodoTrasformazione : Nat)
    (periodoDistribuzioneOUso : Option Nat) : Option Nat :=
  if iscrittaConOrigine then periodoDistribuzioneOUso else some (periodoTrasformazione + 1)

end A170

/-! ## Art. 171 — Trasformazione eterogenea -/
namespace A171

/-- @fonte tu_imposte_redditi 171 1
IRES company → non-commercial entity (art. 2500-septies c.c.): assets are
realised at normal value unless they stay in the entity's business; reserves
(except art. 49 c. 5) are taxed on members
@fonte tu_imposte_redditi 171 1 a
when distributed or used, if booked with origin;
@fonte tu_imposte_redditi 171 1 b
in the next period otherwise; into a business co-ownership: art. 76 c. 1 p);
art. 170 c. 5 applies. Returns the gain realised on one asset. -/
def plusvalenzaEterogenea (valoreNormale costoFiscale : Euro) (confluitoNellAzienda : Bool) : Euro :=
  if confluitoNellAzienda then 0 else valoreNormale - costoFiscale

def periodoTassazioneRiserve (iscrittaConOrigine : Bool) (periodoTrasformazione : Nat)
    (periodoDistribuzione : Option Nat) : Option Nat :=
  A170.periodoImputazione iscrittaConOrigine periodoTrasformazione periodoDistribuzione

/-- @fonte tu_imposte_redditi 171 2
Non-commercial entity → IRES company (art. 2500-octies c.c.) «si considera
conferimento limitatamente ai beni diversi da quelli gia' compresi
nell'azienda». -/
def conferimento (giaNellAzienda : Bool) : Bool := !giaNellAzienda

end A171

end LeanLeggi.Codice.ImposteRedditi.ParteB
