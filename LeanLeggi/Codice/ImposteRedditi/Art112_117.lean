import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
import LeanLeggi.Codice.ImposteRedditi.Art111
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), IRES: artt. 112–117
Intangibles, devolvable assets, provisions, multi-year costs.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 112 — Ammortamento dei beni immateriali -/
namespace A112

inductive Immateriale
  | dirittoIngegnoBrevettoKnowHow | marchio | concessione (anniDurata : Nat) | avviamento
  | vitaIndefinita
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 112 1
IP rights, patents, know-how: «non superiore al 50 per cento del costo»;
trademarks: «non superiore a un diciottesimo del costo».
@fonte tu_imposte_redditi 112 2
Concessions and other rights: according to the contractual or legal duration.
@fonte tu_imposte_redditi 112 3
Goodwill: «non superiore a un diciottesimo del valore».
Returns the yearly cap. -/
def quotaMassima (i : Immateriale) (costo : Euro) : Euro :=
  match i with
  | .dirittoIngegnoBrevettoKnowHow => pct costo 50 100
  | .marchio | .avviamento | .vitaIndefinita => costo / 18
  | .concessione n => if n = 0 then costo else costo / n

/-- @fonte tu_imposte_redditi 112 4
IAS adopters: trademarks, goodwill and indefinite-life intangibles at most
1/18 of their value, «a partire dal periodo d'imposta in cui sono imputati a
conto economico i relativi costi e fino a concorrenza di questi ultimi».
Returns the deduction of the period given the cumulative amounts. -/
def quotaIas (valore costiImputatiCumulati dedottoCumulato : Euro) : Euro :=
  max 0 (min (valore / 18) (costiImputatiCumulati - dedottoCumulato))

/-- @fonte tu_imposte_redditi 112 4-bis
For intangibles a) recognised in business transfers not accounted by the
acquisition method, or b) taken under art. 192, the deduction is 1/18 of the
difference between tax value and book value, regardless of P&L charge.
@fonte tu_imposte_redditi 112 4-bis a
@fonte tu_imposte_redditi 112 4-bis b -/
def quotaDifferenza (valoreFiscale valoreBilancio : Euro) : Euro := max 0 (valoreFiscale - valoreBilancio) / 18

/-- Percentage (of the residual stock at 31.12.2017) of DTA-linked goodwill and
intangibles deductible in each calendar year under c. 5, before the
deferrals of cc. 6–7. -/
def percentualeDTA (anno : Nat) : Nat :=
  if anno = 2019 then 5 else if anno = 2020 then 3 else if anno = 2021 then 10
  else if 2022 ≤ anno && anno ≤ 2027 then 12
  else if anno = 2028 || anno = 2029 then 5 else 0

/-- @fonte tu_imposte_redditi 112 5
DTA-linked goodwill not deducted by 2017: 5 % (2019), 3 % (2020), 10 %
(2021), 12 % (2022–2027), 5 % (2028–2029); lower pre-2019 quotas stay, the
difference going to 2029.
@fonte tu_imposte_redditi 112 6
The 2019 5 % is deferred «in quote costanti» to 2025–2029 (1 % a year).
@fonte tu_imposte_redditi 112 7
The «13 per cento» quota of 2025 and 2026 is deferred in equal parts to
2026–2029 and 2027–2029 respectively.
@parziale c. 7 speaks of 13 % while c. 5 gives 12 % for 2025–2026 (see report);
the 12 % of c. 5 is used. Returns the percentage deductible in the year. -/
def percentualeEffettiva (anno : Nat) : Nat :=
  let base : Nat := if anno = 2019 || anno = 2025 || anno = 2026 then 0 else percentualeDTA anno
  let da2019 : Nat := if 2025 ≤ anno && anno ≤ 2029 then 1 else 0
  let da2025 : Nat := if 2026 ≤ anno && anno ≤ 2029 then 12 / 4 else 0
  let da2026 : Nat := if 2027 ≤ anno && anno ≤ 2029 then 12 / 3 else 0
  base + da2019 + da2025 + da2026

theorem totale_100 :
    ((List.range 11).map (fun i => percentualeEffettiva (2019 + i))).foldl (· + ·) 0 = 100 := by
  decide

/-- @fonte tu_imposte_redditi 112 8
«Si applica la disposizione dell'articolo 111, comma 13»: for intangibles of a
business let or held in usufruct, the tenant deducts the quotas on the
grantor's original cost up to the undepreciated cost (50 % of the elapsed
quotas deemed taken if the grantor kept no register), unless the parties
derogated art. 2561 c.c. Returns the tenant's residual depreciable cost. -/
def affittoAzienda (costoOriginario ammortamentoContabilizzato quoteTeoricheDecorse : Euro)
    (registroTenuto derogaArt2561 : Bool) : Option Euro :=
  A111.residuoAffittuario costoOriginario ammortamentoContabilizzato quoteTeoricheDecorse
    registroTenuto derogaArt2561

end A112

/-! ## Art. 113 — Ammortamento finanziario dei beni gratuitamente devolvibili -/
namespace A113

/-- @fonte tu_imposte_redditi 113 1
For assets to be handed over free at the end of a concession, «in luogo
dell'ammortamento» of artt. 111 and 112, constant financial depreciation.
@fonte tu_imposte_redditi 113 2
Quota = (cost − grantor's contributions) / years of the concession «considerando
tali anche le frazioni»; on a change of duration, rescaled from the year
agreed. Duration in days (365 per year). -/
def quotaFinanziaria (costo contributi : Euro) (durataGiorni : Int) : Euro :=
  if durataGiorni = 0 then 0 else (costo - contributi) * 365 / durataGiorni

/-- @fonte tu_imposte_redditi 113 3
On cost increases or decreases, the quota changes by «il relativo ammontare
diviso per il numero dei residui anni di durata della concessione». -/
def variazioneQuota (variazioneCosto : Euro) (residuiGiorni : Int) : Euro :=
  if residuiGiorni = 0 then 0 else variazioneCosto * 365 / residuiGiorni

/-- @fonte tu_imposte_redditi 113 4
For public-works concessions, differentiated quotas on the total investment,
proportional to the quotas of the economic-financial plan, including interest
expense (derogating art. 119 c. 1). -/
def quotaPiano (investimentoConInteressi : Euro) (quotaPianoAnno totalePiano : Euro) : Euro :=
  if totalePiano = 0 then 0 else investimentoConInteressi * quotaPianoAnno / totalePiano

end A113

/-! ## Art. 114 — Accantonamenti di quiescenza e previdenza -/
namespace A114

/-- @fonte tu_imposte_redditi 114 1
Provisions to severance and pension funds (art. 2117 c.c.) on individual
accounts are deductible «nei limiti delle quote maturate nell'esercizio».
@fonte tu_imposte_redditi 114 5
Also for the end-of-office indemnities of art. 19 c. 1 c), e), g). -/
def accantonamento (accantonato quotaMaturata : Euro) (contiIndividuali : Bool) : Euro :=
  if contiIndividuali then min accantonato quotaMaturata else 0

/-- @fonte tu_imposte_redditi 114 2
Extra provisions to adjust for later legal or pay changes are deductible in
the year they take effect «o per quote costanti nell'esercizio stesso e nei due
successivi». Returns the yearly deduction. -/
def adeguamento (importo : Euro) (rateizzato : Bool) : List Euro :=
  if rateizzato then [importo - 2 * (importo / 3), importo / 3, importo / 3] else [importo]

/-- @fonte tu_imposte_redditi 114 3
TFR sent to supplementary pension schemes is deductible as in c. 4.
@fonte tu_imposte_redditi 114 4
«un importo pari al 4 per cento dell'ammontare del TFR annualmente destinato a
forme pensionistiche complementari e al Fondo [INPS]»; 6 % for firms «con meno
di 50 addetti». -/
def deduzioneTfr (tfrDestinato : Euro) (addetti : Nat) : Euro :=
  pct tfrDestinato (if addetti < 50 then 6 else 4) 100

end A114

/-! ## Art. 115 — Svalutazione dei crediti -/
namespace A115

/-- @fonte tu_imposte_redditi 115 1
Write-downs of trade receivables (art. 94 c. 1), not insured, deductible each
year «nel limite dello 0,50 per cento del valore nominale o di acquisizione»
(including risk provisions); no deduction once the total reaches «il 5 per
cento» of the year-end receivables. -/
def svalutazioneDeducibile (svalutazione creditiNonAssicurati fondoDedottoPregresso creditiFineEsercizio : Euro) : Euro :=
  let lim := pct creditiNonAssicurati 5 1000
  let spazio := max 0 (pct creditiFineEsercizio 5 100 - fondoDedottoPregresso)
  max 0 (min svalutazione (min lim spazio))

/-- @fonte tu_imposte_redditi 115 2
Losses on those receivables are deductible under art. 110 «limitatamente alla
parte che eccede» the write-downs deducted before; if the deducted fund exceeds
5 % of receivables, «l'eccedenza concorre a formare il reddito». Returns
(deductible loss, taxable excess). -/
def perditaEdEccedenza (perdita fondoDedotto crediti : Euro) : Euro × Euro :=
  (max 0 (perdita - fondoDedotto), max 0 (fondoDedotto - pct crediti 5 100))

/-- @fonte tu_imposte_redditi 115 3
Financial intermediaries deduct write-downs and losses on customer loans and
losses on onerous sales «integralmente nell'esercizio in cui sono rilevate»;
write-downs net of write-backs.
@fonte tu_imposte_redditi 115 5
Credits include those implicit in finance leases.
@fonte tu_imposte_redditi 115 6
For the period after 31.12.2025 and the three following, stage 1–2 ECL
write-downs arising only from the expected-loss model are deductible in five
equal parts. Returns the deduction of the year when they are booked. -/
def intermediari (anno : Nat) (svalutazioni rivalutazioni perditeCessione eclStadio12 : Euro) : Euro :=
  let ecl := if 2026 ≤ anno && anno ≤ 2029 then eclStadio12 / 5 else eclStadio12
  (svalutazioni - eclStadio12 - rivalutazioni) + ecl + perditeCessione

/-- @fonte tu_imposte_redditi 115 4
Receivables at estimated realisable value; for insurers, write-downs on
policyholder receivables may be flat-rate based on past collection trends
(stated in the notes) and follow c. 3 (full deduction). -/
def svalutazioneAssicurati (importo : Euro) (indicataNotaIntegrativa : Bool) : Euro :=
  if indicataNotaIntegrativa then importo else 0

/-- @fonte tu_imposte_redditi 115 7
Art. 278 cc. 1, 3–5 (DTA conversion) does not apply to DTA from c. 6, nor do
they count for art. 11 c. 2 d.l. 59/2016. -/
def dtaConvertibile (daComma6 : Bool) : Bool := !daComma6

/-- @fonte tu_imposte_redditi 115 8
The advance for the period after 31.12.2025 uses, as previous tax, the one
computed applying cc. 6–7. -/
def impostaPerAcconto (impostaConCommi6e7 : Euro) : Euro := impostaConCommi6e7

end A115

/-! ## Art. 116 — Altri accantonamenti -/
namespace A116

/-- @fonte tu_imposte_redditi 116 1
Provisions for cyclical maintenance of ships and aircraft: up to 5 % of each
one's cost; at the end of the cycle the difference between deducted and spent
is taxable (or deductible if negative). Returns (deductible provision,
end-of-cycle adjustment: positive = taxable). -/
def lavoriCiclici (accantonamento costo dedottoCiclo spesoCiclo : Euro) : Euro × Euro :=
  (min accantonamento (pct costo 5 100), dedottoCiclo - spesoCiclo)

/-- @fonte tu_imposte_redditi 116 2
Concessionaires of public works: provisions for restoring or replacing
devolvable assets, each up to 5 % of cost (1 % for motorways and tunnels),
until the fund equals the costs of the last two years; costs over the fund
deductible in equal parts over that year and the next five; unused provisions
taxed at devolution. Returns the deductible provision. -/
def ripristino (accantonamento costo fondo spesaUltimiDueEsercizi : Euro) (autostrade : Bool) : Euro :=
  if fondo ≥ spesaUltimiDueEsercizi then 0
  else min accantonamento (min (pct costo (if autostrade then 1 else 5) 100) (spesaUltimiDueEsercizi - fondo))

/-- Excess of spending over the fund, spread over six years. -/
def eccedenzaSpese (spese fondo : Euro) : Euro := max 0 (spese - fondo) / 6

/-- @fonte tu_imposte_redditi 116 3
Provisions for prize operations and contests up to 30 % and 70 % of the
commitments of the year, kept by year of formation; differences on use are
contingent items; funds unused by the end of the third following year are
taxed. -/
def premi (accantonamento impegni : Euro) (concorso distintoPerEsercizio : Bool) : Euro :=
  if distintoPerEsercizio then min accantonamento (pct impegni (if concorso then 70 else 30) 100) else 0

/-- Unused fund taxed at the end of the third following year. -/
def fondoNonUtilizzato (residuo : Euro) (anniDallaFormazione : Nat) : Euro :=
  if anniDallaFormazione ≥ 3 then residuo else 0

/-- @fonte tu_imposte_redditi 116 4
«Non sono ammesse deduzioni per accantonamenti diversi da quelli
espressamente considerati dalle disposizioni del presente capo.» -/
def altroAccantonamento (_importo : Euro) : Euro := 0

end A116

/-! ## Art. 117 — Spese relative a più esercizi -/
namespace A117

/-- @fonte tu_imposte_redditi 117 1
«Le spese relative a piu' esercizi sono deducibili nel limite della quota
imputabile a ciascun esercizio.» -/
def quota (spesa quotaImputabile : Euro) : Euro := min spesa quotaImputabile

/-- @fonte tu_imposte_redditi 117 2
Entertainment expenses meeting the decree's inherence rules are deductible
in the year, up to a percentage of core revenues:
@fonte tu_imposte_redditi 117 2 a
1.5 % up to 10 million euro;
@fonte tu_imposte_redditi 117 2 b
0.6 % from 10 to 50 million;
@fonte tu_imposte_redditi 117 2 c
0.4 % above 50 million. Gifts of unit value up to 50 euro are always
deductible; all only if paid by traceable means (art. 14 TU versamenti). -/
def plafond (ricavi : Euro) : Euro :=
  pct (min ricavi 1000000000) 15 1000
  + pct (max 0 (min ricavi 5000000000 - 1000000000)) 6 1000
  + pct (max 0 (ricavi - 5000000000)) 4 1000

theorem plafond_esempio : plafond 6000000000 = 15000000 + 24000000 + 4000000 := by decide

/-- Deductible entertainment expense. -/
def rappresentanzaDeducibile (spese omaggiFinoA50 ricavi : Euro) (inerente tracciabile : Bool) : Euro :=
  if tracciabile && inerente then min spese (plafond ricavi) + omaggiFinoA50 else 0

/-- @fonte tu_imposte_redditi 117 2-ter
Sponsorships (art. 9 d.l. 87/2018) by entities linked to legal-gaming
operators providing gaming information or odds comparison «non sono
deducibili» for income taxes and IRAP. -/
def sponsorizzazioneGioco (spesa : Euro) (riconducibileOperatoreGioco : Bool) : Euro :=
  if riconducibileOperatoreGioco then 0 else spesa

/-- @fonte tu_imposte_redditi 117 3
Depreciation of assets obtained from studies and research is computed on
their cost «diminuito dell'importo gia' dedotto». -/
def costoAmmortizzabileRicerca (costo giaDedotto : Euro) : Euro := costo - giaDedotto

/-- @fonte tu_imposte_redditi 117 4
For new firms, these costs (including start-up costs) are deductible under
cc. 1–2 «a partire dall'esercizio in cui sono conseguiti i primi ricavi». -/
def inizioDeduzione (esercizioPrimiRicavi : Anno) : Anno := esercizioPrimiRicavi

/-- @fonte tu_imposte_redditi 117 5
The taxpayer may ask a ruling (art. 11 c. 1 b) l. 212/2000) on whether costs
are advertising or entertainment. Advertising is fully deductible;
entertainment follows c. 2. -/
inductive Qualificazione | pubblicita | rappresentanza
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 117 2-bis
«Ai fini del presente articolo si considerano, in ogni caso, spese di
rappresentanza gli investimenti di cui all'articolo 15, commi 2 e 3, del
decreto legislativo 25 marzo 2024, n. 41, sostenuti dai concessionari di cui
all'articolo 2, comma 1, lettera b)» (gaming concessionaires): the
qualification otherwise given (also by a c. 5 ruling) is overridden. -/
def investimentoConcessionarioGioco (concessionarioArt2c1b investimentoArt15c2o3 : Bool)
    (qualificaAltrimenti : Qualificazione) : Qualificazione :=
  if concessionarioArt2c1b && investimentoArt15c2o3 then .rappresentanza else qualificaAltrimenti

def deducibileSecondoQualifica (q : Qualificazione) (spese omaggi ricavi : Euro) (inerente tracciabile : Bool) : Euro :=
  match q with
  | .pubblicita => spese
  | .rappresentanza => rappresentanzaDeducibile spese omaggi ricavi inerente tracciabile

end A117

end LeanLeggi.Codice.ImposteRedditi.ParteB
