import LeanLeggi.Codice.Versamenti.Art089_104
/-!
# TU versamenti e riscossione (D.Lgs. 33/2025), artt. 105–120
Rateazione dei ruoli, beni culturali in pagamento, compensazioni con
crediti d'imposta e verso la PA, quietanze, interessi di mora, imputazione
dei pagamenti, responsabilità solidali, sospensione della riscossione.

Non-normative commi in this file:

@nonnormativo tu_versamenti 105 4 pure delegation to a DM on parameters, events and special evaluation methods
@nonnormativo tu_versamenti 105 16 monitoring by MEF and possible future increase by law
@nonnormativo tu_versamenti 105 17 saving clause for emergency-period provisions of other acts
@nonnormativo tu_versamenti 108 5 pure delegation to a MEF regulation on implementation, limits and conditions
-/
namespace LeanLeggi.Codice.Versamenti
open LeanLeggi.Codice

/-! ## Art. 105 — Dilazione delle somme iscritte a ruolo -/

/-- @fonte tu_versamenti 105 1
On a simple declaration of temporary hardship, for sums up to 120,000 euro
per request: up to a) 84 monthly instalments for requests in 2025–2026,
b) 96 in 2027–2028, c) 108 from 1 January 2029. -/
def rateMaxSemplice (annoRichiesta : Nat) (importo : Euro) : Option Nat :=
  if importo > euro 120000 then none
  else if annoRichiesta ≤ 2026 then some 84
  else if annoRichiesta ≤ 2028 then some 96 else some 108

/-- @fonte tu_versamenti 105 2
On documented hardship: a) above 120,000 euro, up to 120 instalments;
b) up to 120,000 euro, from 85 (2025–26), 97 (2027–28) or 109 (from 2029)
to 120. Returns the admissible range (min, max). -/
def rateDocumentate (annoRichiesta : Nat) (importo : Euro) : Nat × Nat :=
  if importo > euro 120000 then (1, 120)
  else if annoRichiesta ≤ 2026 then (85, 120)
  else if annoRichiesta ≤ 2028 then (97, 120) else (109, 120)

theorem art105_2027 : rateMaxSemplice 2027 (euro 50000) = some 96 ∧ rateDocumentate 2027 (euro 50000) = (97, 120) := by decide

/-- Debtor kind for art. 105 c. 3. -/
inductive DebitoreRateazione
  /-- a) natural persons and sole traders in simplified regimes -/
  | personaFisicaORegimeSemplificato (isee : Euro)
  /-- b) others: liquidity index (×1000) and production value -/
  | altro (indiceLiquiditaMillesimi : Int) (valoreProduzione : Euro)

/-- @fonte tu_versamenti 105 3
Hardship is assessed: a) on the household ISEE and the debt (plus any debt
already in instalments); b) on the liquidity index and the ratio of debt
(plus residual) to production value. Returns the indicators considered.
@parziale thresholds are set by the c. 4 DM -/
def indicatoriDifficolta (d : DebitoreRateazione) (debito residuo : Euro) : List Int :=
  match d with
  | .personaFisicaORegimeSemplificato isee => [isee, debito + residuo]
  | .altro liq vp => [liq, if vp > 0 then (debito + residuo) * 1000 / vp else 0]

/-- @fonte tu_versamenti 105 5
On proven worsening the plan may be extended «una sola volta», for the
maximum number of instalments, if not forfeited. -/
def prorogaAmmessa (peggioramentoComprovato giaProrogata decaduto : Bool) : Bool :=
  peggioramentoComprovato && !giaProrogata && !decaduto

/-- @fonte tu_versamenti 105 6
The debtor may ask for instalments «di importo crescente per ciascun anno»
instead of constant ones. Checks a yearly schedule is non-decreasing. -/
def pianoCrescenteValido : List Euro → Bool
  | a :: b :: r => a ≤ b && pianoCrescenteValido (b :: r)
  | _ => true

/-- Effects of a pending request (c. 7). -/
structure EffettiRichiesta where
  terminiSospesi : Bool
  nuoviFermiIpoteche : Bool
  nuoveEsecuzioni : Bool
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 105 7
From the request until rejection or forfeiture: a) limitation and
forfeiture terms are suspended; b) no new vehicle detentions or mortgages
(existing ones stay); c) no new enforcement. -/
def effettiRichiesta (presentata respinta decaduta : Bool) : EffettiRichiesta :=
  let attiva := presentata && !respinta && !decaduta
  { terminiSospesi := attiva, nuoviFermiIpoteche := !attiva, nuoveEsecuzioni := !attiva }

/-- @fonte tu_versamenti 105 8
No instalments for sums subject to an art. 144 check made at any time
before the request is granted. -/
def dilazionabile (verificaArt144PrimaDellAccoglimento : Bool) : Bool := !verificaArt144PrimaDellAccoglimento

/-- @fonte tu_versamenti 105 9
Payment of the first instalment extinguishes prior enforcement unless the
auction succeeded, an assignment request was filed, the third party declared
positively or an assignment order was issued. -/
def esecuzioneEstinta (primaRataPagata incantoPositivo istanzaAssegnazione dichiarazioneTerzoPositiva assegnazioneEmessa : Bool) : Bool :=
  primaRataPagata && !incantoPositivo && !istanzaAssegnazione && !dichiarazioneTerzoPositiva && !assegnazioneEmessa

/-- @fonte tu_versamenti 105 10
Missing «otto rate, anche non consecutive»: a) automatic forfeiture; b) whole
residual immediately collectable; c) the charge cannot be rescheduled. -/
def decadenzaDilazione (rateNonPagate : Nat) : Bool := rateNonPagate ≥ 8

theorem art105c10 : decadenzaDilazione 7 = false ∧ decadenzaDilazione 8 = true := by decide

/-- @fonte tu_versamenti 105 11
During an administrative or judicial suspension of the sums, the debtor
need not pay later instalments on them; afterwards the residual, with
interest for the suspension, may be spread over the same number of unpaid
instalments or another number up to the c. 1–2 maximum. -/
def rateDopoSospensione (rateNonVersate : Nat) (richiesto : Option Nat) (massimo : Nat) : Nat :=
  match richiesto with
  | some n => min n massimo
  | none => rateNonVersate

/-- @fonte tu_versamenti 105 12
Forfeiture on some charges does not bar instalments on other charges. -/
def rateizzabile (caricoDecaduto : Bool) : Bool := !caricoDecaduto

/-- @fonte tu_versamenti 105 13
c. 1 instalments fall due on the day of each month set in the grant; may be
paid by direct debit. -/
def scadenzaRataRuolo (anno mese giornoFissato : Nat) : Data := ⟨anno, mese, giornoFissato⟩

/-- @fonte tu_versamenti 105 14
Not applicable to traditional own resources of the EU (decision 2020/2053
art. 2(1)(a)) except where compatible with the customs codes. -/
def art105Applicabile (risorsaPropriaTradizionale compatibileCodiceDoganale : Bool) : Bool :=
  !risorsaPropriaTradizionale || compatibileCodiceDoganale

/-- @fonte tu_versamenti 105 15
Requests filed up to 31 December 2024 stay under DPR 602/1973 art. 19 as at
8 August 2024. -/
def regimeRichiesta (presentazione : Data) : String :=
  if Data.leq presentazione ⟨2024, 12, 31⟩ then "DPR 602/1973 art. 19 (testo 8.8.2024)" else "art. 105"

/-! ## Art. 106 — Responsabilità sussidiaria -/

/-- @fonte tu_versamenti 106 1
If the principal debtor obtains instalments, limitation is suspended for
subsidiary co-obligors too, from the first instalment for the whole plan;
the agente informs them at once. Returns whether limitation is suspended on
day `oggi`. -/
def prescrizioneSospesaCoobbligati (primaRata finePiano oggi : Giorno) : Bool :=
  primaRata ≤ oggi && oggi ≤ finePiano

/-! ## Art. 107 — Cessione di beni culturali -/

/-- @fonte tu_versamenti 107 1
IRPEF and IRES taxpayers (not withholding agents) may cede to the State, in
full or partial payment of taxes and accessories, cultural goods of D.Lgs.
42/2004 art. 10 and works of living authors or under fifty years that the
State wants. -/
def cessioneBeniCulturaliAmmessa (soggettoIrpefIres sostituto beneArt10OOperaRecente : Bool) : Bool :=
  soggettoIrpefIres && !sostituto && beneArt10OOperaRecente

/-- @fonte tu_versamenti 107 2
The proposal, with detailed description and documents, goes to the
Ministero della cultura. -/
def propostaRicevibile (descrizioneDettagliata documentazione aMinisteroCultura : Bool) : Bool :=
  descrizioneDettagliata && documentazione && aMinisteroCultura

/-- @fonte tu_versamenti 107 3
The Ministry certifies the protected characteristics of each item and
declares the State's interest. -/
def beneAcquisibile (caratteristicheAttestate interesseDichiarato : Bool) : Bool :=
  caratteristicheAttestate && interesseDichiarato

/-- @fonte tu_versamenti 107 4
Conditions and value set by interministerial decree, after a commission
chaired by the Minister (or delegate) with two Culture, two MEF and one
Agenzia members; the proposer may ask to be heard. -/
def composizioneCommissione : Nat × Nat × Nat := (2, 2, 1)

/-- @fonte tu_versamenti 107 5
«La proposta di cessione non sospende il pagamento delle imposte.» -/
def pagamentoSospesoDaProposta (_propostaPresentata : Bool) : Bool := false

/-- @fonte tu_versamenti 107 6
Revocation at the hearing or within fifteen days after it, by deed served
on the Ministry. -/
def revocaTempestiva (audizione revoca : Giorno) : Bool := audizione ≤ revoca && revoca ≤ audizione + 15

/-- @fonte tu_versamenti 107 7
The decree issues within six months of the proposal; acceptance must be
served within two months of the decree's notice, on pain of forfeiture.
Months as 30-day spans. -/
def accettazioneTempestiva (notificaDecreto accettazione : Giorno) : Bool := accettazione ≤ notificaDecreto + 60

def decretoTempestivo (proposta decreto : Giorno) : Bool := decreto ≤ proposta + 180

/-- @fonte tu_versamenti 107 8
Movables are delivered within thirty days of the acceptance's notice;
delivery transfers ownership. -/
def consegnaTempestiva (accettazione consegna : Giorno) : Bool := consegna ≤ accettazione + 30

/-- @fonte tu_versamenti 107 9
Immovables transfer only if free of mortgages and prejudicial entries;
decree plus authenticated acceptance are the title for registration;
effective from the acceptance's notice. Returns the transfer day. -/
def trasferimentoImmobile (liberoDaGravami : Bool) (notificaAccettazione : Giorno) : Option Giorno :=
  if liberoDaGravami then some notificaAccettazione else none

/-- @fonte tu_versamenti 107 10
After transfer, refund of taxes paid between proposal and delivery or
registration, or use of the value, even in parts, for later taxes. Returns
(refundable, credit left for later taxes). -/
def usoValoreCessione (valore impostePagateNelFrattempo : Euro) (chiedeRimborso : Bool) : Euro × Euro :=
  if chiedeRimborso then (min valore impostePagateNelFrattempo, valore - min valore impostePagateNelFrattempo)
  else (0, valore)

/-- @fonte tu_versamenti 107 11
Value not used within five years may be refunded «senza corresponsione di
interessi». -/
def rimborsoResiduoCessione (residuo : Euro) (anniDalTrasferimento : Nat) : Euro :=
  if anniDalTrasferimento ≥ 5 then residuo else 0

/-- @fonte tu_versamenti 107 12
The rules also apply to the transferor's heirs. -/
def legittimatoCessione (cedente erede : Bool) : Bool := cedente || erede

/-- @fonte tu_versamenti 107 13
If the State does not want the goods, the Minister decides by decree under
c. 7 (within six months, served on the proposer). -/
def decretoRifiutoTempestivo (proposta decreto : Giorno) : Bool := decretoTempestivo proposta decreto

/-! ## Art. 108 — Compensazione volontaria con rimborsi -/

/-- @fonte tu_versamenti 108 1
When paying a refund «di ammontare superiore a 500 euro comprensivi di
interessi», the Agenzia checks for unpaid cartelle and, if any, notifies the
agente and makes the sums available to it. -/
def verificaPreRimborso (rimborsoConInteressi : Euro) (cartelleNonPagate : Bool) : Bool :=
  rimborsoConInteressi > euro 500 && cartelleNonPagate

/-- @fonte tu_versamenti 108 2
The agente proposes an offset, suspending recovery, inviting acceptance
«entro sessanta giorni». -/
def rispostaTempestiva (notificaProposta risposta : Giorno) : Bool := risposta ≤ notificaProposta + 60

/-- @fonte tu_versamenti 108 3
On acceptance, the agente applies the sums up to the total due on the roll
(transfer under art. 219 c. 1). Returns (applied to roll, left to refund). -/
def compensazioneAccettata (rimborso dovutoRuolo : Euro) : Euro × Euro :=
  (min rimborso dovutoRuolo, max 0 (rimborso - dovutoRuolo))

/-- @fonte tu_versamenti 108 4
On refusal or no timely reply the suspension ends; the sums stay available
to the agente until 31 December of the year after, for enforcement. -/
def sommeADisposizioneFino (annoMessaADisposizione : Nat) : Data := ⟨annoMessaADisposizione + 1, 12, 31⟩

/-- @fonte tu_versamenti 108 6
Also applies to refunds of indirect taxes by the Agenzia. -/
def rimborsoSoggetto108 (impostaDiretta impostaIndiretta : Bool) : Bool := impostaDiretta || impostaIndiretta

/-- @fonte tu_versamenti 108 7
Applies from the sixtieth day after the regulation of c. 5 enters into
force. -/
def art108Vigente (vigoreRegolamento oggi : Giorno) : Bool := oggi ≥ vigoreRegolamento + 60

/-- @fonte tu_versamenti 108 8
From 1 January 2011 not for rolls «di ammontare non superiore a 1.500 euro». -/
def ruoloRilevante108 (ammontareRuolo : Euro) : Bool := ammontareRuolo > euro 1500

/-! ## Art. 109 — Crediti verso la PA e ruoli -/

/-- @fonte tu_versamenti 109 1
From 2011, certified commercial and professional credits against PAs may be
offset against roll sums (charges entrusted after 30 September 2013 and in
any case by 31 December of the second year before the request); extinction
depends on checking the certificate; if the body does not pay within 60 days
of the date in it, the amount is recovered from State transfers (not SSN
current funding), failing which by enforcement against the creditor. -/
def compensazioneRuoloPA (credito dovutoRuolo : Euro) (certificatoValido : Bool) (annoAffidamento annoRichiesta : Nat) : Euro :=
  if certificatoValido && annoAffidamento + 2 ≤ annoRichiesta then min credito dovutoRuolo else 0

def recuperoDaEnte (scadenzaCertificata oggi : Giorno) (enteHaVersato : Bool) : Bool :=
  !enteHaVersato && oggi > scadenzaCertificata + 60

/-! ## Art. 110 — Quietanze -/

/-- @fonte tu_versamenti 110 1
For each payment the agente gives a receipt and records it on the
taxpayer's file. -/
def pagamentoRegistrato (quietanzaRilasciata annotataScheda : Bool) : Bool := quietanzaRilasciata && annotataScheda

/-- @fonte tu_versamenti 110 2
Receipts may also be signed by expressly authorised employees. -/
def firmatarioAmmesso (agente dipendenteAutorizzato : Bool) : Bool := agente || dipendenteAutorizzato

/-- @fonte tu_versamenti 110 3
Electronic receipts must follow the approved model. -/
def quietanzaInformaticaValida (conformeModello : Bool) : Bool := conformeModello

/-! ## Art. 111 — Interessi di mora -/

/-- @fonte tu_versamenti 111 1
After the sixty days of art. 101 c. 4, default interest at the DM rate
(average bank lending rates) runs from service of the cartella to payment on
the roll sums except penalties and interest. Rate in basis points a year. -/
def interessiMora (importoRuolo sanzioni interessi : Euro) (tassoBp : Int) (notifica pagamento : Giorno) : Euro :=
  if pagamento ≤ scadenzaPagamentoCartella notifica then 0
  else (importoRuolo - sanzioni - interessi) * tassoBp * (pagamento - notifica) / (10000 * 365)

/-! ## Art. 112 — Imputazione dei pagamenti -/

/-- A roll instalment for imputation. -/
structure RataRuolo where
  scadenza : Giorno
  imposta : Euro
  sanzione : Euro
  mora : Euro
  spese : Euro
  /-- rank of guarantee: lower = less guaranteed (c. 4) -/
  garanzia : Nat
  deriving Repr

/-- @fonte tu_versamenti 112 1
Partial payments of due instalments and advances on future ones «non puo'
rifiutare». -/
def pagamentoParzialeRifiutabile (_importo : Euro) : Bool := false

/-- @fonte tu_versamenti 112 2
With overdue instalments, payment goes to future ones only for the excess
over the overdue total including default interest and enforcement costs.
Returns (to overdue, to future). -/
def ripartizioneScadute (pagamento totaleScaduto : Euro) : Euro × Euro :=
  (min pagamento totaleScaduto, max 0 (pagamento - totaleScaduto))

/-- Applies an amount to (tax, penalty, default interest) in that order. -/
def imputaRata (x : Euro) (r : RataRuolo) : Euro × RataRuolo :=
  let i := min x r.imposta
  let x1 := x - i
  let s := min x1 r.sanzione
  let x2 := x1 - s
  let m := min x2 r.mora
  (x2 - m, { r with imposta := r.imposta - i, sanzione := r.sanzione - s, mora := r.mora - m })

/-- @fonte tu_versamenti 112 3
On overdue instalments, rata by rata from the oldest: tax, then penalty,
then default interest; enforcement costs only after all overdue
instalments and interest are paid. Instalments must be given oldest first.
Returns (residual after imputation, updated instalments). -/
def imputaScadute : Euro → List RataRuolo → Euro × List RataRuolo
  | x, [] => (x, [])
  | x, r :: rs =>
    let (x', r') := imputaRata x r
    let (x'', rs') := imputaScadute x' rs
    (x'', r' :: rs')

def imputaSpese (residuo : Euro) (rate : List RataRuolo) : Euro × List RataRuolo :=
  let tutteEstinte := rate.all fun r => r.imposta == 0 && r.sanzione == 0 && r.mora == 0
  if !tutteEstinte then (residuo, rate)
  else
    let rec go : Euro → List RataRuolo → Euro × List RataRuolo
      | x, [] => (x, [])
      | x, r :: rs => let s := min x r.spese; let (y, rs') := go (x - s) rs; (y, { r with spese := r.spese - s } :: rs')
    go residuo rate

theorem art112_ordine :
    (imputaScadute 150 [⟨1, 100, 30, 10, 5, 0⟩, ⟨2, 100, 0, 0, 0, 0⟩]).1 = 0 ∧
    ((imputaScadute 150 [⟨1, 100, 30, 10, 5, 0⟩, ⟨2, 100, 0, 0, 0, 0⟩]).2.map RataRuolo.imposta) = [0, 90] := by decide

/-- @fonte tu_versamenti 112 4
For overdue tax debts, preference to the less guaranteed taxes; among equal
guarantees, the oldest. Returns the comparison «a before b». -/
def precede (a b : RataRuolo) : Bool :=
  a.garanzia < b.garanzia || (a.garanzia == b.garanzia && a.scadenza ≤ b.scadenza)

/-- @fonte tu_versamenti 112 5
Otherwise c.c. artt. 1193 and 1194 apply (imputation by the debtor, then
interest before capital). Pure gap-filling renvoi. -/
def normeResidue112 : List String := ["c.c. 1193", "c.c. 1194"]

/-! ## Art. 113 — Nuovi possessori di immobili -/

/-- @fonte tu_versamenti 113 1
New owners (or holders of other rights in rem) are jointly liable with the
previous ones for taxes, penalties and interest for the time after the date
of the title underlying the cadastral transfer. -/
def solidaleNuovoPossessore (titolo periodoImposta : Giorno) : Bool := periodoImposta > titolo

/-- @fonte tu_versamenti 113 2
If the cadastral transfer request had no effect on the rolls, on request the
office orders that only the new holders be pursued, barring action on the
former's assets. -/
def escutibilePrecedente (volturaSenzaEffettoNeiRuoli richiestaInteressato : Bool) : Bool :=
  !(volturaSenzaEffettoNeiRuoli && richiestaInteressato)

/-! ## Art. 114 — Solidarietà per l'imposta sui redditi -/

/-- @fonte tu_versamenti 114 1
When the taxable event is unitary for several persons, each is jointly
liable, with recourse against the others pro rata of their income shares.
Returns the recourse against one other co-obligor. -/
def rivalsaCoobbligato (pagato : Euro) (quotaAltro : Int × Int) : Euro := pagato * quotaAltro.1 / quotaAltro.2

/-- @fonte tu_versamenti 114 2
No joint liability if the income belongs to several persons under rights in
rem of different nature. -/
def solidarietaReddito (presuppostoUnitario dirittiRealiDiversi : Bool) : Bool :=
  presuppostoUnitario && !dirittiRealiDiversi

/-! ## Art. 115 — Solidarietà IRPEF dei familiari -/

/-- @fonte tu_versamenti 115 1
Persons whose income was cumulated with the roll debtor's are jointly
liable for tax, penalties and interest. -/
def solidaleCumulo (redditiCumulati cumuloSoloAliquota : Bool) : Bool := redditiCumulati || cumuloSoloAliquota

/-- @fonte tu_versamenti 115 2
«La responsabilita' solidale stabilita dal comma 1 opera anche nella ipotesi
in cui non si fa luogo … al computo cumulativo dei redditi ai soli fini della
determinazione dell'aliquota.» Encoded as: solidarity also where incomes are
cumulated only for the rate (`cumuloSoloAliquota`).
@parziale the «non si fa luogo» wording is ambiguous (it can also be read as
the case where no cumulation is made at all, which would leave c. 3 almost
empty); the cumulation facts are inputs -/
theorem art115c2 : solidaleCumulo false true = true := rfl

/-- @fonte tu_versamenti 115 3
Otherwise, the persons of TU redditi art. 4 c. 1 a) and b) are jointly liable
up to the value of goods transferred by the taxpayer, for taxes of the year
of transfer and earlier. Returns the cap. -/
def limiteSolidarietaFamiliari (valoreBeniCeduti : Euro) (annoImposta annoCessione : Nat) : Euro :=
  if annoImposta ≤ annoCessione then valoreBeniCeduti else 0

/-! ## Art. 116 — Solidarietà del sostituito -/

/-- @fonte tu_versamenti 116 1
If the withholding agent is on the roll for income on which it neither
withheld finally nor paid, the payee is jointly liable. -/
def sostituitoCoobbligato (ritenutaImpostaOperata versata : Bool) : Bool := !ritenutaImpostaOperata && !versata

/-! ## Art. 117 — Liquidatori, amministratori e soci -/

/-- @fonte tu_versamenti 117 1
Liquidators who do not pay the taxes from the liquidation assets answer
personally unless they prove payment of tax claims before assignments to
members or payment of higher-ranking claims; liability up to the tax claims
that would have been satisfied in the ranking. -/
def responsabilitaLiquidatore (creditiTributariCapienti : Euro) (provaPagamento provaCreditiSuperiori : Bool) : Euro :=
  if provaPagamento || provaCreditiSuperiori then 0 else creditiTributariCapienti

/-- @fonte tu_versamenti 117 2
The same applies to directors in office at dissolution if no liquidators
were appointed. -/
def responsabileComeLiquidatore (liquidatore amministratoreAlloScioglimento liquidatoriNominati : Bool) : Bool :=
  liquidatore || (amministratoreAlloScioglimento && !liquidatoriNominati)

/-- @fonte tu_versamenti 117 3
Members who received money or goods in the last two periods before
liquidation or during it answer up to their value; the value is presumed
proportional to their capital share, «salva la prova contraria». -/
def responsabilitaSocio (valoreRicevuto : Option Euro) (totaleAssegnato : Euro) (quotaCapitale : Int × Int) : Euro :=
  valoreRicevuto.getD (totaleAssegnato * quotaCapitale.1 / quotaCapitale.2)

/-- @fonte tu_versamenti 117 4
Extended to directors who in the last two periods made liquidation
operations or hid company assets, also by bookkeeping omissions. -/
def amministratoreResponsabile (operazioniLiquidazione occultamento : Bool) (periodiPrimaLiquidazione : Nat) : Bool :=
  (operazioniLiquidazione || occultamento) && periodiPrimaLiquidazione ≤ 2

/-- @fonte tu_versamenti 117 5
Liability is established by a reasoned act served under TU adempimenti art.
266. -/
def accertamentoResponsabilitaValido (motivato notificatoArt266 : Bool) : Bool := motivato && notificatoArt266

/-- @fonte tu_versamenti 117 6
Appeal under TU giustizia tributaria; art. 118 c. 1 (administrative
suspension) applies. -/
def sospendibileArt118 (ricorsoProposto : Bool) : Bool := ricorsoProposto

/-! ## Art. 118 — Sospensione amministrativa -/

/-- @fonte tu_versamenti 118 1
An appeal against the roll does not suspend collection; the office may
suspend it, wholly or partly, until the first-instance judgment, by reasoned
act; revocable on well-founded danger. -/
def riscossioneSospesa (sospensioneDisposta revocata sentenzaPubblicata : Bool) : Bool :=
  sospensioneDisposta && !revocata && !sentenzaPubblicata

/-- @fonte tu_versamenti 118 2
Sums suspended and due after the judgment bear interest «al tasso del 4,5
per cento annuo». -/
def interessiSospensione (somma : Euro) (giorni : Int) : Euro := somma * 45 * giorni / (1000 * 365)

theorem art118_anno : interessiSospensione 100000 365 = 4500 := by decide

/-! ## Art. 119 — Situazioni eccezionali -/

/-- @fonte tu_versamenti 119 1
In exceptional situations (general or of a significant area) collection may
be suspended by DM «per non piu' di dodici mesi». -/
def sospensioneEccezionaleAmmessa (situazioneEccezionale : Bool) (mesi : Nat) : Bool :=
  situazioneEccezionale && mesi ≤ 12

/-! ## Art. 120 — Sospensione legale -/

/-- Grounds of art. 120 c. 2 a)–e). -/
inductive MotivoSospensione
  | a_prescrizioneDecadenzaAnteriore | b_sgravio | c_sospensioneAmministrativa
  | d_sospensioneGiudiziale | d_sentenzaAnnullamento | e_pagamentoAnteriore | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 120 2
The debtor's declaration must be filed, on pain of forfeiture, within sixty
days of service of the first useful collection act (or of a precautionary
or enforcement act), documenting one of grounds a)–e). -/
def dichiarazioneValida (m : MotivoSospensione) (notificaPrimoAtto presentazione : Giorno) (reiterata : Bool) : Bool :=
  m != .altro && presentazione ≤ notificaPrimoAtto + 60 && !reiterata

/-- @fonte tu_versamenti 120 1
On a c. 2 declaration the «concessionari» must immediately suspend any
collection, limited to the items of the acts indicated. -/
def sospensioneLegale (m : MotivoSospensione) (notificaPrimoAtto presentazione : Giorno) (reiterata : Bool) : Bool :=
  dichiarazioneValida m notificaPrimoAtto presentazione reiterata

/-- @fonte tu_versamenti 120 3
Within ten days the concessionario sends the declaration to the creditor,
which informs the debtor and the concessionario; until then the art. 150
c. 1 term is suspended. -/
def trasmissioneTempestiva120 (presentazione trasmissione : Giorno) : Bool := trasmissione ≤ presentazione + 10

/-- @fonte tu_versamenti 120 4
Repeated declarations are not allowed and never suspend collection (the
`reiterata` flag of `dichiarazioneValida`). -/
theorem art120c4 (m : MotivoSospensione) (n p : Giorno) : sospensioneLegale m n p true = false := by
  simp [sospensioneLegale, dichiarazioneValida]

/-- @fonte tu_versamenti 120 5
If the creditor does not answer within 220 days of the declaration, the
items are annulled by law and the concessionario discharged; not for
grounds outside c. 2, nor for judicial or administrative suspension, nor for
a non-final annulling judgment. -/
def annullamentoDiDiritto (m : MotivoSospensione) (sentenzaNonDefinitiva : Bool) (presentazione oggi : Giorno)
    (rispostaEnte : Bool) : Bool :=
  !rispostaEnte && oggi > presentazione + 220 &&
    (m == .a_prescrizioneDecadenzaAnteriore || m == .b_sgravio || m == .e_pagamentoAnteriore ||
      (m == .d_sentenzaAnnullamento && !sentenzaNonDefinitiva))

/-- @fonte tu_versamenti 120 6
False documentation: administrative penalty «dal 100 al 200 per cento» of the
sums due, minimum 258 euro, besides criminal liability. Returns (min, max). -/
def sanzioneDocumentazioneFalsa (somme : Euro) : Euro × Euro :=
  (max (euro 258) somme, max (euro 258) (2 * somme))

/-- @fonte tu_versamenti 120 7
The concessionari must give creditors «il massimo supporto» to automate
transmission of annulments and suspensions.
@parziale a duty of best effort with no measurable content -/
def obbligoSupporto (concessionario : Bool) : Bool := concessionario

end LeanLeggi.Codice.Versamenti
