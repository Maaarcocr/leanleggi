import LeanLeggi.Codice.ImposteRedditi.CollegamentiB
import LeanLeggi.Codice.ImposteRedditi.Art105_108
import LeanLeggi.Codice.Versamenti.Art001_010
import LeanLeggi.Codice.Collegamenti.VersamentiRedditi
import LeanLeggi.Codice.Collegamenti.VersamentiSanzioni
/-!
# Scenario: IRES of an SRL (TU redditi → TU versamenti)

## Facts

"Alfa S.r.l.", resident, calendar-year period 2027 (art. 85 c. 2), accounts
under the civil code, ISA activity within the DM revenue limit. Amounts in
euro (cents in the theorems).

Profit and loss account 2027 (art. 2425 c.c.):

| item | euro |
|---|---|
| A) valore della produzione | 5,480,000 |
| B) costi della produzione | 3,900,000 |
| of which B10 a)–b) ammortamenti | 200,000 |
| of which non-deductible costs (B14) | 50,000 |
| C) interessi attivi | 20,000 |
| C) interessi passivi | 600,000 |
| **utile ante imposte** | **1,000,000** |

No leasing fees, no interest or ROL carried forward from earlier periods.
Tax losses of earlier periods (not of the first three periods) 300,000.
IRES net tax declared for 2026: 150,000, paid on account in 2027.

## Hand computation

1. **ROL** (TU redditi art. 105 c. 4: «la differenza tra il valore e i costi
   della produzione … con esclusione delle voci di cui al numero 10), lettere
   a) e b), e dei canoni di locazione finanziaria …, assunti nella misura
   risultante dall'applicazione delle disposizioni volte alla determinazione
   del reddito di impresa»). The 50,000 of non-deductible costs are not
   costs at tax value, so B at tax value is 3,850,000:
   ROL = 5,480,000 − (3,850,000 − 200,000) = **1,830,000**; 30 % = 549,000.
2. **Deductible interest** (art. 105 c. 1 a): up to interest income,
   20,000; c. 2: the excess 580,000 «e' deducibile nel limite … del 30 per
   cento del risultato operativo lordo», 549,000): 20,000 + 549,000 =
   **569,000**. Non-deductible **31,000**, carried forward (c. 5). No ROL
   surplus to carry (c. 7: 549,000 < 580,000).
3. **Reddito complessivo** (art. 92 c. 1: «apportando all'utile … le
   variazioni in aumento»): 1,000,000 + 50,000 + 31,000 = **1,081,000**.
4. **Losses** (art. 93 c. 1: «in misura non superiore all'80 per cento del
   reddito imponibile»): cap 864,800 ≥ 300,000, all **300,000** used,
   nothing left. Net income **781,000**.
5. **IRES** (art. 86 c. 1, «aliquota del 24 per cento»): **187,440**.
6. **Saldo** (art. 88 c. 1: «I versamenti eseguiti … in acconto … si
   scomputano dall'imposta»): 187,440 − 150,000 = **37,440**.
7. **Acconto 2028** (TU versamenti art. 72 c. 1: «100 per cento
   dell'imposta relativa al periodo precedente»): **187,440**; ISA subject,
   c. 4 «in due rate ciascuna nella misura del 50 per cento»: **93,720 +
   93,720**.
8. **Instalments** (TU versamenti art. 10 c. 1: «in rate mensili di uguale
   importo … completato entro il 16 dicembre»): saldo + first acconto
   = 131,160 due in June (month 6) can be split in at most 7 instalments
   (June–December); in 7: 18,737.16 then 6 × 18,737.14; 8 instalments are
   refused. Each falls on the 16th (art. 10 c. 4).
9. **Next period** (2028: interest expense 400,000, income 20,000, same
   ROL): carried-forward 31,000 is deducted because «la somma degli interessi
   attivi … e del 30 per cento del [ROL]» (569,000) exceeds the period's
   interest expense (400,000) by 169,000 (art. 105 c. 5); all 431,000 is
   deductible, and 549,000 − 380,000 − 31,000 = 138,000 of 30 % ROL is
   carried forward (c. 7).

### Variant B: losses above the 80 % cap

Losses brought forward 1,000,000. Art. 93 c. 1: used 864,800 (80 % of
1,081,000), **135,200** carried on. Net income 216,200; IRES **51,888**.
Acconti paid 150,000 exceed the tax: excess **98,112** (TU redditi art. 89
c. 1; TU versamenti art. 74 c. 1). Acconto 2028 = 51,888, in two ISA
instalments of 25,944; carried forward, the excess wipes out both
(art. 74 c. 4: «computate in diminuzione … dalla prima rata … e, per il
residuo, da quello della seconda rata»).

### Variant C: short first instalment of the acconto 2028

If in variant A only 30,000 of the first 93,720 instalment is paid, the
shortfall 63,720 bears the art. 38 c. 1 penalty of TU sanzioni (25 %,
15,930) under TU versamenti art. 74 c. 2. Assuming the 2028 return shows
the same 187,440 (c. 3 b) measures against «la somma che risulterebbe
dovuta a titolo di acconto sulla base della dichiarazione relativa al
periodo di imposta in corso»), 30,000 is below 40 % of it (74,976), so the
c. 3 b) exemption does not apply.

All the steps agree with the model (no fix needed in the encodings). The
link «art. 72 c. 1 for IRES» was missing: `VersamentiRedditi.accontoIresC`
was added for this scenario.
-/
namespace LeanLeggi.Codice.Scenari
open LeanLeggi.Codice
open LeanLeggi.Codice.ImposteRedditi
open LeanLeggi.Codice.Collegamenti

namespace ImpreseIres

/-! ### Facts (cents) -/

def valoreProduzione : Euro := 548000000
def costiProduzione : Euro := 390000000
def ammortamenti : Euro := 20000000
def costiIndeducibili : Euro := 5000000
def interessiAttivi : Euro := 2000000
def interessiPassivi : Euro := 60000000
def perditePregresse : Euro := 30000000
def accontiVersati : Euro := 15000000

def utileAnteImposte : Euro := valoreProduzione - costiProduzione + interessiAttivi - interessiPassivi

theorem ires_utile : utileAnteImposte = 100000000 := by decide

/-! ### Step 1–2: art. 105 -/

/-- ROL at tax values: the non-deductible costs are taken out of B. -/
def rol : Euro := ParteB.A105.rol valoreProduzione (costiProduzione - costiIndeducibili) ammortamenti 0

theorem ires_rol : rol = 183000000 := by decide

def periodo2027 : ParteB.A105.Periodo := ⟨interessiPassivi, interessiAttivi, 0, 0, rol, []⟩

theorem ires_interessiDeducibili : ParteB.A105.deducibile periodo2027 = 56900000 := by decide
theorem ires_interessiRiportati : ParteB.A105.passiviDaRiportare periodo2027 = 3100000 := by decide
theorem ires_rolRiportato : ParteB.A105.rolDaRiportare periodo2027 = 0 := by decide

/-! ### Step 3: art. 92 -/

def variazioniAumento : Euro :=
  costiIndeducibili + (interessiPassivi - ParteB.A105.deducibile periodo2027)

def redditoComplessivo : Euro := ParteB.A92.redditoComplessivo utileAnteImposte variazioniAumento 0

theorem ires_redditoComplessivo : redditoComplessivo = 108100000 := by decide

/-! ### Step 4–5: artt. 93, 86 -/

theorem ires_perdite : ParteB.A93.utilizzo perditePregresse redditoComplessivo = (30000000, 0) := by decide

def imponibile : Euro := redditoComplessivo - (ParteB.A93.utilizzo perditePregresse redditoComplessivo).1

theorem ires_imponibile : imponibile = 78100000 := by decide
theorem ires_imposta : ParteB.A86.imposta imponibile = 18744000 := by decide

/-- The losses and the IRES excess as the links between periods (art. 85 c. 1). -/
theorem ires_collegamentoPeriodi :
    let c := ImposteRedditi.Collegamenti.collegamentoPeriodiC 0 0 accontiVersati
      (ParteB.A86.imposta imponibile) .riporto perditePregresse redditoComplessivo
    c.eccedenzaRiportataArt89 = 0 ∧ c.perditeRiportateArt93 = 0 := by decide

/-! ### Step 6: art. 88 -/

theorem ires_saldo : ParteB.A88.impostaNetta (ParteB.A86.imposta imponibile) accontiVersati 0 = 3744000 := by
  decide

/-! ### Step 7: TU versamenti art. 72 -/

def dichiarazione2027 : VersamentiRedditi.FattiIres := { imponibile := imponibile }

theorem ires_acconto2028 : VersamentiRedditi.accontoIresC (some dichiarazione2027) { imponibile := 0 } = 18744000 := by
  decide

theorem ires_rateAcconto :
    Versamenti.rateAccontoISA (VersamentiRedditi.accontoIresC (some dichiarazione2027) { imponibile := 0 }) true =
      some (9372000, 9372000) := by decide

/-! ### Step 8: TU versamenti art. 10 -/

def giugno : Euro := 3744000 + 9372000

theorem ires_rateazione :
    Versamenti.pianoRateale giugno 7 6 false false =
      some [(6, 1873716), (7, 1873714), (8, 1873714), (9, 1873714), (10, 1873714), (11, 1873714), (12, 1873714)] := by
  decide

theorem ires_rateazione_oltre_dicembre : Versamenti.pianoRateale giugno 8 6 false false = none := by decide

theorem ires_scadenzaRata : Versamenti.scadenzaRata 2028 7 = ⟨2028, 7, 16⟩ := rfl

/-! ### Step 9: art. 105 in 2028 -/

def periodo2028 : ParteB.A105.Periodo :=
  ⟨40000000, 2000000, 0, ParteB.A105.passiviDaRiportare periodo2027, rol, []⟩

theorem ires2028_deducibili : ParteB.A105.deducibile periodo2028 = 43100000 := by decide
theorem ires2028_nessunResiduo : ParteB.A105.passiviDaRiportare periodo2028 = 0 := by decide
theorem ires2028_rolRiportato : ParteB.A105.rolDaRiportare periodo2028 = 13800000 := by decide

/-! ### Variant B: losses above the cap -/

def perditeB : Euro := 100000000

theorem iresB_perdite : ParteB.A93.utilizzo perditeB redditoComplessivo = (86480000, 13520000) := by decide

def imponibileB : Euro := redditoComplessivo - (ParteB.A93.utilizzo perditeB redditoComplessivo).1

theorem iresB_imposta : ParteB.A86.imposta imponibileB = 5188800 := by decide

theorem iresB_eccedenza :
    ParteB.A89.eccedenza 0 0 accontiVersati (ParteB.A86.imposta imponibileB) = 9811200 ∧
    VersamentiRedditi.eccedenzaAccontoIresC accontiVersati { imponibile := imponibileB } = 9811200 := by decide

theorem iresB_collegamentoPeriodi :
    let c := ImposteRedditi.Collegamenti.collegamentoPeriodiC 0 0 accontiVersati
      (ParteB.A86.imposta imponibileB) .riporto perditeB redditoComplessivo
    c.eccedenzaRiportataArt89 = 9811200 ∧ c.perditeRiportateArt93 = 13520000 := by decide

theorem iresB_accontoAzzerato :
    let a := VersamentiRedditi.accontoIresC (some { imponibile := imponibileB }) { imponibile := 0 }
    Versamenti.rateAccontoISA a true = some (2594400, 2594400) ∧
    Versamenti.accontoAlNettoEccedenze 2594400 2594400 9811200 = (0, 0) := by decide

/-! ### Variant C: short first acconto instalment -/

theorem iresC_sanzione : VersamentiSanzioni.sanzioneCarenzaAcconto 9372000 3000000 = 1593000 := by decide

theorem iresC_nonEsente :
    Versamenti.sanzioneAccontoEsclusa
      { irpef := false, impostaNettaAnno := 18744000, accontoDovutoAnno := 18744000,
        primaRata := 3000000, totaleVersato := 3000000, casoConiugi := false } .prima false = false := by
  decide

end ImpreseIres
end LeanLeggi.Codice.Scenari
