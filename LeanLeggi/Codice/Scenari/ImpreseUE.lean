import LeanLeggi.Codice.ImposteRedditi.Art081_093
import LeanLeggi.Codice.Versamenti.AllegatiAB
import LeanLeggi.Codice.Versamenti.Art033_047
/-!
# Scenario: a dividend from an EU subsidiary; interest and royalties to an EU parent

## Facts

"Gamma S.p.A.", Italian resident, IAS not adopted, is owned 100 % for three
years by "Delta GmbH" (Germany, subject to the Körperschaftsteuer, beneficial
owner of what it receives). Gamma owns 100 % of "Epsilon GmbH" (Germany)
since 2020. In 2027:

* Epsilon pays Gamma a dividend of 1,000,000 euro, not deductible for
  Epsilon in Germany.
* Gamma pays Delta 200,000 of interest on an intra-group loan (at 6 %; the
  normal value of TU redditi art. 119 c. 4 is 4 %, i.e. 133,333.33) and
  300,000 of royalties for the use of patents. Delta's residence certificate
  is issued on 1 February 2027 and handed over on 1 March 2027; the payment
  is on 30 June 2027.

## Hand computation

1. **Dividend** (TU redditi art. 98 c. 4: «Verificandosi la condizione
   dell'articolo 46, comma 2, lettera a), ultimo periodo, l'esclusione del
   comma 2 si applica agli utili provenienti da soggetti di cui all'articolo
   82, comma 1, lettera d) … se diversi da quelli residenti … in Stati … a
   regime fiscale privilegiato»; c. 2: «esclusi … per il 95 per cento»):
   taxable **50,000**; IRES 24 % (art. 86 c. 1) **12,000**. Same holding in a
   privileged-tax State with only the art. 162 c. 2 a) proof: 50 %
   excluded, 500,000 taxable (IRES 120,000); with no proof the full
   1,000,000 (IRES 240,000).
2. **Interest and royalties: is Gamma a qualifying payer?** TU versamenti
   art. 53 c. 1 a): «societa' … che rivestono una delle forme previste
   dall'allegato A …, che risiedono … nel territorio dello Stato e sono
   assoggettate … all'imposta sul reddito delle societa'»: Allegato A h)
   «società per azioni» — yes.
3. **Is Delta a qualifying beneficiary?** c. 4 a): form in Allegato A c)
   («Gesellschaft mit beschränkter Haftung»), EU resident, subject to a tax
   in Allegato B (item 3, «Körperschaftsteuer in Germania»), payments taxed
   under it (b)), beneficial owner (c)) — yes.
4. **Holding** (c. 2 b): «la societa' che riceve il pagamento … detiene
   direttamente una percentuale non inferiore al 25 per cento dei diritti di
   voto nella societa' che effettua il pagamento»; e): «ininterrottamente
   per almeno un anno») — yes; c. 3 a) 2) patents and b) loans qualify.
5. **Documentation** (c. 6: «entro la data del pagamento …; produce effetti
   per un anno a decorrere dalla data di rilascio»): delivered before
   payment, payment within the year — yes.
6. **Normal value** (c. 5: «l'esenzione di cui al comma 1 si applica
   limitatamente al medesimo valore normale»): of the 200,000 interest only
   **133,333.33** is exempt; the excess **66,666.67** falls under the
   ordinary withholding of art. 48 c. 6 (26 % «a titolo d'imposta» for
   non-residents): **17,333.33**. Royalties at arm's length: exempt in full.
7. **Without the exemption** (e.g. certificate handed over on 1 July 2027,
   after payment; or Delta's stake held for only 11 months): interest 26 %
   = **52,000**; royalties: art. 38 c. 4, «ritenuta del 30 per cento a
   titolo di imposta sulla parte imponibile»: on the whole 300,000,
   **90,000**.

The "parte imponibile" of royalties paid to a non-resident company is not
defined by the testi unici (TU redditi art. 63 c. 1 cuts 25 % only for the
art. 55 c. 2 a) income of authors and inventors outside a business): it
stays an input, here the whole amount.

All steps agree with the model. Documentation (art. 53 c. 6) and the
normal-value cap (c. 5) are separate encodings that `esenzioneInteressiCanoni`
does not consult; they are composed here.
-/
namespace LeanLeggi.Codice.Scenari
open LeanLeggi.Codice
open LeanLeggi.Codice.ImposteRedditi
open LeanLeggi.Codice.Versamenti.Allegati53

namespace ImpreseUE

/-! ### Step 1: the dividend -/

def dividendoUE : ParteB.A98.Dividendo := ⟨100000000, false, false, true, false, false, false⟩

theorem ue_dividendoImponibile : ParteB.A98.quotaImponibile dividendoUE = 5000000 := by decide
theorem ue_iresDividendo : ParteB.A86.imposta (ParteB.A98.quotaImponibile dividendoUE) = 1200000 := by decide

theorem ue_dividendoParadiso :
    ParteB.A98.quotaImponibile { dividendoUE with paradiso := true, prova162c2a := true } = 50000000 ∧
    ParteB.A98.quotaImponibile { dividendoUE with paradiso := true } = 100000000 := by decide

/-- A dividend deductible abroad (art. 46 c. 2 a) last period not met) is
taxed in full. -/
theorem ue_dividendoDeducibileEstero :
    ParteB.A98.quotaImponibile { dividendoUE with indeducibileEstero := false } = 100000000 := by decide

/-! ### Steps 2–5: art. 53 with Allegati A and B -/

def gamma : SocietaAllegatoA := { stato := .italia, denominazione := "società per azioni" }
def deltaForma : SocietaAllegatoA := { stato := .germania, denominazione := "Gesellschaft mit beschränkter Haftung" }
def kst : Imposta := ⟨.germania, "Körperschaftsteuer"⟩

def delta : Versamenti.Beneficiario53 := beneficiario deltaForma true false kst false true kst true

theorem ue_allegati : inAllegatoA gamma = true ∧ inAllegatoA deltaForma = true ∧ inAllegatoB kst = true := by decide

theorem ue_pagatore : pagatoreQualificato gamma true true false delta false = true := by decide
theorem ue_beneficiario : Versamenti.requisitiBeneficiario delta = true := by decide

def partecipazione (mesi : Nat) : Versamenti.Partecipazioni := ⟨0, 100, none, mesi, true⟩

theorem ue_partecipazione :
    Versamenti.requisitiPartecipazione (partecipazione 36) = true ∧
    Versamenti.requisitiPartecipazione (partecipazione 11) = false := by decide

theorem ue_esenzione :
    Versamenti.esenzioneInteressiCanoni true delta (partecipazione 36) .interesse = true ∧
    Versamenti.esenzioneInteressiCanoni true delta (partecipazione 36) .canoneBrevetti = true := by decide

/-- Day numbers in 2027 (1 = 1 January). -/
def rilascio : Giorno := 32     -- 1 February
def consegna : Giorno := 60     -- 1 March
def pagamento : Giorno := 181   -- 30 June

theorem ue_documentazione :
    Versamenti.documentazioneEfficace rilascio consegna pagamento = true ∧
    Versamenti.documentazioneEfficace rilascio 182 pagamento = false := by decide

/-! ### Step 6: normal value -/

def interessi : Euro := 20000000
def valoreNormale : Euro := 13333333
def canoni : Euro := 30000000

theorem ue_interessiEsenti : Versamenti.importoEsente interessi valoreNormale true = 13333333 := by decide

theorem ue_ritenutaEccedenza :
    Versamenti.ritenutaAltriRedditiCapitale (interessi - Versamenti.importoEsente interessi valoreNormale true)
      false true = (1733333, .imposta) := by decide

theorem ue_canoniEsenti : Versamenti.importoEsente canoni canoni true = canoni := by decide

/-! ### Step 7: without the exemption -/

theorem ue_senzaEsenzione :
    Versamenti.ritenutaAltriRedditiCapitale interessi false true = (5200000, .imposta) ∧
    Versamenti.ritenutaArt38c4 canoni false = 9000000 := by decide

end ImpreseUE
end LeanLeggi.Codice.Scenari
