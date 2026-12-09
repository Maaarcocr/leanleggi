import LeanLeggi.Codice.ImposteRedditi.CollegamentiB
import LeanLeggi.Codice.ImposteRedditi.Art105_108
import LeanLeggi.Codice.ImposteRedditi.Art157_163
import LeanLeggi.Codice.ImposteRedditi.Art201_215
import LeanLeggi.Codice.ImposteRedditi.Art216_231
import LeanLeggi.Codice.ImposteRedditi.Art232_243
import LeanLeggi.Codice.ImposteRedditi.Art269_280
import LeanLeggi.Codice.ImposteRedditi.Art301_307
import LeanLeggi.Codice.ImposteRedditi.Art322_326
import LeanLeggi.Codice.ImposteRedditi.Art333_339bis
import LeanLeggi.Codice.ImposteRedditi.Art361_370
import LeanLeggi.Codice.ImposteRedditi.Art371_377
/-!
# TU imposte sui redditi: links inside the act, artt. 201–377

Wired variants of the special regimes (`ParteC`) and of the transitional,
Pillar Two and building-bonus articles (`ParteD`), plus the art. 56 link to
art. 304. Conventions as in `CollegamentiA`.
-/
namespace LeanLeggi.Codice.ImposteRedditi.Collegamenti
set_option linter.constructorNameAsVariable false
open LeanLeggi.Codice

/-! ## Art. 56 c. 6-ter ← art. 304 c. 1 -/

/-- @fonte tu_imposte_redditi 56 6-ter
«l'aliquota di cui all'articolo 304, commi da 1 a 5», read off the art. 304
c. 1 tax on 100 cents of an ordinary gain.
@collega tu_imposte_redditi 304 1 -/
def aliquotaArt304 : Int :=
  (ParteD.sostitutivaRedditiDiversi 100 false false false false false ⟨2026, 1, 1⟩).getD 0

theorem aliquotaArt304_eq : aliquotaArt304 = 26 := by decide

/-- @fonte tu_imposte_redditi 56 6-ter
@collega tu_imposte_redditi 304 1 -/
def tassazioneDifferenzialeC (differenziale compensatoNelPeriodo : Euro) (corrispettivoPrestazione : Bool) :
    Euro × Euro :=
  ParteA.tassazioneDifferenziale differenziale compensatoNelPeriodo aliquotaArt304 corrispettivoPrestazione

theorem tassazioneDifferenzialeC_eq (d c : Euro) (p : Bool) :
    tassazioneDifferenzialeC d c p = ParteA.tassazioneDifferenziale d c 26 p := by
  simp [tassazioneDifferenzialeC, aliquotaArt304_eq]

/-- On any differential, the art. 56 tax equals the art. 304 c. 1 tax on the
same amount. -/
theorem art56_art304_stessa_imposta (d : Euro) :
    some (tassazioneDifferenzialeC d 0 false).1 =
      ParteD.sostitutivaRedditiDiversi d false false false false false ⟨2026, 1, 1⟩ := by
  have h1 : (tassazioneDifferenzialeC d 0 false).1 = d * 26 / 100 := by
    simp [tassazioneDifferenzialeC, aliquotaArt304_eq, ParteA.tassazioneDifferenziale, pct]
  have h2 : ParteD.sostitutivaRedditiDiversi d false false false false false ⟨2026, 1, 1⟩ =
      some (d * 2600 / 10000) := by
    simp [ParteD.sostitutivaRedditiDiversi, ParteD.aliquotaPB, pct]
  rw [h1, h2]
  congr 1
  unfold Euro at *
  omega

/-! ## Art. 203 c. 2 ← art. 205 cc. 2–3 -/

/-- @fonte tu_imposte_redditi 203 2
The 10 % rate for agreed-rent leases, with «estensione» computed by art. 205
c. 2 (state of emergency in the five years before 28 May 2014) or c. 3
(2016 earthquake «zona rossa»).
@collega tu_imposte_redditi 205 2
@collega tu_imposte_redditi 205 3 -/
def estensioneArt205 (deliberaEmergenza : Option (Nat × Nat × Nat)) (comuneSisma2016 ordinanzaZonaRossa : Bool) :
    Bool :=
  (deliberaEmergenza.map ParteC.A205.emergenzaNeiCinqueAnni).getD false
    || ParteC.A205.zonaRossa comuneSisma2016 ordinanzaZonaRossa

/-- @fonte tu_imposte_redditi 203 2
@collega tu_imposte_redditi 205 2 -/
def cedolareC (canoneAnnuo : Euro) (canoneConcordato comuneAltaTensione : Bool)
    (deliberaEmergenza : Option (Nat × Nat × Nat)) (comuneSisma2016 ordinanzaZonaRossa : Bool) : Euro :=
  ParteC.A203.cedolare ⟨canoneAnnuo, canoneConcordato, comuneAltaTensione,
    estensioneArt205 deliberaEmergenza comuneSisma2016 ordinanzaZonaRossa⟩

theorem cedolareC_esempio :
    cedolareC 1000000 true false (some (2012, 5, 20)) false false = 100000 ∧
    cedolareC 1000000 true false (some (2015, 1, 1)) false false = 210000 := by decide

/-! ## Art. 204 c. 1 ← art. 39 c. 1 -/

/-- @fonte tu_imposte_redditi 204 1
«reddito determinato ai sensi dell'articolo 39, comma 1»: the average ordinary
income from the cadastral tariff (or direct estimate).
@collega tu_imposte_redditi 39 1 -/
def redditoMinimoC (redditoContratto : Euro) (tariffaPerConsistenza : Option (Euro × Int)) (stimaDiretta : Euro) :
    Euro :=
  ParteC.A204.redditoMinimo redditoContratto (ParteA.redditoMedioOrdinario tariffaPerConsistenza stimaDiretta)

theorem redditoMinimoC_eq (r : Euro) (t : Option (Euro × Int)) (s : Euro) :
    redditoMinimoC r t s = ParteC.A204.redditoMinimo r (ParteA.redditoMedioOrdinario t s) := rfl

/-! ## Art. 213 c. 1 ← art. 307 c. 4 -/

/-- @fonte tu_imposte_redditi 213 1
«l'aliquota di cui all'articolo 307», read off the art. 307 c. 4 tax on a
result of 10,000 cents.
@collega tu_imposte_redditi 307 4 -/
def aliquotaArt307 : ImposteRedditi.VocC.Frazione :=
  ((ParteD.risultatoGestione ⟨10000, 0, 0, 0, 0, 0, 0, 0, 0⟩ 0).2, 10000)

theorem aliquotaArt307_eq : aliquotaArt307 = (2600, 10000) := by decide

/-- @fonte tu_imposte_redditi 213 1
@collega tu_imposte_redditi 307 4 -/
def impostaAssicurazioniC (risultatoNetto : Euro) : Euro := ParteC.A213.imposta aliquotaArt307 risultatoNetto

/-- The art. 213 tax is the art. 307 rate: 26 % of the net result. -/
theorem impostaAssicurazioniC_26 (x : Euro) : impostaAssicurazioniC x = ParteC.A213.imposta (26, 100) x := by
  simp [impostaAssicurazioniC, aliquotaArt307_eq, ParteC.A213.imposta, ImposteRedditi.VocC.quota]
  unfold Euro at *
  omega

/-! ## Art. 224 c. 5 ← art. 161 c. 1 a), b) -/

/-- @fonte tu_imposte_redditi 224 1
«soggetti di cui all'articolo 161, comma 1, lettere a) e b)», by art. 161's
own classification.
@collega tu_imposte_redditi 161 1 a
@collega tu_imposte_redditi 161 1 b -/
def erogatoreArt161ab (soggettoD38OConfidiOMicrocredito : Bool) (b : ParteB.A161.Bilancio) : Bool :=
  let q := ParteB.A161.qualifica soggettoD38OConfidiOMicrocredito b
  q == .intermediario || q == .partecipazioneFinanziaria

/-- @fonte tu_imposte_redditi 224 1
The bonus surtax applies to pay from an art. 161 c. 1 a) or b) entity, as
classified by art. 161.
@collega tu_imposte_redditi 161 1 -/
def soggettaC (dirigenteOCollaboratoreFinanziario : Bool) (soggettoD38OConfidiOMicrocredito : Bool)
    (b : ParteB.A161.Bilancio) (parteFissa variabile versatoTerzoSettore : Euro) : Bool :=
  ParteC.A224.soggetta ⟨dirigenteOCollaboratoreFinanziario, erogatoreArt161ab soggettoD38OConfidiOMicrocredito b,
    parteFissa, variabile, versatoTerzoSettore⟩

/-- A holding whose assets are 60 % holdings in intermediaries pays bonuses
under the surtax. -/
theorem soggettaC_esempio :
    soggettaC true false ⟨60, 100, 0, 100, 0, 100⟩ 1000 4000 0 = true ∧
    soggettaC true false ⟨10, 100, 0, 100, 0, 100⟩ 1000 4000 0 = false := by decide

/-- Art. 161 c. 1 b) defines «societa' di partecipazione finanziaria» as «i
soggetti che esercitano in via esclusiva o prevalente l'attivita' di
assunzione di partecipazioni in intermediari finanziari», and a) 4) defines
as intermediaries the same subjects «diversi da quelli di cui al numero 1)».
So every b) subject is already an a) subject (a) 4), or a) 1) if it is one):
whatever the order of the tests, the facts of c. 2 (holdings in
intermediaries over 50 % of the assets) always make the subject an a)
intermediary, and the reference of art. 224 to «lettere a) e b)» gets nothing
from b). -/
theorem art161b_contenuta_in_a (s : Bool) (b : ParteB.A161.Bilancio)
    (h : ParteB.A161.prevalenzaFinanziaria b = true) :
    ParteB.A161.qualifica s b = .intermediario := by
  unfold ParteB.A161.qualifica
  cases s <;> simp [h]

/-- Consequence for art. 224: the a)-or-b) test equals the a) test alone. -/
theorem erogatoreArt161ab_solo_a (s : Bool) (b : ParteB.A161.Bilancio) :
    erogatoreArt161ab s b = (ParteB.A161.qualifica s b == .intermediario) := by
  unfold erogatoreArt161ab ParteB.A161.qualifica
  split <;> (try split) <;> (try split) <;> rfl

/-! ## Art. 235 c. 5 ← art. 8 c. 3; art. 235 c. 1 ← c. 2 -/

/-- @fonte tu_imposte_redditi 235 5
«secondo le regole ordinarie stabilite dal presente testo unico»: for the
business losses of a natural person, art. 8 c. 3 (80 % of the income, the
whole of it for the first three periods of a new activity).
@collega tu_imposte_redditi 8 3 -/
def limiteOrdinarioArt8 (primiTrePeriodi : Bool) (reddito : Euro) : Euro :=
  (ImposteRedditi.riportoPerdite reddito reddito primiTrePeriodi).1

/-- @fonte tu_imposte_redditi 235 1
@fonte tu_imposte_redditi 235 2
@fonte tu_imposte_redditi 235 5
The flat-rate tax with the rate of c. 2 and the losses of c. 5 under art. 8
c. 3.
@collega tu_imposte_redditi 235 2
@collega tu_imposte_redditi 8 3 -/
def impostaForfetariaC (c : ParteC.Forfetario.Calcolo) (annoInizio anno : Nat)
    (nessunaAttivita3Anni nonProsecuzione ricaviCedenteEntroLimite primiTrePeriodi : Bool) : Euro :=
  ParteC.Forfetario.imposta c
    (ParteC.Forfetario.aliquota annoInizio anno nessunaAttivita3Anni nonProsecuzione ricaviCedenteEntroLimite)
    (limiteOrdinarioArt8 primiTrePeriodi)

/-- The art. 235 c. 5 reduction with the art. 8 c. 3 limit is exactly the use
art. 8 c. 3 allows. -/
theorem redditoNettoPerdite_art8 (r p : Euro) :
    ParteC.Forfetario.redditoNettoPerdite r p (limiteOrdinarioArt8 false) =
      r - (ImposteRedditi.riportoPerdite p r).1 := by
  simp only [ParteC.Forfetario.redditoNettoPerdite, limiteOrdinarioArt8, ImposteRedditi.riportoPerdite, pct]
  simp
  omega

/-- Revenues 50,000 euro, coefficient 78 %, contributions 5,000: income
34,000. With 10,000 of earlier losses (within the 80 % cap of 27,200) the net
income is 24,000: 1,200 euro at the start-up rate of 5 %, 3,600 at 15 %. With
40,000 of losses only 27,200 can be used (art. 8 c. 3), leaving 6,800 and a
tax of 340 euro; with no limit (`id`, as in the original example) the tax
would be nil. -/
theorem impostaForfetariaC_esempio :
    impostaForfetariaC ⟨5000000, 78, 500000, 1000000⟩ 2025 2026 true true true false = 120000 ∧
    impostaForfetariaC ⟨5000000, 78, 500000, 1000000⟩ 2015 2026 true true true false = 360000 ∧
    impostaForfetariaC ⟨5000000, 78, 500000, 4000000⟩ 2025 2026 true true true false = 34000 ∧
    ParteC.Forfetario.imposta ⟨5000000, 78, 500000, 4000000⟩ 5 id = 0 := by
  decide

/-! ## Art. 238 c. 1 ← artt. 232 c. 1, 233 c. 1 -/

/-- @fonte tu_imposte_redditi 238 1
«a partire dall'anno successivo a quello in cui viene meno taluna delle
condizioni di cui all'articolo 232, comma 1, ovvero si verifica taluna delle
fattispecie indicate dall'articolo 233, comma 1»: both flags computed from
the year's facts by the art. 232 and 233 encodings; the 100,000 euro test of
the second period on the fees actually received.
@collega tu_imposte_redditi 232 1
@collega tu_imposte_redditi 233 1 -/
def primoAnnoFuoriC (anno : Nat) (annoInCorso : ParteC.Forfetario.AnnoPrecedente)
    (e : ParteC.Forfetario.Esclusioni) (d : Option ParteC.Forfetario.Deroga) (ricaviPercepiti : Euro) :
    Option Nat :=
  ParteC.Forfetario.primoAnnoFuori anno (!ParteC.Forfetario.requisiti annoInCorso)
    (ParteC.Forfetario.escluso e annoInCorso d) ricaviPercepiti

theorem primoAnnoFuoriC_eq (a : Nat) (x : ParteC.Forfetario.AnnoPrecedente) (e : ParteC.Forfetario.Esclusioni)
    (d : Option ParteC.Forfetario.Deroga) (r : Euro) :
    primoAnnoFuoriC a x e d r = ParteC.Forfetario.primoAnnoFuori a (!ParteC.Forfetario.requisiti x)
      (ParteC.Forfetario.escluso e x d) r := rfl

/-! ## Art. 302 c. 4 ← art. 124 c. 1 -/

/-- @fonte tu_imposte_redditi 302 1
@fonte tu_imposte_redditi 302 4
«senza tener conto del reddito imputato dalla societa' partecipata»: the
income imputed under art. 124 c. 1 (profit share in thousandths).
@collega tu_imposte_redditi 124 1 -/
def maggiorazioneComodoC (nonOperativa : Bool) (redditoProprio : Euro)
    (redditoPartecipata ritenutePartecipata : Euro) (utiliMillesimi : Nat) (quotaPN : Euro)
    (redditoImputatoDaComodoArt5 : Euro) : Euro :=
  ParteD.maggiorazioneComodo ⟨nonOperativa, redditoProprio,
    (ParteB.A124.imputazione redditoPartecipata ritenutePartecipata utiliMillesimi quotaPN).1,
    redditoImputatoDaComodoArt5⟩

/-! ## Art. 307 c. 12 ← art. 82 c. 1 -/

/-- @fonte tu_imposte_redditi 307 12
«soggetti … di cui all'articolo 82, comma 1, lettere a) e d)».
@collega tu_imposte_redditi 82 1 -/
def termineDichiarazioneGestoreC (s : Option ParteB.SoggettoIres) : ParteD.TermineDichiarazioneGestore :=
  ParteD.termineDichiarazioneGestore
    (match s with
     | some .societaResidente | some .nonResidente => true
     | _ => false)

/-! ## Art. 335 c. 3 b) ← art. 324 c. 4 -/

/-- @fonte tu_imposte_redditi 335 3
Payroll «imputabili» to the art. 324 excluded shipping income, allocated by
art. 324 c. 4 (direct costs, plus indirect costs in the revenue ratio).
@collega tu_imposte_redditi 324 4 -/
def riduzioneSalariC (speseAmmissibili capitalizzate salariDirettiTrasporto salariIndiretti
    ricaviTrasporto ricaviTotali : Euro) : Euro :=
  ParteD.riduzioneSalari speseAmmissibili capitalizzate
    (ParteD.costiAttivita salariDirettiTrasporto salariIndiretti ricaviTrasporto ricaviTotali)

/-! ## Art. 362 c. 15 ← art. 93 c. 1 -/

/-- @fonte tu_imposte_redditi 362 15
Losses «ai sensi dell'articolo 93» against the 2026/2027 income: the art. 93
c. 1 use (80 % of the taxable income), then the 35 % / 42 % cap on the higher
income.
@collega tu_imposte_redditi 93 1 -/
def perditeUtilizzabili362C (y : Nat) (maggiorReddito perdite redditoImponibile : Euro) : Euro :=
  ParteD.perditeUtilizzabili362 y maggiorReddito (ParteB.A93.utilizzo perdite redditoImponibile).1

theorem perditeUtilizzabili362C_eq (y : Nat) (m p r : Euro) :
    perditeUtilizzabili362C y m p r = ParteD.perditeUtilizzabili362 y m (ParteB.A93.utilizzo p r).1 := rfl

/-- Art. 362 c. 15: the computation of losses «ai sensi dell'articolo 93 … e'
effettuato limitatamente al maggior reddito imponibile … in misura non
superiore al 35 per cento [42 per cento] dello stesso maggior reddito». Art.
93 c. 1: losses offset income «in misura non superiore all'80 per cento del
reddito imponibile». Since the higher income is part of the taxable income
and 35 % (42 %) < 80 %, the art. 93 limit never binds: the reference to it
adds nothing to the cap. -/
theorem art362_limite_art93_inerte (p m r : Euro) (hm : 0 ≤ m) (hr : m ≤ r) (hp : 0 ≤ p) :
    perditeUtilizzabili362C 2026 m p r = min p (pct m 35 100) ∧
    perditeUtilizzabili362C 2027 m p r = min p (pct m 42 100) := by
  simp only [perditeUtilizzabili362C, ParteD.perditeUtilizzabili362, ParteB.A93.utilizzo, pct]
  simp
  unfold Euro at *
  constructor <;> omega

/-! ## Art. 374 c. 4 ← art. 105; c. 12 ← art. 277 -/

/-- @fonte tu_imposte_redditi 374 4
@fonte tu_imposte_redditi 374 5
b) «l'importo … deducibile ai sensi dell'articolo 105»: the art. 105 c. 2
deduction of the period.
@collega tu_imposte_redditi 105 2 -/
def deduzioneInteressiGrandfatheringC (interessi rolResiduoA : Euro) (p : ParteB.A105.Periodo)
    (prioritaA : Bool) : Euro × Euro :=
  ParteD.deduzioneInteressiGrandfathering interessi rolResiduoA (ParteB.A105.deducibile p) prioritaA

/-- @fonte tu_imposte_redditi 374 12
«l'imposta sostitutiva dovuta ai sensi dell'articolo 277»: the art. 277 c. 1
tax on the realigned divergences at the ordinary rate.
@collega tu_imposte_redditi 277 1 -/
def scomputoSostitutivaRiallineamentoC (sostitutivaVersata sommaAlgebrica : Euro)
    (aliquotaOrdinaria : ImposteRedditi.VocC.Frazione) (durataResidua : Nat) (opzioneArt277 : Bool) : Euro × Euro :=
  ParteD.scomputoSostitutivaRiallineamento sostitutivaVersata
    (ParteC.A277.globale sommaAlgebrica aliquotaOrdinaria durataResidua).1 opzioneArt277

/-! ## Art. 375 c. 1 g) ← art. 3 c. 3 f) -/

/-- A seafarer's employment income, with the facts of art. 3 c. 3 f). -/
structure RedditoMarittimo where
  importo : Euro
  residenteItalia : Bool
  giorniImbarcoDodiciMesi : Nat
  bandieraEstera : Bool
  naveArt6terIscrittaElenco : Bool
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 375 1 g
«i redditi di cui all'articolo 3, comma 3, lettera f)»: those excluded by it.
@collega tu_imposte_redditi 3 3 f -/
def redditiArt3c3f (ms : List RedditoMarittimo) : Euro :=
  ParteA.somma ((ms.filter fun m => ImposteRedditi.marittimoEscluso m.residenteItalia
    m.giorniImbarcoDodiciMesi m.bandieraEstera m.naveArt6terIscrittaElenco).map (·.importo))

/-- @fonte tu_imposte_redditi 375 1 g
@collega tu_imposte_redditi 3 3 f -/
def redditoPerRequisitiC (reddito : Euro) (ms : List RedditoMarittimo) : Euro :=
  ParteD.redditoPerRequisiti reddito (redditiArt3c3f ms)

theorem redditoPerRequisitiC_esempio :
    redditoPerRequisitiC 500000 [⟨2000000, true, 200, true, false⟩, ⟨300000, true, 100, true, false⟩] =
      2500000 := by decide

/-! ## Equations of the wired variants above -/

theorem cedolareC_eq (k : Euro) (c a : Bool) (d : Option (Nat × Nat × Nat)) (z o : Bool) :
    cedolareC k c a d z o = ParteC.A203.cedolare ⟨k, c, a, estensioneArt205 d z o⟩ := rfl

theorem soggettaC_eq (d s : Bool) (b : ParteB.A161.Bilancio) (f v t : Euro) :
    soggettaC d s b f v t = ParteC.A224.soggetta ⟨d, erogatoreArt161ab s b, f, v, t⟩ := rfl

theorem impostaForfetariaC_eq (c : ParteC.Forfetario.Calcolo) (ai a : Nat) (n p r t : Bool) :
    impostaForfetariaC c ai a n p r t =
      ParteC.Forfetario.imposta c (ParteC.Forfetario.aliquota ai a n p r) (limiteOrdinarioArt8 t) := rfl

theorem maggiorazioneComodoC_eq (n : Bool) (rp rpa ri : Euro) (u : Nat) (q rc : Euro) :
    maggiorazioneComodoC n rp rpa ri u q rc =
      ParteD.maggiorazioneComodo ⟨n, rp, (ParteB.A124.imputazione rpa ri u q).1, rc⟩ := rfl

theorem riduzioneSalariC_eq (a c d i rt rtot : Euro) :
    riduzioneSalariC a c d i rt rtot =
      ParteD.riduzioneSalari a c (ParteD.costiAttivita d i rt rtot) := rfl

theorem deduzioneInteressiGrandfatheringC_eq (i r : Euro) (p : ParteB.A105.Periodo) (b : Bool) :
    deduzioneInteressiGrandfatheringC i r p b =
      ParteD.deduzioneInteressiGrandfathering i r (ParteB.A105.deducibile p) b := rfl

theorem scomputoSostitutivaRiallineamentoC_eq (v s : Euro) (a : ImposteRedditi.VocC.Frazione) (d : Nat)
    (o : Bool) :
    scomputoSostitutivaRiallineamentoC v s a d o =
      ParteD.scomputoSostitutivaRiallineamento v (ParteC.A277.globale s a d).1 o := rfl

theorem redditoPerRequisitiC_eq (r : Euro) (ms : List RedditoMarittimo) :
    redditoPerRequisitiC r ms = ParteD.redditoPerRequisiti r (redditiArt3c3f ms) := rfl

end LeanLeggi.Codice.ImposteRedditi.Collegamenti
