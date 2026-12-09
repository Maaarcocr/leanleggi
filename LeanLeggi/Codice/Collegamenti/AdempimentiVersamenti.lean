import LeanLeggi.Codice.Adempimenti.Art291_294
import LeanLeggi.Codice.Adempimenti.Art295_297
import LeanLeggi.Codice.Adempimenti.Art348_363
import LeanLeggi.Codice.Versamenti.Art089_104
import LeanLeggi.Codice.Sanzioni.VocabolarioA
/-!
# TU adempimenti → TU versamenti e riscossione

Instalment defaults (TU adempimenti artt. 292 c. 10, 353 c. 5) and the
provisional amounts of the payment order (art. 295 c. 1 a)) are governed by
TU versamenti artt. 94 and 96, which the TU adempimenti only names. Here
they are computed from the TU versamenti encoding. Dates of the TU
adempimenti (`ParteB.Data`) become TU versamenti day numbers through
`Data.toGiorno`.
-/
namespace LeanLeggi.Codice.Collegamenti.AdempimentiVersamenti
open LeanLeggi.Codice
open LeanLeggi.Codice.Adempimenti.ParteB

/-- A TU versamenti instalment built from TU adempimenti dates. -/
def rata (dovuto versato : Euro) (scadenza : Data) (pagamento : Option Data) : Versamenti.Rata :=
  ⟨dovuto, versato, scadenza.toGiorno, pagamento.map Data.toGiorno⟩

/-! ## Art. 292 c. 10 ← TU versamenti art. 96 c. 1 -/

/-- @fonte tu_adempimenti 292 10
@collega tu_versamenti 96 1
@collega tu_versamenti 96 3
«In caso di inadempimento nei pagamenti rateali si applicano le disposizioni
di cui all'articolo 96» TU versamenti: an instalment of the art. 292 plan is
forfeited when the first is missed by its deadline or another by the next
deadline, minor failures (art. 96 c. 3) apart. -/
def decadenzaRateControlli (dovuto versato : Euro) (scadenza : Data) (pagamento : Option Data) (prima : Bool)
    (scadenzaSuccessiva : Data) : Bool :=
  Versamenti.decadenzaRateazione292 (rata dovuto versato scadenza pagamento) prima scadenzaSuccessiva.toGiorno

/-- The wired rule is the one art. 292 c. 10 names. -/
theorem decadenzaRateControlli_rinvio : regolaDecadenzaRateale = 96 := rfl

/-- First instalment paid five days late: no forfeiture (art. 96 c. 3 b));
eight days late: forfeiture. A later instalment paid before the next
deadline: no forfeiture. -/
example : decadenzaRateControlli 100000 100000 ⟨2027, 3, 31⟩ (some ⟨2027, 4, 5⟩) true ⟨2027, 6, 30⟩ = false ∧
    decadenzaRateControlli 100000 100000 ⟨2027, 3, 31⟩ (some ⟨2027, 4, 8⟩) true ⟨2027, 6, 30⟩ = true ∧
    decadenzaRateControlli 100000 100000 ⟨2027, 3, 31⟩ (some ⟨2027, 6, 1⟩) false ⟨2027, 6, 30⟩ = false := by
  decide

/-! ## Art. 353 c. 5 ← TU versamenti art. 96 c. 2 -/

/-- Rate of TU sanzioni art. 38 c. 1, read off its encoding (the penalty on
100 euro never paid). -/
def aliquotaArt38 : Int := Sanzioni.sanzioneArt38c1 10000 / 100

theorem aliquotaArt38_valore : aliquotaArt38 = 25 := by decide

/-- @fonte tu_adempimenti 353 5
@fonte tu_adempimenti 361 1
@collega tu_versamenti 96 2
@collega tu_sanzioni 38 1
On default in adhesion instalments «si applicano le disposizioni di cui
all'articolo 96»: a non-first instalment missed by the next deadline means
forfeiture, and the residual tax bears the art. 38 penalty «aumentata della
meta'». Returns the extra penalty, if forfeited. -/
def decadenzaRateAdesione (dovuto versato : Euro) (scadenza : Data) (pagamento : Option Data)
    (scadenzaSuccessiva : Data) (residuoImposta : Euro) : Option Euro :=
  if Versamenti.decadenzaRateazione353 (rata dovuto versato scadenza pagamento) scadenzaSuccessiva.toGiorno then
    some (Versamenti.sanzioneDecadenzaAdesione residuoImposta aliquotaArt38)
  else none

/-- The payment rule of art. 353 c. 5 / 361 c. 1 is the F24 of TU versamenti. -/
theorem modalitaPagamentoAdesione_default :
    modalitaPagamentoAdesione none = "F24 (artt. 3 e 9 TU versamenti)" := rfl

/-- A second instalment never paid on a 10,000-euro residue: 3,750 euro
(25 % × 1.5). -/
example : decadenzaRateAdesione 50000 0 ⟨2027, 6, 30⟩ none ⟨2027, 9, 30⟩ 1000000 = some 375000 := by decide

/-! ## Art. 295 c. 1 a) ← TU versamenti art. 94 c. 1 -/

/-- @fonte tu_adempimenti 295 1 a
@collega tu_versamenti 94 1
After a timely appeal the payment order covers, provisionally, «gli importi
stabiliti dall'articolo 94» TU versamenti: one third of the assessed tax.
Returns the amount demanded within the appeal term. -/
def importoIntimato (a : AttoEsecutivo) (impostaAccertata : Euro) : Euro :=
  match intimazione a with
  | .importoIntero => impostaAccertata
  | .importoProvvisorioArt94 => Versamenti.iscrizioneProvvisoria impostaAccertata true

theorem importoIntimato_ricorso (a : AttoEsecutivo) (x : Euro) (h : a.ricorsoTempestivo = true) :
    importoIntimato a x = Versamenti.iscrizioneProvvisoria x true := by
  simp [importoIntimato, intimazione, h]

example : importoIntimato
    { notifica := ⟨2027, 1, 10⟩, termineRicorso := ⟨2027, 3, 11⟩, ricorsoTempestivo := true,
      pericoloRiscossione := false, definitivoODecadenzaRate := false } 900000 = 300000 := by decide

/-! ## Art. 354 c. 1 against TU versamenti art. 96 cc. 3–4 -/

/-- TU adempimenti art. 354 c. 1: «La definizione si perfeziona con il
versamento di cui all'articolo 353, comma 1, ovvero con il versamento della
prima rata prevista dall'articolo 353, comma 2», both due «entro venti giorni
dalla redazione dell'atto» (art. 353 cc. 1–2). TU versamenti art. 96 c. 3:
«E' esclusa la decadenza in caso di lieve inadempimento dovuto a: … b)
tardivo versamento della prima rata, non superiore a sette giorni», and c. 4
b) extends c. 3 to the «versamento in unica soluzione o della prima rata delle
somme dovute ai sensi dell'articolo 353, comma 1». A first instalment paid
five days late is a «lieve inadempimento» that TU versamenti forgives (no
forfeiture), yet under art. 354 the settlement it should keep alive was
never perfected. -/
theorem art354_vs_versamenti96_prima_rata :
    let redazione : Data := ⟨2027, 3, 1⟩
    let scadenza := terminePrimaRataAdesione redazione
    let pagamento := scadenza.addGiorni 5
    definizionePerfezionata redazione (some pagamento) = false ∧
    Versamenti.lieveInadempimentoApplicabile .unicaOPrimaRata353 = true ∧
    Versamenti.lieveInadempimento (rata 100000 100000 scadenza (some pagamento)) true = true ∧
    Versamenti.decadenzaRateazione292 (rata 100000 100000 scadenza (some pagamento)) true
      (scadenza.addGiorni 90).toGiorno = false := by
  decide

end LeanLeggi.Codice.Collegamenti.AdempimentiVersamenti
