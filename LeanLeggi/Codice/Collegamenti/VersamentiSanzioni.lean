import LeanLeggi.Codice.Versamenti.Art089_104
import LeanLeggi.Codice.Versamenti.Art153_176
import LeanLeggi.Codice.Sanzioni.Art001_013
import LeanLeggi.Codice.Sanzioni.Art014_026
import LeanLeggi.Codice.Sanzioni.Art032bis_037
import LeanLeggi.Codice.Sanzioni.Art038_057
import LeanLeggi.Codice.Sanzioni.Art069bis_069triciester
import LeanLeggi.Corpus.TuSanzioni
import LeanLeggi.Corpus.TuVersamenti
/-!
# Collegamenti: TU versamenti → TU sanzioni

Penalties that TU versamenti names by renvoi (artt. 49, 74, 86, 96, 175) are
computed with the TU sanzioni encodings. The renvoi of artt. 49 c. 4 and 74
c. 2 to «articolo 10, comma 2» of TU sanzioni points to a comma that does not
exist (`rinvio_art10c2_inesistente`).
-/
namespace LeanLeggi.Codice.Collegamenti.VersamentiSanzioni
open LeanLeggi.Codice

/-! ## Artt. 49 c. 4 and 74 c. 2: late or short acconti -/

/-- @fonte tu_versamenti 74 2
@collega tu_sanzioni 38 1
«si applica l'articolo 10, comma 2, ferma la sanzione dovuta ai sensi
dell'articolo 38»: the art. 38 c. 1 penalty on the shortfall of the art. 72
acconto (`giorniRitardo = none`: never paid). -/
def sanzioneCarenzaAcconto (dovuto versato : Euro) (giorniRitardo : Option Nat := none) : Euro :=
  Sanzioni.sanzioneArt38c1 (Versamenti.carenzaAcconto dovuto versato) giorniRitardo

theorem sanzioneCarenzaAcconto_eq (d v : Euro) (g : Option Nat) :
    sanzioneCarenzaAcconto d v g = Sanzioni.sanzioneArt38c1 (Versamenti.carenzaAcconto d v) g := rfl

/-- 1,000 euro of acconto, 600 paid: 25 % of 400 euro. -/
theorem sanzioneCarenzaAcconto_esempio : sanzioneCarenzaAcconto 100000 60000 = 10000 := by decide

/-- @fonte tu_versamenti 49 4
@collega tu_sanzioni 38 1
Banks' acconto (art. 49 cc. 1–2): the art. 38 c. 1 penalty on the
shortfall. -/
def sanzioneCarenzaAccontoBanche (dovuto versatoInTempo : Euro) (giorniRitardo : Option Nat := none) : Euro :=
  Sanzioni.sanzioneArt38c1 (Versamenti.carenzaAccontoBanche dovuto versatoInTempo) giorniRitardo

theorem sanzioneCarenzaAccontoBanche_eq (d v : Euro) (g : Option Nat) :
    sanzioneCarenzaAccontoBanche d v g = Sanzioni.sanzioneArt38c1 (Versamenti.carenzaAccontoBanche d v) g := rfl

/-- The reference of art. 74 c. 2 (and art. 49 c. 4) as written: TU sanzioni,
article 10, comma 2. -/
def rinvioArt74c2 : Rinvio :=
  ⟨⟨"tu_versamenti", "74", "2"⟩, "tu_sanzioni", "10", some "2", .testualeEsterno⟩
def rinvioArt49c4 : Rinvio :=
  ⟨⟨"tu_versamenti", "49", "4"⟩, "tu_sanzioni", "10", some "2", .testualeEsterno⟩

/-- **Art. 74 c. 2 and art. 49 c. 4 cite a comma of TU sanzioni that does not
exist.** Art. 74 c. 2: «In caso di omesso o ritardato versamento dell'acconto
previsto dall'articolo 72 … si applica l'articolo 10, comma 2, ferma la
sanzione dovuta ai sensi dell'articolo 38» del testo unico delle sanzioni
(D.Lgs. 173/2024); art. 49 c. 4 the same for banks. Art. 10 of TU sanzioni
(«Riferibilita' esclusiva alla persona giuridica delle sanzioni
amministrative tributarie») has a single comma: «La sanzione pecuniaria
relativa al rapporto tributario proprio di societa' o enti … e'
esclusivamente a carico della societa' o ente». Only the art. 38 clause has
content. (The corpus reference extractor reads the citation as TU versamenti
art. 10 c. 2, the DM interest rate on instalments, which is no better.) -/
theorem rinvio_art10c2_inesistente :
    check [LeanLeggi.Corpus.TuSanzioni] rinvioArt74c2 = some .commaInesistente ∧
    check [LeanLeggi.Corpus.TuSanzioni] rinvioArt49c4 = some .commaInesistente := by
  decide

/-- The one comma of TU sanzioni art. 10 says nothing for natural persons, who
are the IRPEF payers of the art. 72 c. 1 acconto: it only allocates sanctions
of companies and entities of TU redditi artt. 5 and 82. -/
theorem art10c1_muto_per_persone_fisiche (fittizio : Bool) :
    Sanzioni.caricoSanzioneEnte false fittizio = none := rfl

/-! ## Art. 86 c. 6: group transfer of credits -/

/-- @fonte tu_versamenti 86 6
@collega tu_sanzioni 33 1
«si applica la sanzione di cui all'articolo 33, comma 1 … nella misura
massima stabilita»: the top of the art. 33 c. 1 range (2,000 euro). -/
def sanzioneCessioneGruppo (tassazioneGruppo indicazioniMancanti : Bool) : Option Euro :=
  if Versamenti.sanzioneMassimaArt33 tassazioneGruppo indicazioniMancanti then
    some (Sanzioni.contenutoDichiarazione false).max
  else none

theorem sanzioneCessioneGruppo_esempio : sanzioneCessioneGruppo true true = some 200000 := by decide

/-! ## Art. 96: forfeiture of instalments -/

/-- @fonte tu_versamenti 96 2
@collega tu_sanzioni 38 1
The art. 38 rate, read off the art. 38 c. 1 encoding (penalty on 100 cents
never paid). -/
def aliquotaArt38 : Int := Sanzioni.sanzioneArt38c1 100

theorem aliquotaArt38_eq : aliquotaArt38 = 25 := by decide

/-- @fonte tu_versamenti 96 2
@collega tu_sanzioni 38 1
Forfeiture of adesione instalments: the art. 38 penalty «aumentata della
meta'» on the residual tax. -/
def sanzioneDecadenzaAdesioneC (residuoImposta : Euro) : Euro :=
  Versamenti.sanzioneDecadenzaAdesione residuoImposta aliquotaArt38

theorem sanzioneDecadenzaAdesioneC_eq (r : Euro) :
    sanzioneDecadenzaAdesioneC r = Versamenti.sanzioneDecadenzaAdesione r aliquotaArt38 := rfl

/-- On 1,000 euro: art. 38 gives 250, increased by half 375 euro. -/
theorem sanzioneDecadenzaAdesioneC_esempio :
    sanzioneDecadenzaAdesioneC 100000 = Sanzioni.sanzioneArt38c1 100000 + Sanzioni.sanzioneArt38c1 100000 / 2 := by
  decide

/-- @fonte tu_versamenti 96 5
@collega tu_sanzioni 38 1
«la sanzione di cui all'articolo 38 … commisurata all'importo non pagato o
pagato in ritardo»: the full art. 38 c. 1 rate on the part never paid, and on
the part paid late the rate of art. 38 c. 1 for the days of delay (halved up
to ninety days, one fifteenth a day up to fifteen).

Fixed (review): the wired variant applied the full 25 % to the whole
`Versamenti.baseSanzioneLieve` base, ignoring the reductions for late
payments in art. 38 c. 1, second and third periods. -/
def sanzioneInadempimentoLieve (r : Versamenti.Rata) : Euro :=
  let nonPagato := max 0 (r.dovuto - r.versato)
  match r.pagamento with
  | some p =>
    if p > r.scadenza then
      Sanzioni.sanzioneArt38c1 nonPagato
        + Sanzioni.sanzioneArt38c1 (max 0 (min r.versato r.dovuto)) (some (p - r.scadenza).toNat)
    else Sanzioni.sanzioneArt38c1 nonPagato
  | none => Sanzioni.sanzioneArt38c1 r.dovuto

/-- A 1,000 euro instalment paid in full ten days late: 1,000 × 25 % / 2 ×
10/15 = 83.33 euro (250 euro before the fix). -/
theorem sanzioneInadempimentoLieve_esempio :
    sanzioneInadempimentoLieve ⟨100000, 100000, 100, some 110⟩ = 8333 := by decide

/-- 900 of 1,000 euro paid sixty days late: 25 euro on the 100 never paid
plus 112.50 euro on the 900 paid late. -/
theorem sanzioneInadempimentoLieve_esempio2 :
    sanzioneInadempimentoLieve ⟨100000, 90000, 100, some 160⟩ = 2500 + 11250 := by decide

/-- @fonte tu_versamenti 96 6
@collega tu_sanzioni 14 1
The roll entry is avoided only by a ravvedimento that art. 14 admits (not
precluded under its c. 1 alinea and c. 2) and made in time. -/
def iscrizioneEvitataC (f : Sanzioni.FattiRavvedimento) (ravvedimento : Option Giorno) (ultimaOUnica : Bool)
    (scadenza scadenzaSuccessiva : Giorno) : Bool :=
  Sanzioni.ravvedimentoAmmesso f && Versamenti.iscrizioneEvitata ravvedimento ultimaOUnica scadenza scadenzaSuccessiva

/-! ## Art. 175 c. 2: third-party debtors -/

/-- @fonte tu_versamenti 175 2
@collega tu_sanzioni 69-undecies 1
On default after a request fixing at least thirty days, the art. 69-undecies
sanction (the art. 35 c. 1 range). -/
def sanzioneTerzo175 (ricezione termine adempimento : Giorno) : Option Sanzioni.Forbice :=
  if Versamenti.ParteB.termineRichiestaValido175 ricezione termine && adempimento > termine then
    some Sanzioni.terziDebitoriArt175
  else none

theorem sanzioneTerzo175_termine_breve (r a : Giorno) : sanzioneTerzo175 r (r + 29) a = none := by
  simp [sanzioneTerzo175, Versamenti.ParteB.termineRichiestaValido175]

/-! ## TU sanzioni art. 38 c. 1 ← art. 8 c. 1: the delay of a late payment -/

/-- @fonte tu_versamenti 8 1
@collega tu_sanzioni 38 1
Days of delay for the art. 38 c. 1 reductions («con un ritardo non superiore
a novanta … quindici giorni»). Under art. 8 c. 1, a deadline falling on a
Saturday or holiday is met on «il primo giorno lavorativo successivo», so the
delay is counted from that day: 0 when the payment is timely. -/
def giorniRitardoArt8 (lavorativo : Giorno → Bool) (scadenza pagamento : Giorno) : Nat :=
  (pagamento - Versamenti.primoLavorativoDal lavorativo scadenza).toNat

/-- @fonte tu_versamenti 8 1
@collega tu_sanzioni 38 1
The art. 38 c. 1 sanction on a payment made on day `pagamento` against the
art. 8 c. 1 deadline (`none`: never paid). -/
def sanzioneVersamentoArt8C (lavorativo : Giorno → Bool) (scadenza : Giorno) (pagamento : Option Giorno)
    (importo : Euro) : Euro :=
  match pagamento with
  | none => Sanzioni.sanzioneArt38c1 importo none
  | some p =>
    if Versamenti.tempestivo lavorativo scadenza p then 0
    else Sanzioni.sanzioneArt38c1 importo (some (giorniRitardoArt8 lavorativo scadenza p))

theorem sanzioneVersamentoArt8C_tempestivo (l : Giorno → Bool) (s p : Giorno) (i : Euro)
    (h : Versamenti.tempestivo l s p = true) : sanzioneVersamentoArt8C l s (some p) i = 0 := by
  simp [sanzioneVersamentoArt8C, h]

/-- @fonte tu_sanzioni 14 4
@collega tu_sanzioni 14 1
@collega tu_sanzioni 38 1
@collega tu_versamenti 8 1
Ravvedimento of a late payment: the art. 14 c. 1 fraction (chosen by
`riduzioneRavvedimento` from the facts) of the art. 38 c. 1 sanction for the
actual delay, with the tax and the legal-rate interest for the days of delay
(c. 4). `none` when ravvedimento is precluded. -/
def ravvedimentoVersamentoC (f : Sanzioni.FattiRavvedimento) (lavorativo : Giorno → Bool)
    (scadenza pagamento : Giorno) (importo : Euro) (tassoLegale : Sanzioni.Frazione) :
    Option Sanzioni.VersamentoRavvedimento :=
  (Sanzioni.riduzioneRavvedimento f).map fun r =>
    Sanzioni.versamentoRavvedimento importo (sanzioneVersamentoArt8C lavorativo scadenza (some pagamento) importo)
      r tassoLegale (giorniRitardoArt8 lavorativo scadenza pagamento)

end LeanLeggi.Codice.Collegamenti.VersamentiSanzioni
