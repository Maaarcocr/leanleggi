import LeanLeggi.Codice.ImposteRedditi.Art201_215
import LeanLeggi.Codice.ImposteRedditi.Art216_231
import LeanLeggi.Codice.ImposteRedditi.Art232_243
import LeanLeggi.Codice.ImposteRedditi.Art244_255
import LeanLeggi.Codice.ImposteRedditi.Art256_268
/-!
# Anomalies in TU imposte sui redditi, artt. 191–280

Each theorem states, over the encodings of this range, an anomaly of the
consolidated text (Normattiva, vigenza 9 Dec 2026). The docstrings quote the
provisions involved.
-/
namespace LeanLeggi.Codice.ImposteRedditi.AnomalieC
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.VocC LeanLeggi.Codice.ImposteRedditi.ParteC

/-! ## Art. 210 vs heading and art. 211 — overlapping PIR regimes -/

/-- A PIR portfolio that meets the 2020 rules (25 % outside FTSE MIB plus 5 %
outside FTSE MIB and Mid Cap) but holds no MTF SME instruments and no
venture-capital funds. -/
def pir2020 : A209.Composizione :=
  { totale := 100, imprese := 70, nonFtseMib := 25, nonFtseMibNeMidCap := 5,
    mtfPMI := 0, venture := 0, giorniConformi := 365, giorniAnno := 365 }

/-- Heading of art. 210: «Disposizioni per i piani di risparmio a lungo termine
costituiti tra il 1° gennaio 2019 e il 31 dicembre 2019»; but art. 210 c. 1:
«Per i piani … costituiti a decorrere dal 1° gennaio 2019, si applicano le
disposizioni dei commi seguenti», with no end date. Art. 211 c. 1: «Per i
piani … costituiti a decorrere dal 1° gennaio 2020, si applicano le
disposizioni di cui ai commi da 2 a 5». A plan set up in 2020 falls under both
by the letter of the commi, and the two sets of investment constraints give
different answers for the same portfolio. -/
theorem pir_2020_due_regimi :
    A210.applicabile 2020 = true ∧ A211.applicabile 2020 = true ∧
    A211.vincoli pir2020 = true ∧ A210.vincoli pir2020 = false := by decide

/-! ## Art. 221 c. 5 — Brescia and Sondrio workers and the Grigioni -/

/-- A worker who meets lettere a) and c) and worked only in the canton of
Grigioni. -/
def soloGrigioni (allegatoH allegatoI : Bool) : A221.Frontaliere :=
  { comuneAllegatoH := allegatoH, comuneAllegatoI := allegatoI, frontaliereAccordo := true,
    lavoratoGrigioni := true, lavoratoTicino := false, lavoratoVallese := false,
    tassatoArt3 := true }

/-- Art. 221 c. 1 b): work «nei cantoni dei Grigioni, del Ticino e del
Vallese»; art. 221 c. 5: residents «nei comuni delle province di Brescia e di
Sondrio inclusi nell'elenco di cui all'Allegato I» qualify only for work «nei
cantoni del Ticino e del Vallese». The same facts (lettere a), c), work in
the Grigioni only) give the option to an Allegato H resident and deny it to an
Allegato I resident. (That the province of Sondrio borders only the Grigioni is
a geographic fact outside the act.) -/
theorem grigioni_escluso_per_allegato_I :
    A221.puoOptare (soloGrigioni true false) = true ∧
    A221.puoOptare (soloGrigioni false true) = false := by decide

/-! ## Art. 224 cc. 1, 3 — cliff in the bonus surtax -/

/-- Art. 224 c. 1: the 10 % surtax hits bonuses «che eccedono il triplo della
parte fissa della retribuzione»; c. 3: it applies «sull'ammontare che eccede
l'importo corrispondente alla parte fissa». Read together, one euro cent of
extra bonus above three times the fixed pay makes the surtax jump from zero to
10 % of twice the fixed pay. -/
theorem bonus_scalino :
    A224.addizionale ⟨true, true, 100000, 300000, 0⟩ = 0 ∧
    A224.addizionale ⟨true, true, 100000, 300001, 0⟩ = 20000 := by decide

/-! ## Art. 236 c. 1 — amendment aimed at the wrong period -/

set_option maxRecDepth 100000

/-- `occorre ago pagliaio`: `ago` occurs as a contiguous substring of `pagliaio`. -/
def occorre (ago pagliaio : List Char) : Bool :=
  match pagliaio with
  | [] => ago.isEmpty
  | c :: rest => ago.isPrefixOf (c :: rest) || occorre ago rest

/-- Art. 236 c. 1, second period, as in force. -/
def art236c1periodo2 : String :=
  "La dichiarazione dei redditi e' presentata nei termini e con le modalita' definiti nel regolamento di cui al decreto del Presidente della Repubblica 22 luglio 1998, n. 322."

/-- Art. 236 c. 1, opening words of the third period, as in force. -/
def art236c1periodo3 : String :=
  "I contribuenti di cui all'articolo 276, comma 1, non sono tenuti a operare le ritenute alla fonte"

/-- The words that D.Lgs. 141/2026 (art. 2 c. 1 pp)) replaces «al secondo
periodo del comma 1». -/
def paroleSostituite : String := "all'articolo 276, comma 1"

/-- D.Lgs. 141/2026, art. 2 c. 1 pp): «al secondo periodo del comma 1 del
presente articolo le parole: "all'articolo 276, comma 1" sono sostituite dalle
seguenti: "all'articolo 232, comma 1"». The words do not occur in the second
period; they occur in the third («I contribuenti di cui all'articolo 276,
comma 1, non sono tenuti a operare le ritenute»), which therefore still points
to art. 276 c. 1, a list of accounting events (IAS adoption, changes of
standards …) that names no taxpayers. The withholding exemption meant for the
forfettari has no addressee. -/
theorem art236_modifica_a_vuoto :
    occorre paroleSostituite.toList art236c1periodo2.toList = false ∧
    occorre paroleSostituite.toList art236c1periodo3.toList = true := by decide

/-! ## Art. 253 c. 1 — three years, «the second of the two» -/

/-- Art. 253 c. 1: «la mancata osservanza per tre esercizi consecutivi di una
delle condizioni di prevalenza … determina la definitiva cessazione dal regime
speciale e l'applicazione delle ordinarie regole gia' a partire dal secondo
dei due esercizi considerati». Two failed years never end the regime, yet with
three the ordinary rules apply from the second of them: a year that, when it
closed, had not yet triggered anything. The «due esercizi» is a leftover of
the earlier two-year rule. -/
theorem siiq_secondo_dei_due :
    SIIQ.cessazionePrevalenza [false, false] = none ∧
    SIIQ.cessazionePrevalenza [false, false, true] = none ∧
    SIIQ.cessazionePrevalenza [false, false, false] = some 1 := by decide

/-! ## Art. 257 c. 2 — 11 % credit against a 20 % tax -/

/-- Art. 257 c. 1: pension funds pay a substitute tax «nella misura del 20 per
cento» on the net result; art. 257 c. 2, last period: on wind-up with a
negative result, members transferring get «il credito d'imposta corrispondente
all'11 per cento di tale importo». A negative result of 1,000 that would have
saved 200 of tax in the fund is worth only 110 in the receiving one (11 % was
the rate before 2015). -/
theorem credito_11_su_imposta_20 :
    A257.creditoScioglimento 1000 = 110 ∧ A257.imposta 1000 = 200 := by decide

end LeanLeggi.Codice.ImposteRedditi.AnomalieC
