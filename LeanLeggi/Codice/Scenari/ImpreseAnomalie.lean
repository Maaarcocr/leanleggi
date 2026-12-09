import LeanLeggi.Codice.Scenari.ImpreseMinori
import LeanLeggi.Codice.Scenari.ImpreseUE
/-!
# Business scenarios: oddities of the text met along the way

Each theorem states, over the encodings used by the `Imprese*` scenarios, a
cliff, a contradiction or a gap of the text. The docstrings quote the words
involved. Amounts in euro cents.
-/
namespace LeanLeggi.Codice.Scenari.ImpreseAnomalie
open LeanLeggi.Codice LeanLeggi.Codice.TributiMinori LeanLeggi.Codice.TributiMinori.Allegati

/-! ## TU tributi minori art. 42 — the small-cap exclusion -/

/-- A purchase on the exchange of 1.000.000 € of shares of a listed company. -/
def acquistoQuotata (capitalizzazione : Euro) : Trasferimento :=
  { strumentoRilevante := true, inMercatoRegolamentato := true, azioniNegoziateInMercato := true,
    capitalizzazioneMediaNovembre := capitalizzazione, valore := 100000000 }

/-- Art. 42 c. 1: «Sono altresi' esclusi dall'imposta i trasferimenti di
proprieta' di azioni negoziate in mercati regolamentari … emesse da societa'
la cui capitalizzazione media nel mese di novembre dell'anno precedente …
sia inferiore a 500 milioni di euro». The exclusion is all or nothing: one
cent of average capitalisation more turns a free purchase of 1 million € into
one taxed 2.000 € (the whole 0,2 %, not the part above the threshold). -/
theorem itf_scalino_capitalizzazione :
    imposta42 (acquistoQuotata 49999999999) = 0 ∧
    imposta42 (acquistoQuotata 50000000000) = 200000 := by decide

/-- An off-market purchase of 1.000.000 € of shares of an unlisted S.p.A.
worth 1 million €. -/
def nonQuotata : Trasferimento :=
  { strumentoRilevante := true, capitalizzazioneMediaNovembre := 100000000, valore := 100000000 }

/-- Art. 42 c. 1: the exclusion covers only shares «negoziate in mercati
regolamentari o sistemi multilaterali di negoziazione». Shares of an
unlisted company, however small, are taxed at the full 0,4 % (no market, so
no halving either): a purchase of 1.000.000 € pays 4.000 € for a small
unlisted S.p.A. and nothing for a listed company hundreds of times larger
that is still below 500 million €. The smaller and less liquid company bears
the tax. -/
theorem itf_non_quotata_paga_di_piu :
    imposta42 nonQuotata = 400000 ∧
    imposta42 (acquistoQuotata 49900000000) = 0 := by decide

/-- Art. 43 c. 1 taxes derivatives «che abbiano come sottostante
prevalentemente uno o piu' strumenti finanziari di cui all'articolo 42»: the
instruments, not the taxable transfers. A share option on a small cap pays
the allegato 3 fixed tax, though the delivery of the same shares under art.
42 is excluded. -/
theorem itf_derivato_su_small_cap :
    imposta43Allegato3 .opzione .azioni true 8000000 false = 500000 ∧
    regolamentoFisicoTassato ImpreseMinori.consegnaDelta = 0 := by decide

/-! ## TU tributi minori art. 2 and allegato 1 tabella A art. 19 -/

/-- Allegato 1 tabella A art. 19 lists motor policies at «12,50», as an
«Imposta proporzionale percentuale sul premio comprensiva di ogni
addizionale»; art. 2 c. 5 lets provinces «aumentare o diminuire l'aliquota
in misura non superiore a 3,5 punti percentuali» on the RC part (c. 4). The
tariff's single rate is right only where the province did not act: on a
1.000 € RC premium the tax runs from 90 € to 160 €, while the tariff says
125 €. -/
theorem A19_ignora_provincia :
    impostaAllegato1 { ramo := .veicoliNaviAeromobili, immatricolatoInItalia := true } {}
      { voceA := some .a19 } 100000 = 12500 ∧
    Collegamenti.impostaPremioVeicoloC .rcObbligatoria ⟨2027, 2, 1⟩ false false 350
      (meseAss 2026 10) (meseAss 2027 2) 100000 0 0 0 = some 16000 ∧
    Collegamenti.impostaPremioVeicoloC .rcObbligatoria ⟨2027, 2, 1⟩ false false (-350)
      (meseAss 2026 10) (meseAss 2027 2) 100000 0 0 0 = some 9000 := by decide

/-! ## TU tributi minori allegato 4 art. 16 nota 3 -/

/-- Nota 3: «nella misura forfettaria di euro 309,86 … ; tale misura e'
elevata a euro 516,46 se il capitale o il fondo di dotazione supera, alla
data del 1° gennaio, l'importo di euro 516.456,90». One cent of capital
more costs 206,60 € a year. -/
theorem bollatura_scalino_capitale :
    tassaArt16 { soggettoIva := true, societaDiCapitali := true, capitaleAl1Gennaio := 51645690 } [] =
      30986 ∧
    tassaArt16 { soggettoIva := true, societaDiCapitali := true, capitaleAl1Gennaio := 51645691 } [] =
      51646 := by decide

/-- Nota 3: the flat tax is due «annualmente … prescindendo dal numero dei
libri o registri tenuti e delle relative pagine»; 16.1 taxes «per ogni 500
pagine». An S.r.l. that stamps no book still pays 309,86 €; a partnership
that stamps none pays nothing, and pays more than 309,86 € only past
2.000 pages (5 × 67 = 335 €). -/
theorem bollatura_forfait_senza_libri :
    tassaArt16 ImpreseMinori.alfa [] = 30986 ∧
    tassaArt16 { soggettoIva := true, societaDiCapitali := false, capitaleAl1Gennaio := 0 } [] = 0 ∧
    tassaArt16 { soggettoIva := true, societaDiCapitali := false, capitaleAl1Gennaio := 0 }
      [{ pagine := 2500 }] = 33500 := by decide

/-- Euro cents of an amount in lire at 1.936,27 lire per euro, rounded to
the nearest cent. -/
def centesimiDaLire (lire : Int) : Int := (lire * 10000 * 2 + 193627) / (2 * 193627)

/-- The three figures of nota 3 are lire amounts converted to euro: the
threshold 516.456,90 € is 1.000 million lire and the higher flat tax 516,46
€ is 1 million lire, both exact. The lower flat tax, 600.000 lire, converts
to 309,87 €; the text has «309,86». (The rate 1.936,27 is the fixed
conversion rate, external to the text: a cross-check, not a proof of what
the law should say.) -/
theorem bollatura_conversione_lire :
    centesimiDaLire 1000000000 = 51645690 ∧ centesimiDaLire 1000000 = 51646 ∧
    centesimiDaLire 600000 = 30987 ∧ (forfait16 ImpreseMinori.alfa) = some 30986 := by decide

/-! ## TU versamenti art. 38 c. 4 — royalties to non-residents -/

/-- Art. 38 c. 4: royalties of TU redditi art. 25 c. 3 c) «corrisposti a non
residenti sono soggetti a una ritenuta del 30 per cento a titolo di imposta
sulla parte imponibile del loro ammontare». No provision of the testi unici
says which part of a company's royalties is «imponibile» (TU redditi art. 63
c. 1 cuts 25 % only for the art. 55 c. 2 a) income of authors and inventors
outside a business). On the 300.000 € of the `ImpreseUE` scenario the whole
amount gives 90.000 €, the 75 % of art. 63 67.500 €. -/
theorem canoni_parte_imponibile_indeterminata :
    Versamenti.ritenutaArt38c4 ImpreseUE.canoni false = 9000000 ∧
    Versamenti.ritenutaArt38c4 (pct ImpreseUE.canoni 75 100) false = 6750000 := by decide

end LeanLeggi.Codice.Scenari.ImpreseAnomalie
