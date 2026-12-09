import LeanLeggi.Codice.Registro.Allegato3
import LeanLeggi.Codice.Sanzioni.Art038_057
/-!
# TU imposta di registro — anomalies of the allegato 3 tariff (Gazzetta Ufficiale text)

Anomalies inside the bollo tariff (allegato 3, parti I–II, encoded in
`Allegato3Tariffa.lean` from the GU text) and between the tariff and the
articles, stated as theorems over the encodings. Each docstring quotes both
sides.

Not statable over the encodings (listed only):
* parte I art. 1 c. 3 a), GU text: «atti propri delle società e degli enti
  diversi dalle società non ricompresi nel comma 1-bis»: art. 1 has no comma
  1-bis (commi 1–5; 1-bis was the numbering of D.P.R. 642/1972). Corrected by
  D.Lgs. 141/2026 art. 4 c. 1 ddd) («comma 2»);
* parte I art. 5 nota 2: «Resta fermo l'articolo 105 della legge cambiaria
  approvata con regio decreto 14 dicembre 1933, n. 1699»: the legge cambiaria
  is R.D. 14 dicembre 1933, n. 1669 (n. 1736 is the legge sull'assegno, cited
  correctly in artt. 7 and 8);
* parte II art. 24 c. 1 b): «titoli equivalenti, di cui all'articolo 32, primo
  comma, della legge 24 maggio 1977, emessi all'estero»: the law number (n.
  227) is missing, while parte I art. 5 c. 7 cites it in full;
* parte I art. 11 c. 1 has a lettera a) and no other letter;
* parte I art. 3 nota 4 («Per le istanze trasmesse per via telematica,
  l'imposta di cui al comma 2 è dovuta nella misura forfettaria di euro 16,00
  a prescindere dalla dimensione del documento») and art. 4 nota 5 (the same
  for «l'imposta di cui al comma 4») restate the amounts of cc. 2 and 4, which
  are already the telematic items; they read as if meant for the paper items
  of cc. 1;
* parte I art. 1 c. 2 has two notes numbered «1.» and «2.» in the «Note»
  column next to the general notes 1–4 of the article.
-/
namespace LeanLeggi.Codice.Registro.AnomalieAllegatiGU
open LeanLeggi.Codice LeanLeggi.Codice.Registro LeanLeggi.Codice.Registro.Allegati

/-! ## TU art. 141 c. 4 minimum vs fixed amounts below 1 euro -/

/-- TU art. 141 c. 4: «In ogni caso l'imposta è dovuta nella misura minima di
euro 1, a eccezione delle cambiali e dei vaglia cambiari di cui,
rispettivamente, all'articolo 5, commi 1, lettere a) e b), e 2, della tariffa
…, per i quali l'imposta minima è stabilita in euro 0,50.»
Tariff parte I art. 7 c. 1 a): bank cheques «per ogni assegno euro 0,258»;
parte II art. 23: plans and calculations of professionals «per ogni foglio o
esemplare euro 0,52». Both fixed amounts are below the minimum that applies
«in ogni caso», and neither is among the exceptions; read literally, art. 141
c. 4 raises them to 1 euro. The encoding applies the minimum only to
proportional duties (c. 4 follows the rounding of proportional duties in c.
3). The 0,258 euro is also not an amount in cents (500 lire). -/
theorem minimoArt141_vs_importiFissi :
    impostaVoce .I_7_1_a = 25 ∧ impostaVoce .I_7_1_a { esemplari := 1000 } = 25800
    ∧ impostaVoce .II_23_1 = 52
    ∧ bolloMinimo false = 100
    ∧ impostaVoce .I_7_1_a < bolloMinimo false ∧ impostaVoce .II_23_1 < bolloMinimo false := by decide

/-! ## «Le stesse imposte stabilite per le cambiali», but not the same minimum -/

/-- Tariff parte I art. 7 c. 1 b): cheques «emessi senza l'osservanza di uno
dei requisiti … o con data diversa da quella di emissione» pay «Le stesse
imposte stabilite per le cambiali» (so art. 6 c. 1 and art. 8 c. 1 b)).
TU art. 141 c. 4 sets the 0,50 euro minimum only for «le cambiali e … i vaglia
cambiari di cui … all'articolo 5, commi 1, lettere a) e b), e 2»: the
postdated cheque of 30 euro pays the 1 euro minimum, the 30 euro bill whose
duty it borrows pays 0,50 euro. -/
theorem stesseImposteCambiali_minimoDiverso :
    impostaVoce .I_5_1_a { somma := euro 30 } = 50
    ∧ impostaVoce (.I_7_1_b false) { somma := euro 30 } = 100
    ∧ misuraVoce (.I_7_1_b false) = misuraVoce .I_5_1_a := by decide

/-! ## Art. 10: 516,64 euro is not a lira conversion -/

/-- Lire to euro cents at 1.936,27 lire per euro, rounded to the cent. -/
def lireInCentesimi (lire : Int) : Euro := (lire * 20000 + 193627) / (2 * 193627)

/-- Tariff parte I art. 10: «quando la somma non supera euro 129,11 … oltre
euro 129,11 fino a euro 258,23 … oltre euro 258,23 fino a euro 516,64 euro
4,65; oltre euro 516,64 euro 6,80». The thresholds are conversions of 250.000,
500.000 and 1.000.000 lire; the first two are exact (129,11 and 258,23), but
1.000.000 lire are 516,46 euro, the figure used elsewhere in the TU (art. 169:
«516,46 euro»; also 77,47 = 150.000 lire in art. 9). «516,64» transposes
the digits. The other lira amounts of the tariff (0,258; 0,52; 46,48; 54,23;
123,95; 61,97; 30,99; 92,96; 2.582,28) all convert exactly. A receipt of
516,50 euro falls in the 4,65 bracket as printed, in the 6,80 bracket with
the converted threshold. -/
theorem scaglioneArt10_51664 :
    lireInCentesimi 250000 = 12911 ∧ lireInCentesimi 500000 = 25823
    ∧ lireInCentesimi 1000000 = 51646 ∧ lireInCentesimi 150000 = 7747
    ∧ lireInCentesimi 1000 = 52 ∧ lireInCentesimi 90000 = 4648 ∧ lireInCentesimi 105000 = 5423
    ∧ lireInCentesimi 240000 = 12395 ∧ lireInCentesimi 120000 = 6197 ∧ lireInCentesimi 60000 = 3099
    ∧ lireInCentesimi 180000 = 9296 ∧ lireInCentesimi 5000000 = 258228
    ∧ scaglioneArt10 51650 = 465 ∧ lireInCentesimi 1000000 < 51650 := by decide

/-! ## Art. 5 c. 2 nota 1: the sanction of TU sanzioni art. 52 «comma 3» -/

/-- Tariff parte I art. 5 c. 2 nota 1: a bank draft endorsed for another purpose
«si considera come irregolare di bollo a tutti gli effetti e si applica la
sanzione di cui all'articolo 52, comma 3, del testo unico delle sanzioni
tributarie».
TU sanzioni art. 52 c. 3: «L'omessa o infedele dichiarazione di conguaglio
prevista dall'articolo 150, commi 5 e 10 del testo unico … è punita con la
sanzione amministrativa pari all'80 per cento dell'imposta dovuta»; the
sanction for bills is c. 2: «le violazioni relative alle cambiali sono punite
con la sanzione amministrativa da due a dieci volte l'imposta, con un minimo
di euro 100». The reference points to the adjustment-return sanction, which
does not concern drafts (D.P.R. 642/1972 art. 6 nota referred to the bills
sanction). On a draft of 10.000 euro (duty 110 euro): 88 euro under c. 3,
220–1.100 euro under c. 2. -/
theorem vagliaGirato_art52c3 :
    vagliaRegolare [.altro] = false
    ∧ impostaVoce .I_5_2 { somma := 1000000 } = 11000
    ∧ Sanzioni.dichiarazioneConguaglio 11000 none = 8800
    ∧ Sanzioni.bolloCambiali 11000 = ⟨22000, 110000⟩ := by decide

/-! ## Crypto-assets: TU art. 168 c. 1 vs tariff art. 9 -/

/-- TU art. 168 c. 1: «A decorrere dal 2023, in luogo dell'imposta di bollo di
cui all'articolo 9, della parte I della tariffa …, si applica un'imposta sul
valore delle cripto-attività detenute da soggetti residenti nel territorio dello
Stato senza tenere conto di quanto previsto dal comma 2».
Tariff parte I art. 9 c. 4 and c. 3 nota 2 (as amended by D.Lgs. 141/2026)
keep subjecting to the 2 per mille stamp duty the periodic communications
«relative a cripto-attività di cui all'articolo 76, comma 1, lettera i), del
testo unico delle disposizioni legislative in materia di imposte sui
redditi». Read literally, a resident's crypto-assets reported by an
intermediary fall under both: the art. 168 tax «in luogo» of art. 9, and art.
9 itself. (The two regimes are presumably meant to split by whether the
assets are held with an Italian intermediary; the TU text does not say so.) -/
theorem cripto_art168_vs_art9 :
    soggettoIvafe true false .criptoAttivita = true
    ∧ bolloComunicazione 2026 true false (euro 100000) 365 365 = euro 200 := by decide

/-! ## TU art. 141 c. 4 and the bills: consistent with the GU text -/

/-- TU art. 141 c. 4 cites «articolo 5, commi 1, lettere a) e b), e 2» of the
tariff: in the GU text those are exactly the bills payable in Italy (12 per
mille), abroad (9 per mille) and the bank drafts (11 per mille), the items with
the 0,50 euro minimum. No anomaly: recorded as a check of the cross
reference. -/
theorem art141c4_rinvioCoerente :
    misuraVoce .I_5_1_a = .proporzionale (12, 1000) ∧ misuraVoce .I_5_1_b = .proporzionale (9, 1000)
    ∧ misuraVoce .I_5_2 = .proporzionale (11, 1000)
    ∧ cambialeOVagliaArt141 .I_5_1_a ∧ cambialeOVagliaArt141 .I_5_1_b ∧ cambialeOVagliaArt141 .I_5_2
    ∧ cambialeOVagliaArt141 .I_5_3 = false := by decide

end LeanLeggi.Codice.Registro.AnomalieAllegatiGU
