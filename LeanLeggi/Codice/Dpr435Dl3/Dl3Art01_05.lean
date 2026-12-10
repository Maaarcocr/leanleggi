import LeanLeggi.Codice.Dpr435Dl3.Vocabolario
/-!
# D.L. 5 febbraio 2020, n. 3 (conv. L. 21/2020)

«Misure urgenti per la riduzione della pressione fiscale sul lavoro
dipendente». Text: Normattiva, vigenza 9 Dec 2026, as amended by L. 178/2020
and L. 234/2021 (15,000–28,000 band, 31 December 2021 cut-off) and by the
words «diminuita dell'importo di 75 euro rapportato al periodo di lavoro
nell'anno» in art. 1 c. 1.

Art. 1 (trattamento integrativo) is in force and encoded. Art. 2 (ulteriore
detrazione) was repealed by L. 30 dicembre 2021, n. 234 («ARTICOLO ABROGATO
DALLA L. 30 DICEMBRE 2021, N. 234»): its commi are not in force and are not
counted. The ulteriore detrazione now in force is a different rule, TU imposte
sui redditi art. 13 c. 10 (from L. 207/2024).

The act still cites the TUIR (D.P.R. 917/1986) artt. 10, 12, 13, 15, 16-bis, 49,
50, D.P.R. 600/1973 artt. 23 and 29 and D.Lgs. 241/1997 art. 17, all repealed
from 1 January 2027 by the testi unici (TU imposte sui redditi art. 376 c. 1 e),
TU versamenti art. 241 c. 1 b) and t)); their renvoi clauses (TU redditi
art. 376 c. 2, TU versamenti art. 241 c. 2) send the references to the
corresponding TU provisions. The correspondence is used in
`Collegamenti/Dpr435Dl3.lean` and stated in `Dpr435Dl3/Anomalie.lean`.

@nonnormativo dl_3_2020 3 1 repeal of TUIR art. 13 c. 1-bis (the 80-euro bonus) from 1 July 2020, already effective
@nonnormativo dl_3_2020 3 3 establishes a fund (589 million euro for 2020), a budget appropriation
@nonnormativo dl_3_2020 4 1 financial coverage of artt. 1, 2 and 3 c. 3
@nonnormativo dl_3_2020 4 2 authorises budget variations by ministerial decree
@nonnormativo dl_3_2020 5 1 entry into force and presentation to Parliament
-/
namespace LeanLeggi.Codice.Dpr435Dl3.Dl3
open LeanLeggi.Codice LeanLeggi.Codice.Dpr435Dl3

/-! ## Art. 1 — Trattamento integrativo -/

/-- Facts for the trattamento integrativo of a year. -/
structure FattiTrattamento where
  anno : Nat
  /-- the taxpayer has income of TUIR art. 49 other than pensions (c. 2 a)) or
  art. 50 c. 1 a), b), c), c-bis), d), h-bis), l) (now TU redditi art. 51
  other than c. 2 a), art. 52 c. 1 a), b), c), d), e), m), o)) -/
  redditoLavoroAmmesso : Bool
  /-- «l'imposta lorda determinata sui redditi» of those articles -/
  impostaLordaRedditiLavoro : Euro
  /-- «detrazione spettante ai sensi dell'articolo 13, comma 1» -/
  detrazioneArt13c1 : Euro
  /-- days of the working period in the year, and days of the year -/
  giorniLavoro : Int
  giorniAnno : Int
  /-- reddito complessivo as art. 3 c. 2 fixes it (`redditoComplessivoTI`) -/
  redditoComplessivo : Euro
  /-- the gross tax on the reddito complessivo -/
  impostaLorda : Euro
  /-- sum of the detrazioni of the second period: artt. 12 and 13 c. 1;
  art. 15 c. 1 a), b) and c. 1-ter for loans contracted until 31 Dec 2021;
  instalments of art. 15 c. 1 c), art. 16-bis and other provisions for
  expenses until 31 Dec 2021 -/
  sommaDetrazioniElencate : Euro
  deriving Repr

/-- @fonte dl_3_2020 1 1
First condition: «qualora l'imposta lorda determinata sui redditi di cui agli
articoli 49 … e 50 … sia di importo superiore a quello della detrazione
spettante ai sensi dell'articolo 13, comma 1 …, diminuita dell'importo di 75
euro rapportato al periodo di lavoro nell'anno». -/
def capienza (f : FattiTrattamento) : Bool :=
  f.redditoLavoroAmmesso &&
    decide (f.impostaLordaRedditiLavoro > f.detrazioneArt13c1 - proRata (euro 75) f.giorniLavoro f.giorniAnno)

/-- @fonte dl_3_2020 1 1
«di importo pari a 600 euro per l'anno 2020 e a 1.200 euro a decorrere
dall'anno 2021». -/
def importoTrattamento (anno : Nat) : Euro :=
  if anno = 2020 then euro 600 else if anno ≥ 2021 then euro 1200 else 0

/-- @fonte dl_3_2020 1 1
Annual amount before c. 2: the full amount «se il reddito complessivo non e'
superiore a 15.000 euro»; between 15,000 and 28,000 only «a condizione che la
somma delle detrazioni [elencate] … sia di ammontare superiore all'imposta
lorda», for «un ammontare, comunque non superiore a 1.200 euro, determinato in
misura pari alla differenza tra la somma delle detrazioni ivi elencate e
l'imposta lorda»; nothing above 28,000. The first condition applies in both
bands («e' riconosciuto anche se …»). The sum «non concorre alla formazione
del reddito». -/
def trattamentoIntegrativoAnnuo (f : FattiTrattamento) : Euro :=
  if !capienza f then 0
  else if f.redditoComplessivo ≤ euro 15000 then importoTrattamento f.anno
  else if f.redditoComplessivo ≤ euro 28000 then
    if f.sommaDetrazioniElencate > f.impostaLorda then
      min (euro 1200) (f.sommaDetrazioniElencate - f.impostaLorda)
    else 0
  else 0

/-- @fonte dl_3_2020 1 2
«Il trattamento integrativo di cui al comma 1 e' rapportato al periodo di
lavoro e spetta per le prestazioni rese dal 1° luglio 2020.» For 2020,
`giorniLavoro` counts only days from 1 July (an input). -/
def trattamentoIntegrativo (f : FattiTrattamento) : Euro :=
  if f.anno < 2020 then 0 else proRata (trattamentoIntegrativoAnnuo f) f.giorniLavoro f.giorniAnno

/-- An employee at 12,000 euro, full year, 2027: gross tax 2,760 above
1,955 − 75; the full 1,200 euro. -/
theorem ti_12000 :
    trattamentoIntegrativo
      { anno := 2027, redditoLavoroAmmesso := true, impostaLordaRedditiLavoro := 276000,
        detrazioneArt13c1 := 195500, giorniLavoro := 365, giorniAnno := 365,
        redditoComplessivo := 1200000, impostaLorda := 276000,
        sommaDetrazioniElencate := 195500 } = 120000 := by decide

/-- Half a year worked: 600 euro. -/
theorem ti_meta_anno :
    trattamentoIntegrativo
      { anno := 2027, redditoLavoroAmmesso := true, impostaLordaRedditiLavoro := 276000,
        detrazioneArt13c1 := 195500, giorniLavoro := 182, giorniAnno := 364,
        redditoComplessivo := 1200000, impostaLorda := 276000,
        sommaDetrazioniElencate := 195500 } = 60000 := by decide

/-- @fonte dl_3_2020 1 3
«I sostituti d'imposta di cui agli articoli 23 e 29 del decreto del Presidente
della Repubblica 29 settembre 1973, n. 600, riconoscono in via automatica il
trattamento integrativo … e verificano in sede di conguaglio la spettanza dello
stesso.» Result of the conguaglio: positive = still to be paid to the
employee, negative = to be recovered. -/
def conguaglioTrattamento (erogato spettante : Euro) : Euro := spettante - erogato

/-- @fonte dl_3_2020 1 3
«Qualora in tale sede il trattamento integrativo … si riveli non spettante, i
medesimi sostituti d'imposta provvedono al recupero del relativo importo. Nel
caso in cui il predetto importo superi 60 euro, il recupero dello stesso e'
effettuato in otto rate di pari ammontare a partire dalla retribuzione che
sconta gli effetti del conguaglio.» The instalments withheld from successive
pays; eight equal instalments in whole cents, the remainder of the division
in the last one. -/
def rateRecupero (erogato spettante : Euro) : List Euro :=
  let d := erogato - spettante
  if d ≤ 0 then []
  else if d > euro 60 then List.replicate 7 (d / 8) ++ [d - 7 * (d / 8)]
  else [d]

theorem recupero_120 : rateRecupero 120000 108000 = List.replicate 8 1500 := by decide
theorem recupero_50 : rateRecupero 120000 115000 = [5000] := by decide

/-- @fonte dl_3_2020 1 4
«I sostituti d'imposta compensano il credito maturato per effetto
dell'erogazione del trattamento integrativo …, mediante l'istituto della
compensazione di cui all'articolo 17 del decreto legislativo 9 luglio 1997, n.
241.» Payments due in the F24 after set-off of the credit from the sums paid
out, and the credit left over. -/
def compensazioneSostituto (debitiF24 : Euro) (trattamentiErogati : List Euro) : Euro × Euro :=
  let credito := somma trattamentiErogati
  (max 0 (debitiF24 - credito), max 0 (credito - debitiF24))

/-! ## Art. 3 c. 2 — Reddito complessivo rilevante -/

/-- @fonte dl_3_2020 3 2
«Ai fini della determinazione del reddito complessivo di cui agli articoli 1
e 2 …, rileva anche la quota esente dei redditi agevolati ai sensi
dell'articolo 44, comma 1, del decreto-legge 31 maggio 2010, n. 78 … e
dell'articolo 16 del decreto legislativo 14 settembre 2015, n. 147. Il
medesimo reddito complessivo e' assunto al netto del reddito dell'unita'
immobiliare adibita ad abitazione principale e di quello delle relative
pertinenze». -/
def redditoComplessivoTI (complessivo quotaEsenteAgevolati abitazionePrincipale : Euro) : Euro :=
  complessivo + quotaEsenteAgevolati - abitazionePrincipale

end LeanLeggi.Codice.Dpr435Dl3.Dl3
