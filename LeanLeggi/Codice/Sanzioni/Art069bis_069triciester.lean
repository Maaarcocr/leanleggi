import LeanLeggi.Codice.Sanzioni.VocabolarioA
/-!
# TU sanzioni tributarie (D.Lgs. 173/2024): artt. 69-bis–69-triciester

Sanctions brought in from special laws (substitute taxes, Pillar Two,
building bonuses, data communications, DAC, cooperative compliance) and the
reductions for settlement instruments (formal controls, adhesion,
non-appeal, judicial conciliation).
-/
namespace LeanLeggi.Codice.Sanzioni
open LeanLeggi.Codice

/-- The art. 35 c. 1 range (1,500–15,000 euro), recalled by several articles. -/
def forbiceArt35c1 : Forbice := Forbice.euri 1500 15000

/-- The art. 36 c. 1 range (250–2,000 euro), recalled by several articles. -/
def forbiceArt36c1 : Forbice := Forbice.euri 250 2000

/-- Per-communication sanction of 100 euro capped, with the five-day grace for
corrections and the one-third reduction (cap 20,000) within sixty days
(artt. 69-duodecies, 69-quaterdecies c. 2). -/
def perComunicazione (comunicazioni : Nat) (tetto : Euro) (errataCorrettaEntro5 : Bool)
    (giorniTrasmissioneCorretta : Option Nat) : Euro :=
  if errataCorrettaEntro5 then 0
  else
    let s := min (euro 100 * comunicazioni) tetto
    match giorniTrasmissioneCorretta with
    | some g => if entroGiorni g 60 then min (frazione s (1, 3)) (euro 20000) else s
    | none => s

/-! ## Art. 69-bis -/

/-- @fonte tu_sanzioni 69-bis 1
Inexact data for the substitute tax of art. 306 c. 1 TU redditi: «dal cento al
duecento per cento dell'ammontare della maggiore imposta sostitutiva
dovuta». -/
def sostitutivaArt306 (maggioreSostitutiva : Euro) : Forbice :=
  Forbice.proporzionale maggioreSostitutiva (1, 1) (2, 1)

/-! ## Art. 69-ter -/

/-- Kinds of Pillar Two reporting failure (art. 351 TU redditi). -/
inductive ViolazioneGloBE
  /-- c. 1 b) return omitted or delayed by three months or more -/
  | omessaORitardoTreMesi
  /-- delay below three months, or incomplete or wrong data -/
  | ritardoBreveOErrata
  /-- c. 4 communication omitted, late, wrong or incomplete -/
  | comunicazioneC4
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 69-ter 1
GloBE information return: omitted or late «pari o superiore a tre mesi»:
«100 mila euro»; shorter delay or wrong data: «da 10.000 euro a 50.000 euro»;
art. 351 c. 4 communication: «da 250 euro a 2.000 euro»; the first-period
sanctions are reduced by 50 % in the first three years (first and third
periods). -/
def sanzioneGloBE (v : ViolazioneGloBE) (primiTreEsercizi : Bool) : Forbice :=
  let f : Forbice := match v with
    | .omessaORitardoTreMesi => Forbice.fissa (euro 100000)
    | .ritardoBreveOErrata => Forbice.euri 10000 50000
    | .comunicazioneC4 => Forbice.euri 250 2000
  if primiTreEsercizi then f.scala (1, 2) else f

/-- @fonte tu_sanzioni 69-ter 1
Cap: first-period sanctions «non possono comunque superare complessivamente 1
milione di euro» for all group entities in Italy per reporting year. -/
def tettoGruppoGloBE (sanzioniImprese : List Euro) : Euro :=
  min (sanzioniImprese.foldl (· + ·) 0) (euro 1000000)

/-! ## Art. 69-quater -/

/-- @fonte tu_sanzioni 69-quater 1
Breach of art. 121 c. 3-ter periods 1–5 D.L. 34/2020 (building bonuses): the
art. 38 c. 5 sanction (25 % of the credit); if the requirements for the
deduction are missing even in part, the art. 38 c. 1 sanction. -/
def bonusEdilizi (credito : Euro) (requisitiMancanti : Bool) : Euro :=
  if requisitiMancanti then sanzioneArt38c1 credito else pct credito 25 100

/-! ## Art. 69-quinquies -/

/-- @fonte tu_sanzioni 69-quinquies 1
Communication of art. 25 c. 1 D.L. 104/2023 not made in time: «100 euro». -/
def comunicazioneArt25DL104 (fattaInTermine : Bool) : Euro := if fattaInTermine then 0 else euro 100

/-! ## Art. 69-sexies -/

/-- @fonte tu_sanzioni 69-sexies 1
Breach of art. 4-bis c. 1 D.L. 39/2024: the art. 38 c. 5 sanction (25 % of
the credit). -/
def violazioneArt4bisDL39 (credito : Euro) : Euro := pct credito 25 100

/-! ## Art. 69-septies -/

/-- @fonte tu_sanzioni 69-septies 1
Change in the conditions for the art. 12 TU redditi deduction not
communicated (art. 33 c. 3 TU versamenti): the art. 36 sanctions. -/
def variazioneDetrazioneArt12 : Forbice := forbiceArt36c1

/-! ## Art. 69-octies -/

/-- @fonte tu_sanzioni 69-octies 1
Changes ending the conditions of art. 39 TU versamenti not communicated: the
art. 36 sanctions. -/
def variazioneArt39TUVersamenti : Forbice := forbiceArt36c1

/-! ## Art. 69-novies -/

/-- @fonte tu_sanzioni 69-novies 1
Data on payments of the previous year (art. 65 c. 1 TU versamenti) not
communicated: «da euro 2.065 a euro 20.658». -/
def comunicazioneVersamentiAnnoPrecedente : Forbice := Forbice.euri 2065 20658

/-! ## Art. 69-decies -/

/-- @fonte tu_sanzioni 69-decies 1
Banks and brokers (art. 68 c. 1 TU versamenti) failing the art. 69 c. 2
communication: «da euro 2.065 a euro 20.658». -/
def comunicazioneBancheArt69 : Forbice := Forbice.euri 2065 20658

/-! ## Art. 69-undecies -/

/-- @fonte tu_sanzioni 69-undecies 1
Third-party debtors of an enrolled debtor failing requests under art. 175
cc. 1–2 TU versamenti: the art. 35 sanction. -/
def terziDebitoriArt175 : Forbice := forbiceArt35c1

/-! ## Art. 69-duodecies -/

/-- @fonte tu_sanzioni 69-duodecies 1
Lists of art. 7 cc. 7–8 TU adempimenti: the art. 63 sanctions (103–2,065
euro); data omitted, late or wrong: «euro 100 per ogni comunicazione» (no
art. 13), «con un massimo di euro 50.000 per soggetto terzo»; no sanction if
corrected within five days of the deadline or of the Agenzia's notice;
«ridotta a un terzo, con un massimo di euro 20.000» if correctly sent within
sixty days. -/
def elenchiArt7 (comunicazioni : Nat) (correttaEntro5 : Bool) (giorniCorretta : Option Nat) : Euro :=
  perComunicazione comunicazioni (euro 50000) correttaEntro5 giorniCorretta

/-- @fonte tu_sanzioni 69-duodecies 1
Other breaches of the list duties: art. 63 range. -/
def elenchiArt7Obblighi : Forbice := Forbice.euri 103 2065

/-! ## Art. 69-terdecies -/

/-- @fonte tu_sanzioni 69-terdecies 1
Breach of art. 11 c. 1 TU adempimenti preventing identification of the
parties: «da euro 516 a euro 5.165». -/
def identificazioneImpedita (impedita : Bool) : Option Forbice :=
  if impedita then some (Forbice.euri 516 5165) else none

/-! ## Art. 69-quaterdecies -/

/-- @fonte tu_sanzioni 69-quaterdecies 1
Data of art. 67 c. 5 first period TU adempimenti omitted, late or wrong: «la
sanzione prevista dall'articolo 69-bis» (100–200 % of the higher substitute
tax). -/
def datiArt67c5 (maggioreSostitutiva : Euro) : Forbice := sostitutivaArt306 maggioreSostitutiva

/-- @fonte tu_sanzioni 69-quaterdecies 2
Data of art. 67 cc. 3 and 5: «euro 100 per ogni comunicazione», max 50,000;
five-day grace for corrections; one third (max 20,000) within sixty days. -/
def datiArt67c3c5 (comunicazioni : Nat) (correttaEntro5 : Bool) (giorniCorretta : Option Nat) : Euro :=
  perComunicazione comunicazioni (euro 50000) correttaEntro5 giorniCorretta

/-! ## Art. 69-quinquiesdecies -/

/-- @fonte tu_sanzioni 69-quinquiesdecies 1
ISA data (art. 49 TU adempimenti) omitted, inexact or incomplete: the art. 33
c. 1 sanction (250–2,000 euro). -/
def datiISA : Forbice := Forbice.euri 250 2000

/-! ## Art. 69-sexiesdecies -/

/-- @fonte tu_sanzioni 69-sexiesdecies 1
Short-term rental data (art. 207 cc. 1 and 3 TU redditi): the art. 36
sanction, halved if sent or corrected within fifteen days. -/
def datiLocazioniBrevi (entro15 : Bool) : Forbice :=
  if entro15 then forbiceArt36c1.scala (1, 2) else forbiceArt36c1

/-! ## Art. 69-septiesdecies -/

/-- @fonte tu_sanzioni 69-septiesdecies 1
Breach of art. 194 TU adempimenti: the art. 35 c. 2 sanction. -/
def violazioneArt194 : Forbice := forbiceArt35c1

/-- @fonte tu_sanzioni 69-septiesdecies 2
Same for information of art. 193 c. 1 TU adempimenti omitted, incomplete or
inexact. -/
def informazioniArt193 : Forbice := forbiceArt35c1

/-- @fonte tu_sanzioni 69-septiesdecies 3
Communications of art. 197 omitted or incomplete causing a missing
withholding of art. 196: «100 per cento del prelievo non effettuato», not for
qualified intermediaries under section 1441 IRC. -/
def prelievoNonEffettuato (prelievo : Euro) (intermediarioQualificatoUSA : Bool) : Euro :=
  if intermediarioQualificatoUSA then 0 else prelievo

/-! ## Art. 69-octiesdecies -/

/-- @fonte tu_sanzioni 69-octiesdecies 1
Information of art. 220 TU adempimenti omitted: art. 35 c. 1 «aumentata della
meta'». -/
def informazioniArt220Omesse : Forbice := forbiceArt35c1.scala (3, 2)

/-- @fonte tu_sanzioni 69-octiesdecies 2
Incomplete or inexact: art. 35 c. 1 «ridotta della meta'». -/
def informazioniArt220Inesatte : Forbice := forbiceArt35c1.scala (1, 2)

/-- @fonte tu_sanzioni 69-octiesdecies 3
Registration duties of art. 223 c. 1: «euro 10.000». -/
def registrazioneArt223 : Euro := euro 10000

/-! ## Art. 69-noviesdecies -/

/-- @fonte tu_sanzioni 69-noviesdecies 1
Information of art. 206 TU adempimenti omitted: art. 35 c. 1 increased by
half. -/
def informazioniArt206Omesse : Forbice := forbiceArt35c1.scala (3, 2)

/-- @fonte tu_sanzioni 69-noviesdecies 2
Incomplete or inexact: art. 35 c. 1 reduced by half. -/
def informazioniArt206Inesatte : Forbice := forbiceArt35c1.scala (1, 2)

/-! ## Art. 69-vicies -/

/-- @fonte tu_sanzioni 69-vicies 1
Sanctions of artt. 27, 30, 31 «ridotto alla meta'» for businesses and
professionals with revenues «non superiori a 5 milioni di euro» using only
non-cash means of payment for all operations. -/
def riduzioneTracciabilita (sanzione ricavi : Euro) (soloPagamentiTracciabili : Bool) : Euro :=
  if soloPagamentiTracciabili && ricavi ≤ euro 5000000 then frazione sanzione (1, 2) else sanzione

/-! ## Art. 69-viciessemel -/

/-- @fonte tu_sanzioni 69-viciessemel 1
Unfaithful data on the flat-rate regime requirements (artt. 232–233, 235 c. 2
TU redditi): minimum and maximum sanctions «sono aumentate del 10 per cento se
il maggiore reddito accertato supera del 10 per cento quello dichiarato».
@parziale the sanctions concerned are those of «titolo II, capi I, II e III,
e titolo III del presente testo unico», a reference not checkable here; the
range is taken as input. -/
def aumentoForfettari (f : Forbice) (accertato dichiarato : Euro) (datiInfedeli : Bool) : Forbice :=
  if datiInfedeli && 10 * accertato > 11 * dichiarato then f.scala (11, 10) else f

/-! ## Art. 69-viciesbis -/

/-- @fonte tu_sanzioni 69-viciesbis 1
Cooperative compliance: sanctions «ridotto alla meta' e, comunque, non puo'
essere applicato in misura superiore al minimo edittale» for non-significant
risk in the risk map; collection suspended until the assessment is final. -/
def adempimentoCollaborativo (f : Forbice) (sanzione : Euro) (rischioNonSignificativo : Bool) : Euro :=
  if rischioNonSignificativo then min (frazione sanzione (1, 2)) f.min else sanzione

/-! ## Art. 69-viciester -/

/-- @fonte tu_sanzioni 69-viciester 1
Persons of art. 140 c. 1 TU adempimenti meeting art. 141 c. 4: sanctions under
art. 346 c. 5 «sono ridotte alla meta'». -/
def collaborazioneRafforzata (sanzione : Euro) (condizioni : Bool) : Euro :=
  if condizioni then frazione sanzione (1, 2) else sanzione

/-! ## Art. 69-viciesquater -/

/-- @fonte tu_sanzioni 69-viciesquater 1 a
«ridotto ad un terzo» on payment under art. 292 c. 2 TU adempimenti. -/
def riduzione292c2 (sanzione : Euro) : Euro := frazione sanzione (1, 3)
/-- @fonte tu_sanzioni 69-viciesquater 1 b
«ridotto a due terzi» on payment under art. 292 c. 6. -/
def riduzione292c6 (sanzione : Euro) : Euro := frazione sanzione (2, 3)
/-- @fonte tu_sanzioni 69-viciesquater 1 c
«ridotto a un terzo» on payment under art. 277 c. 2. -/
def riduzione277c2 (sanzione : Euro) : Euro := frazione sanzione (1, 3)

/-! ## Art. 69-viciesquinquies -/

/-- @fonte tu_sanzioni 69-viciesquinquies 1
Payment under art. 323 c. 3 TU adempimenti: «ridotto ad un terzo». -/
def riduzione323c3 (sanzione : Euro) : Euro := frazione sanzione (1, 3)

/-! ## Art. 69-viciessepties (defined before 69-viciessexies, which refers to it) -/

/-- @fonte tu_sanzioni 69-viciessepties 1
After adhesion (art. 346 TU adempimenti), sanctions on the taxes covered for
the period, and on the content of the returns for it, apply «nella misura di
un terzo del minimo previsto dalla legge», except those applied on
liquidation (artt. 243, 287 c. 2) and those for failure to answer the
office's requests. -/
def sanzioneAdesione (minimo : Euro) (liquidazioneORispostaMancata : Bool) : Option Euro :=
  if liquidazioneORispostaMancata then none else some (frazione minimo (1, 3))

/-! ## Art. 69-viciesocties -/

/-- @fonte tu_sanzioni 69-viciesocties 1
After adhesion for other indirect taxes (art. 347): «un terzo del minimo
previsto dalla legge». -/
def sanzioneAdesioneIndirette (minimo : Euro) : Euro := frazione minimo (1, 3)

/-! ## Art. 69-viciessexies -/

/-- @fonte tu_sanzioni 69-viciessexies 1
Adhesion to the verbale (art. 350 c. 1): the sanctions indicated (in the
text: «nell'articolo 69-viciessexies e nell'articolo 69-viciessepties», a
self-reference) are «ridotta alla meta'»; sums paid under art. 353. Here:
half of the adhesion measure of art. 69-viciessepties.
@parziale the self-reference is read as pointing to art. 69-viciessepties. -/
def sanzioneAdesioneVerbale (minimo : Euro) (liquidazioneORispostaMancata : Bool) : Option Euro :=
  (sanzioneAdesione minimo liquidazioneORispostaMancata).map (frazione · (1, 2))

/-! ## Art. 69-viciesnovies -/

/-- @fonte tu_sanzioni 69-viciesnovies 1
Sanctions for violations of art. 346 c. 5 TU adempimenti and artt. 42, 43, 47,
48 «ridotte a un terzo» if the taxpayer waives appeal and adhesion and pays
within the appeal deadline; never below «un terzo dei minimi edittali» for
the most serious violations of each tax. -/
def acquiescenza (sanzioneIrrogata sommaMinimiPiuGravi : Euro) (rinunciaEPagaInTermine : Bool) : Euro :=
  if rinunciaEPagaInTermine then max (frazione sanzioneIrrogata (1, 3)) (frazione sommaMinimiPiuGravi (1, 3))
  else sanzioneIrrogata

/-- @fonte tu_sanzioni 69-viciesnovies 2
Also for liquidation notices after loss of the first-home benefits (nota I
art. 1 tariff TU registro) and of art. 173 c. 1 TU registro. -/
def acquiescenzaDecadenzaAgevolazioni (sanzioneIrrogata sommaMinimiPiuGravi : Euro) (rinuncia : Bool) : Euro :=
  acquiescenza sanzioneIrrogata sommaMinimiPiuGravi rinuncia

/-! ## Art. 69-tricies -/

/-- Court instance of the judicial conciliation. -/
inductive GradoGiudizio
  | primo | secondo | cassazione
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 69-tricies 1
Conciliation: sanctions at «quaranta per cento del minimo» in first instance,
«cinquanta per cento» in second instance, «sessanta per cento» before the
Cassazione. -/
def sanzioneConciliazione (minimo : Euro) : GradoGiudizio → Euro
  | .primo => pct minimo 40 100
  | .secondo => pct minimo 50 100
  | .cassazione => pct minimo 60 100

/-! ## Art. 69-triciessemel -/

/-- @fonte tu_sanzioni 69-triciessemel 1
Art. 27 sanctions «sono raddoppiate» in the cases of art. 294 c. 2 TU
adempimenti (assets in privileged-tax states). -/
def raddoppioParadisi (f : Forbice) (casoArt294c2 : Bool) : Forbice :=
  if casoArt294c2 then f.scala (2, 1) else f

/-! ## Art. 69-triciesbis -/

/-- @fonte tu_sanzioni 69-triciesbis 1
Settlement of art. 102 TU giustizia tributaria not paid (or any instalment,
including the first): art. 38 sanctions «aumentato della meta' e applicato sul
residuo importo dovuto a titolo di imposta». -/
def mancatoPagamentoDefinizione (residuoImposta : Euro) : Euro :=
  let s := sanzioneArt38c1 residuoImposta
  s + frazione s (1, 2)

/-! ## Art. 69-triciester -/

/-- @fonte tu_sanzioni 69-triciester 1
Instalment other than the first, due under the Agenzia's answer (artt. 146
c. 5 and 149 c. 2-quinquies TU adempimenti), not paid by the next
instalment's deadline: art. 38 c. 1 increased by half, on the residual tax. -/
def mancatoPagamentoRataRisposta (residuoImposta : Euro) (primaRata pagataEntroSuccessiva : Bool) :
    Option Euro :=
  if primaRata || pagataEntroSuccessiva then none
  else some (mancatoPagamentoDefinizione residuoImposta)

end LeanLeggi.Codice.Sanzioni
