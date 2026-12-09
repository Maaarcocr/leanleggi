import LeanLeggi.Codice.Sanzioni.VocabolarioA
/-!
# TU sanzioni tributarie (D.Lgs. 173/2024), Titolo I: artt. 38–57

Payments and offsetting (art. 38 c. 1 is in `VocabolarioA`), withholdings,
payment forms, registration tax, mortgage and cadastral taxes, inheritance
and gift tax, stamp duty, government concession fees, insurance tax.
-/
namespace LeanLeggi.Codice.Sanzioni
open LeanLeggi.Codice

/-! ## Art. 38 — Versamenti e compensazioni -/

/-- @fonte tu_sanzioni 38 2
The c. 1 sanction applies to liquidations of higher tax under artt. 243,
244, 245, 276 and 279 TU adempimenti. -/
def sanzioneLiquidazioneMaggiorImposta (maggiorImposta : Euro) : Euro := sanzioneArt38c1 maggiorImposta

/-- @fonte tu_sanzioni 38 3
«Fuori dei casi di tributi iscritti a ruolo», the c. 1 sanction applies to
every failure to pay a tax or part of it on time. -/
def mancatoPagamentoTributo (nonVersato : Euro) (iscrittoARuolo : Bool) (giorniRitardo : Option Nat) :
    Option Euro :=
  if iscrittoARuolo then none else some (sanzioneArt38c1 nonVersato giorniRitardo)

/-- Classification of an offset credit under art. 73 c. 1 l)–m). -/
inductive CreditoIrregolare
  /-- l) n. 1: non-existent credit (lacking its constitutive conditions) -/
  | inesistenteN1
  /-- l) n. 2: non-existent credit whose lack is not detectable by automated or
  formal controls (fraud-type) -/
  | inesistenteN2
  /-- m) credit not due -/
  | nonSpettante
  /-- m) credit used without non-forfeiting instrumental formalities, still
  removable under c. 6 -/
  | adempimentiStrumentali
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 38 4
«Salvo quanto previsto dal comma 6, si considerano inesistenti ovvero non
spettanti i crediti rispettivamente previsti dall'articolo 73, comma 1,
lettere l) e m).» The classification is the art. 73 one (input). -/
def classificaCredito (inesistenteArt73l numero2 nonSpettanteArt73m strumentaleC6 : Bool) :
    Option CreditoIrregolare :=
  if inesistenteArt73l then some (if numero2 then .inesistenteN2 else .inesistenteN1)
  else if strumentaleC6 then some .adempimentiStrumentali
  else if nonSpettanteArt73m then some .nonSpettante
  else none

/-- Conditions of art. 38 c. 6. -/
structure CondizioniC6 where
  /-- a) the formalities are not required on pain of forfeiture -/
  nonAPenaDiDecadenza : Bool
  /-- b) removed within the filing deadline of the income-tax return for the
  year of the violation (or within a year if no return) -/
  rimossaInTermine : Bool

/-- @fonte tu_sanzioni 38 6 a
«gli adempimenti non siano previsti a pena di decadenza». -/
def condizioneC6a (c : CondizioniC6) : Bool := c.nonAPenaDiDecadenza

/-- @fonte tu_sanzioni 38 6 b
«la violazione sia rimossa entro il termine di presentazione della
dichiarazione annuale … ovvero, in assenza di una dichiarazione, entro un
anno dalla commissione». -/
def condizioneC6b (c : CondizioniC6) : Bool := c.rimossaInTermine

/-- @fonte tu_sanzioni 38 6
«Si applica la sanzione di 250 euro quando il credito e' utilizzato in
compensazione in difetto dei prescritti adempimenti amministrativi di
carattere strumentale», both conditions a) and b) being met. -/
def sanzioneAdempimentiStrumentali (c : CondizioniC6) : Option Euro :=
  if condizioneC6a c && condizioneC6b c then some (euro 250) else none

/-- @fonte tu_sanzioni 38 5
Credit not due (art. 73 c. 1 m): «25 per cento del credito utilizzato in
compensazione», also when formalities not on pain of forfeiture were not
removed within the c. 6 terms. -/
def creditoNonSpettante (utilizzato : Euro) : Euro := pct utilizzato 25 100

/-- @fonte tu_sanzioni 38 7
Non-existent credit (art. 73 c. 1 l n. 1): «70 per cento del credito
utilizzato in compensazione». -/
def creditoInesistente (utilizzato : Euro) : Euro := pct utilizzato 70 100

/-- @fonte tu_sanzioni 38 8
Non-existent credit under l) n. 2: the c. 7 sanction «aumentata dalla meta'
al doppio». -/
def creditoInesistenteFraudolento (utilizzato : Euro) : Forbice :=
  dallaMetaAlDoppio (creditoInesistente utilizzato)

/-- Sanction for an offset credit, cc. 4–8 together. -/
def sanzioneCompensazione (k : CreditoIrregolare) (utilizzato : Euro) (c : CondizioniC6) : Forbice :=
  match k with
  | .inesistenteN1 => Forbice.fissa (creditoInesistente utilizzato)
  | .inesistenteN2 => creditoInesistenteFraudolento utilizzato
  | .nonSpettante => Forbice.fissa (creditoNonSpettante utilizzato)
  | .adempimentiStrumentali =>
    match sanzioneAdempimentiStrumentali c with
    | some s => Forbice.fissa s
    | none => Forbice.fissa (creditoNonSpettante utilizzato)

/-- @fonte tu_sanzioni 38 9
Outside art. 36 c. 12, group VAT surplus offset (art. 91 c. 1 TU IVA) with
the guarantee of art. 116 filed «oltre il termine di novanta giorni»: the c. 1
sanction on the surplus offset. -/
def garanziaGruppoOltre90 (eccedenzaCompensata : Euro) (giorniRitardoGaranzia : Nat) : Option Euro :=
  if giorniRitardoGaranzia > 90 then some (sanzioneArt38c1 eccedenzaCompensata) else none

/-- @fonte tu_sanzioni 38 10
No sanction «quando i versamenti sono stati tempestivamente eseguiti a ufficio
o concessionario diverso da quello competente». -/
def esenteUfficioDiverso (tempestivo ufficioDiverso : Bool) : Bool := tempestivo && ufficioDiverso

/-! ## Art. 38-bis -/

/-- @fonte tu_sanzioni 38-bis 1 a
Assumption of another's tax debt with offsetting against the art. 251 c. 2 TU
adempimenti ban: to the assuming party, the sanctions of art. 38 cc. 5 or 7. -/
def sanzioneAccollante (utilizzato : Euro) (inesistente : Bool) : Euro :=
  if inesistente then creditoInesistente utilizzato else creditoNonSpettante utilizzato

/-- @fonte tu_sanzioni 38-bis 1 b
To the assumed debtor, the art. 38 c. 1 sanction. -/
def sanzioneAccollato (debitoNonVersato : Euro) : Euro := sanzioneArt38c1 debitoNonVersato

/-! ## Art. 38-ter -/

/-- @fonte tu_sanzioni 38-ter 1
Offsetting despite enrolled overdue state taxes (art. 6 TU versamenti): «50
per cento dell'importo dei debiti iscritti a ruolo … fino a concorrenza
dell'ammontare indebitamente compensato», not while the enrolment is
challenged, and never above 50 % of the amount offset; art. 22 terms run
from the day after the challenge is settled. -/
def compensazioneConRuoliScaduti (debitiARuolo compensato : Euro) (contestazionePendente : Bool) :
    Option Euro :=
  if contestazionePendente then none
  else some (min (pct debitiARuolo 50 100) (pct compensato 50 100))

/-! ## Art. 39 — Ritenute alla fonte -/

/-- @fonte tu_sanzioni 39 1
Withholding not made in whole or part: «20 per cento dell'ammontare non
trattenuto». -/
def ritenutaNonEseguita (nonTrattenuto : Euro) : Euro := pct nonTrattenuto 20 100

/-! ## Art. 40 — Documenti di versamento -/

/-- @fonte tu_sanzioni 40 1
Payment forms lacking elements to identify the payer or allocate the sum:
«da euro 100 a euro 500». -/
def documentoVersamentoIncompleto : Forbice := Forbice.euri 100 500

/-- @fonte tu_sanzioni 40 2
«Il concessionario per la riscossione e' tenuto a comunicare l'infrazione
all'ufficio o all'ente impositore.» Whether the collector is in breach. -/
def concessionarioInadempiente (infrazioneRilevata comunicata : Bool) : Bool :=
  infrazioneRilevata && !comunicata

/-- @fonte tu_sanzioni 40 3
Payment form with offset data not filed: «euro 100, ridotta a euro 50 se il
ritardo non e' superiore a cinque giorni lavorativi». -/
def modelloCompensazioneOmesso (giorniLavorativiRitardo : Option Nat) : Euro :=
  match giorniLavorativiRitardo with
  | some g => if g ≤ 5 then euro 50 else euro 100
  | none => euro 100

/-! ## Art. 41 — Registrazione -/

/-- @fonte tu_sanzioni 41 1
Registration not requested, or art. 23 TU registro reports not filed: «120 per
cento dell'imposta dovuta, con un minimo di 250 euro»; with a delay «non
superiore a trenta giorni»: «45 per cento …, con un minimo di 150 euro». -/
def omessaRegistrazione (imposta : Euro) (giorniRitardo : Option Nat) : Euro :=
  match giorniRitardo with
  | some g => if entroGiorni g 30 then percentualeConMinimo imposta 45 (euro 150)
              else percentualeConMinimo imposta 120 (euro 250)
  | none => percentualeConMinimo imposta 120 (euro 250)

/-- @fonte tu_sanzioni 41 1-bis
Unregistered deeds or oral contracts mentioned in another deed (art. 26 TU
registro): if the deed mentioned was subject to registration «in termine
fisso», the art. 41 sanction is also due. -/
def enunciazioneAttoNonRegistrato (impostaAttoEnunciato : Euro) (terminefisso : Bool) : Option Euro :=
  if terminefisso then some (omessaRegistrazione impostaAttoEnunciato none) else none

/-! ## Art. 41-bis -/

/-- @fonte tu_sanzioni 41-bis 1
Higher registration tax not paid within art. 13 c. 1 second period TU
registro: the art. 38 c. 1 sanction. -/
def maggioreImpostaRegistroNonPagata (importo : Euro) : Euro := sanzioneArt38c1 importo

/-- @fonte tu_sanzioni 41-bis 2
Higher tax liquidated under art. 45 c. 3 TU registro: art. 38 c. 1, «ridotto
di un terzo» if paid within the term of art. 45 c. 3 second period. -/
def liquidazioneArt45 (importo : Euro) (pagatoNelTermine : Bool) : Euro :=
  if pagatoNelTermine then ridottaDiUnTerzo (sanzioneArt38c1 importo) else sanzioneArt38c1 importo

/-! ## Art. 41-ter -/

/-- @fonte tu_sanzioni 41-ter 1
Payment for assignments, terminations and renewals of contracts (art. 21 c. 1
TU registro) not made: sanctioned under art. 38. -/
def versamentoProroghe (nonVersato : Euro) (giorniRitardo : Option Nat) : Euro :=
  sanzioneArt38c1 nonVersato giorniRitardo

/-! ## Art. 42 — Insufficiente dichiarazione di valore -/

/-- @fonte tu_sanzioni 42 1
If the finally assessed value (art. 298 cc. 3–4 TU adempimenti), «ridotto di
un quarto, supera quello dichiarato»: «70 per cento della maggiore imposta»;
for goods of art. 299 c. 5 even if the difference is within a quarter. -/
def insufficienteValore (accertato dichiarato maggiorImposta : Euro) (beniArt299c5 : Bool) : Euro :=
  if beniArt299c5 || accertato - accertato / 4 > dichiarato then pct maggiorImposta 70 100 else 0

theorem valore_entro_quarto : insufficienteValore 100 80 10 false = 0 := by decide

/-! ## Art. 43 — Occultazione di corrispettivo -/

/-- @fonte tu_sanzioni 43 1
Price concealed even in part: «120 per cento della differenza tra l'imposta
dovuta e quella gia' applicata …, detratto … l'importo della sanzione
eventualmente irrogata ai sensi dell'articolo 42». -/
def occultazioneCorrispettivo (dovuta applicata sanzioneArt42 : Euro) : Euro :=
  max 0 (pct (dovuta - applicata) 120 100 - sanzioneArt42)

/-- @fonte tu_sanzioni 43 1-bis
Substitute tax on gains from real estate (art. 244 TU redditi), price
concealed: «dal cinquanta al cento per cento della differenza», less any
art. 42 sanction. -/
def occultazionePlusvalenzaImmobili (dovuta applicata sanzioneArt42 : Euro) : Forbice :=
  let d := dovuta - applicata
  ⟨max 0 (pct d 50 100 - sanzioneArt42), max 0 (d - sanzioneArt42)⟩

/-! ## Art. 43-bis -/

/-- @fonte tu_sanzioni 43-bis 1
Data of art. 299 c. 11 TU adempimenti omitted, incomplete or false: «da 500
euro a 10.000 euro». -/
def datiArt299c11 : Forbice := Forbice.euri 500 10000

/-! ## Art. 44 — Repertorio -/

/-- @fonte tu_sanzioni 44 1
Public officials failing to present the repertory (art. 69 TU registro):
«da euro 1.000 a euro 5.000». -/
def repertorioNonPresentato : Forbice := Forbice.euri 1000 5000

/-- @fonte tu_sanzioni 44 2
Public officials not observing art. 68 TU registro: «da euro 500 a euro
2.000». -/
def repertorioIrregolare : Forbice := Forbice.euri 500 2000

/-- @fonte tu_sanzioni 44 3
Repertory presented «con ritardo superiore a sessanta giorni» or not
regularized in time: suspension from office «per un periodo non superiore a
sei mesi» (maximum months, if applicable). -/
def sospensionePubblicoUfficiale (giorniRitardo : Nat) (regolarizzatoInTermine : Bool) : Option Nat :=
  if giorniRitardo > 60 || !regolarizzatoInTermine then some 6 else none

/-- Who asks for the c. 3 suspension. -/
inductive Richiedente
  | procuratoreRepubblica
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 44 4
«Il procuratore della Repubblica, su rapporto dell'Agenzia delle entrate,
chiede all'autorita' competente» the c. 3 suspension. -/
def richiestaSospensione (rapportoAgenzia : Bool) : Option Richiedente :=
  if rapportoAgenzia then some .procuratoreRepubblica else none

/-! ## Art. 44-bis -/

/-- @fonte tu_sanzioni 44-bis 1
False declaration or loss of the first-home benefits (art. 1 nota 1 tariffa
TU registro): «30 per cento delle imposte di registro, ipotecaria e catastale
dovute nella misura ordinaria»; for VAT sales, 30 % of the difference
between the ordinary and the reduced VAT. -/
def decadenzaPrimaCasa (imposteOrdinarie : Euro) (ivaOrdinariaEAgevolata : Option (Euro × Euro)) : Euro :=
  match ivaOrdinariaEAgevolata with
  | some (o, a) => pct (o - a) 30 100
  | none => pct imposteOrdinarie 30 100

/-- @fonte tu_sanzioni 44-bis 2
To the borrower: «30 per cento della differenza tra l'imposta sostitutiva di
cui all'articolo 18, terzo comma, del d.P.R. 601/1973 e quella di cui al primo
comma». -/
def decadenzaMutuo (sostitutivaTerzoComma sostitutivaPrimoComma : Euro) : Euro :=
  pct (sostitutivaTerzoComma - sostitutivaPrimoComma) 30 100

/-- @fonte tu_sanzioni 44-bis 3
Art. 38 c. 1 also when, from the declaration of art. 20 sixth paragraph
d.P.R. 601/1973 and payments, higher tax or missing or late payments
result. -/
def sostitutivaFinanziamenti (nonVersato : Euro) (giorniRitardo : Option Nat) : Euro :=
  sanzioneArt38c1 nonVersato giorniRitardo

/-! ## Art. 44-ter -/

/-- @fonte tu_sanzioni 44-ter 1
Securitization support vehicles (art. 7.1 c. 4-quater L. 130/1999): later
transfer to businesses without the condition being met: «30 per cento delle
imposte di registro, ipotecaria e catastale dovute in misura ordinaria». -/
def cartolarizzazioneCondizioneMancata (imposteOrdinarie : Euro) (condizioneRealizzata : Bool) : Euro :=
  if condizioneRealizzata then 0 else pct imposteOrdinarie 30 100

/-! ## Art. 45 — Altre infrazioni -/

/-- @fonte tu_sanzioni 45 1
Refusing to show accounting records relevant to art. 298 c. 4 TU
adempimenti, or not complying with art. 64 TU registro requests: «da euro 250
a euro 2.000». -/
def infrazioniRegistro : Forbice := Forbice.euri 250 2000

/-- @fonte tu_sanzioni 45 2
Violations following requests under art. 302 TU adempimenti: the
provisions of titoli II and III apply (penalty regime determined there).
@parziale the reference «titoli II e III» does not say of which act; encoded
as the list of title numbers. -/
def regimeRichiesteArt302 : List Nat := [2, 3]

/-! ## Art. 46 — Trascrizione e annotazioni -/

/-- @fonte tu_sanzioni 46 1
Transcription or mandatory annotations omitted: «80 per cento
dell'imposta»; with delay «non superiore a trenta giorni», «45 per cento». -/
def omessaTrascrizione (imposta : Euro) (giorniRitardo : Option Nat) : Euro :=
  match giorniRitardo with
  | some g => if entroGiorni g 30 then pct imposta 45 100 else pct imposta 80 100
  | none => pct imposta 80 100

/-- @fonte tu_sanzioni 46 2
Fixed-tax, untaxed, on-credit or already paid transcriptions: «da euro 100 a
euro 2.000, ridotta a euro 50» if within thirty days. -/
def omessaTrascrizioneSenzaImposta (giorniRitardo : Option Nat) : Forbice :=
  match giorniRitardo with
  | some g => if entroGiorni g 30 then Forbice.fissa (euro 50) else Forbice.euri 100 2000
  | none => Forbice.euri 100 2000

/-! ## Art. 47 — Dichiarazione di successione -/

/-- @fonte tu_sanzioni 47 1
Inheritance return (or substitute or supplementary) omitted: «120 per cento
dell'imposta liquidata o riliquidata d'ufficio»; no tax: «da euro 250 a euro
1.000»; delay «non superiore a trenta giorni»: 45 %, or «da euro 150 a euro
500» if no tax. -/
def omessaDichiarazioneSuccessione (imposta : Euro) (giorniRitardo : Option Nat) : Forbice :=
  let entro30 := match giorniRitardo with | some g => entroGiorni g 30 | none => false
  if imposta > 0 then
    Forbice.fissa (pct imposta (if entro30 then 45 else 120) 100)
  else if entro30 then Forbice.euri 150 500 else Forbice.euri 250 1000

/-! ## Art. 48 — Infedelta' della dichiarazione -/

/-- @fonte tu_sanzioni 48 1
Omitted or unfaithful data, or non-existent liabilities: «80 per cento della
differenza di imposta»; same for whoever issues false certificates of
deductible liabilities, on the corresponding tax. -/
def infedeltaSuccessione (differenzaImposta : Euro) : Euro := pct differenzaImposta 80 100

/-- @fonte tu_sanzioni 48 2
No c. 1 sanction on the tax for the higher assessed value of assets other
than those of art. 309 c. 6 TU adempimenti, «se il valore accertato non supera
di un quarto quello dichiarato». -/
def infedeltaValore (accertato dichiarato differenzaImposta : Euro) (beniArt309c6 : Bool) : Euro :=
  if !beniArt309c6 && 4 * accertato ≤ 5 * dichiarato then 0 else infedeltaSuccessione differenzaImposta

/-- @fonte tu_sanzioni 48 3
Data not affecting the tax, or missing or irregular attachments: «da euro 250
a euro 1.000», halved if regularized «nel termine di sessanta giorni dalla
richiesta dell'ufficio». -/
def infedeltaNonIncidente (giorniRegolarizzazione : Option Nat) : Forbice :=
  match giorniRegolarizzazione with
  | some g => if entroGiorni g 60 then (Forbice.euri 250 1000).scala (1, 2) else Forbice.euri 250 1000
  | none => Forbice.euri 250 1000

/-! ## Art. 48-bis -/

/-- @fonte tu_sanzioni 48-bis 1
Higher tax liquidated under art. 118 c. 3 TU registro: art. 38 c. 1,
«ridotta a un terzo» if paid within the term. -/
def liquidazioneArt118 (importo : Euro) (pagatoNelTermine : Bool) : Euro :=
  if pagatoNelTermine then frazione (sanzioneArt38c1 importo) (1, 3) else sanzioneArt38c1 importo

/-! ## Art. 48-ter -/

/-- @fonte tu_sanzioni 48-ter 1
Previous gifts (art. 134 c. 2 TU registro) not or wrongly indicated: «da una a
due volte la maggiore imposta dovuta», jointly on donors and donees. -/
def donazioniAnteriori (maggiorImposta : Euro) : Forbice :=
  Forbice.proporzionale maggiorImposta (1, 1) (2, 1)

/-! ## Art. 49 — Altre violazioni -/

/-- @fonte tu_sanzioni 49 1
Heir or legatee of cultural goods in the cases of art. 98 c. 4 TU registro:
«80 per cento dell'imposta o della maggiore imposta dovuta» from inclusion in
the estate or exclusion of the art. 110 reduction. -/
def beniCulturali (maggiorImposta : Euro) : Euro := pct maggiorImposta 80 100

/-- @fonte tu_sanzioni 49 2
Breach of the bans of art. 130 cc. 1 and 3 TU registro, or of the c. 4 duty:
«80 per cento dell'imposta o della maggior imposta dovuta» on the goods
concerned (doubled for public officials and banks, c. 4). -/
def divietiArt130 (imposta : Euro) (soggettoQualificato : Bool) : Euro :=
  pct imposta (if soggettoQualificato then 160 else 80) 100

/-- @fonte tu_sanzioni 49 3
Breach of art. 130 c. 6 TU registro by the persons there or in c. 7, grantors
or depositaries: «da euro 250 a euro 2.000» (doubled for public officials and
banks, c. 4). -/
def violazioneArt130c6 (soggettoQualificato : Bool) : Forbice :=
  if soggettoQualificato then Forbice.euri 500 4000 else Forbice.euri 250 2000

/-- @fonte tu_sanzioni 49 3 a
«non ottempera alle richieste dell'ufficio o comunica dati incompleti o
infedeli». -/
def art49c3a (soggettoQualificato : Bool) : Forbice := violazioneArt130c6 soggettoQualificato
/-- @fonte tu_sanzioni 49 3 b
«dichiara di non possedere, rifiuta di esibire o sottrae all'ispezione
documenti o scritture … dei quali risulti con certezza l'esistenza». -/
def art49c3b (soggettoQualificato : Bool) : Forbice := violazioneArt130c6 soggettoQualificato
/-- @fonte tu_sanzioni 49 3 c
Refuses to sign the art. 108 c. 3 attestation, to hand over liability titles
or allow copies, or to issue the extracts and copies of artt. 108 and 115
c. 1 TU registro. -/
def art49c3c (soggettoQualificato : Bool) : Forbice := violazioneArt130c6 soggettoQualificato

/-- Who is bound by a duty or ban (art. 49 c. 4). -/
inductive SoggettoObbligato
  | pubblicoUfficiale | pubblicoImpiegato | banca | intermediario | posteItaliane | altro
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 49 4
The cc. 2–3 sanction «e' raddoppiata» for public officials or employees,
banks, credit or brokerage companies, Poste Italiane. -/
def soggettoQualificato (s : SoggettoObbligato) : Bool := s != .altro

/-! ## Art. 50 — Determinazione della sanzione -/

/-- @fonte tu_sanzioni 50 1
Proportional sanctions are measured on the tax «al netto delle riduzioni e
delle detrazioni» of artt. 110 cc. 1–6 and 111 TU registro. -/
def impostaBaseSanzione (imposta riduzioni detrazioni : Euro) : Euro :=
  max 0 (imposta - riduzioni - detrazioni)

/-! ## Art. 50-bis -/

/-- @fonte tu_sanzioni 50-bis 1
Conditions of art. 89 c. 6 periods 1–4 TU registro not met: the art. 38 c. 1
sanction. -/
def condizioniArt89c6 (imposta : Euro) (rispettate : Bool) : Euro :=
  if rispettate then 0 else sanzioneArt38c1 imposta

/-! ## Art. 51 — Soggetti tenuti a specifici adempimenti -/

/-- @fonte tu_sanzioni 51 1
Breach of art. 156 TU registro: «per ogni atto, documento o registro … da euro
100 a euro 200». -/
def adempimentiArt156 (atti : Nat) : Forbice := (Forbice.euri 100 200).scala (atti, 1)

/-! ## Art. 52 — Imposta di bollo -/

/-- @fonte tu_sanzioni 52 1
Stamp duty due from the outset not paid: tax plus «80 per cento dell'imposta o
della maggiore imposta». -/
def bolloNonCorrisposto (imposta : Euro) : Euro := pct imposta 80 100

/-- @fonte tu_sanzioni 52 2
Bills of exchange (art. 32 second paragraph L. 227/1977 aside): «da due a
dieci volte l'imposta, con un minimo di euro 100». -/
def bolloCambiali (imposta : Euro) : Forbice :=
  (Forbice.proporzionale imposta (2, 1) (10, 1)).conMinimo (euro 100)

/-- @fonte tu_sanzioni 52 3
Adjustment return (art. 150 cc. 5 and 10 TU registro) omitted or unfaithful:
«80 per cento dell'imposta dovuta»; delay «non superiore a trenta giorni»:
45 %. -/
def dichiarazioneConguaglio (imposta : Euro) (giorniRitardo : Option Nat) : Euro :=
  match giorniRitardo with
  | some g => if entroGiorni g 30 then pct imposta 45 100 else pct imposta 80 100
  | none => pct imposta 80 100

/-! ## Art. 52-bis -/

/-- @fonte tu_sanzioni 52-bis 1
Stamp duty on e-invoices (art. 6 c. 2 DM 17 June 2014) paid late, not or
insufficiently: art. 38 c. 1, «ridotta a un terzo» if paid within thirty days
of the communication. -/
def bolloFattureElettroniche (nonVersato : Euro) (giorniDallaComunicazione : Option Nat) : Euro :=
  match giorniDallaComunicazione with
  | some g => if entroGiorni g 30 then frazione (sanzioneArt38c1 nonVersato) (1, 3) else sanzioneArt38c1 nonVersato
  | none => sanzioneArt38c1 nonVersato

/-! ## Art. 54 — Valori di bollo usati -/

/-- Criminal penalty borrowed from the penal code. -/
structure PenaRinvio where
  articoloCodicePenale : Nat
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 54 1
Holding for sale or selling used stamped paper or stamps: «punito con le pene
stabilite dall'articolo 466 del codice penale». -/
def valoriBolloUsati (detieneOSmercia : Bool) : Option PenaRinvio :=
  if detieneOSmercia then some ⟨466⟩ else none

/-! ## Art. 54-bis -/

/-- @fonte tu_sanzioni 54-bis 1
Tax of art. 167 c. 1 TU registro not paid: «sanzione pari all'importo non
versato». -/
def omessoVersamentoArt167 (nonVersato : Euro) : Euro := nonVersato

/-! ## Art. 55 — Concessioni governative -/

/-- @fonte tu_sanzioni 55 1
Activity without the deed or the fee paid: «90 per cento della tassa
medesima e, in ogni caso, non inferiore a euro 100». -/
def attivitaSenzaConcessione (tassa : Euro) : Euro := percentualeConMinimo tassa 90 (euro 100)

/-- @fonte tu_sanzioni 55 2
Public official issuing deeds without payment: «da euro 100 a euro 500» and
liable for the fee, subject to recourse. Returns (sanction, fee owed). -/
def pubblicoUfficialeConcessioni (tassa : Euro) : Forbice × Euro := (Forbice.euri 100 500, tassa)

/-! ## Art. 56 — Assicurazioni private e contratti vitalizi -/

/-- @fonte tu_sanzioni 56 1
Violations of the insurance-tax rules of the TU tributi erariali minori are
punished with the administrative sanctions of letters a)–n) below. -/
def art56Applicabile (violazioneTUTributiMinoriAssicurazioni : Bool) : Bool :=
  violazioneTUTributiMinoriAssicurazioni

/-- @fonte tu_sanzioni 56 1 a
Premium registers not kept (artt. 7, 8, 11 TU tributi minori): «da euro 2.000
a euro 5.000». -/
def assicA : Forbice := Forbice.euri 2000 5000
/-- @fonte tu_sanzioni 56 1 b
Taxable items not entered: «100 per cento dell'imposta dovuta sulle partite
non registrate». -/
def assicB (imposta : Euro) : Euro := imposta
/-- @fonte tu_sanzioni 56 1 c
Unfaithful base or kind of insurance in the registers: «70 per cento
dell'imposta dovuta sulla somma occultata …». -/
def assicC (imposta : Euro) : Euro := pct imposta 70 100
/-- @fonte tu_sanzioni 56 1 d
Registers not shown (art. 14) and other art. 14 breaches: «da euro 1.000 a
euro 4.000». -/
def assicD : Forbice := Forbice.euri 1000 4000
/-- @fonte tu_sanzioni 56 1 e
Unfaithful base in policies and receipts: «70 per cento …, con un minimo di
euro 100». -/
def assicE (imposta : Euro) : Euro := percentualeConMinimo imposta 70 (euro 100)
/-- @fonte tu_sanzioni 56 1 f
Art. 8 c. 2 a)–b): «da euro 100 a euro 500». -/
def assicF : Forbice := Forbice.euri 100 500
/-- @fonte tu_sanzioni 56 1 g
Original statements (art. 8 c. 2 c) or contracts (art. 11 c. 3) not kept:
«da euro 100 a euro 500». -/
def assicG : Forbice := Forbice.euri 100 500
/-- @fonte tu_sanzioni 56 1 h
Return of artt. 12–13 not filed in time: «100 per cento dell'imposta dovuta
sulla somma non denunziata, con un minimo di euro 100»; tax computed net of
payments on premiums of the period and of the previous year's credit not
claimed. -/
def assicH (impostaLorda versamenti creditoPrecedente : Euro) : Euro :=
  max (euro 100) (max 0 (impostaLorda - versamenti - creditoPrecedente))
/-- @fonte tu_sanzioni 56 1 i
Unfaithful artt. 12–13 return: «70 per cento …, con un minimo di euro 100». -/
def assicI (imposta : Euro) : Euro := percentualeConMinimo imposta 70 (euro 100)
/-- @fonte tu_sanzioni 56 1 l
Art. 16 c. 2 breached: «da euro 100 a euro 500» on the insurer; an insurer
recovering more than due: «da euro 100 a euro 1000» and must refund the
excess to the policyholder. Returns (sanction, refund). -/
def assicL (rifusoInPiu : Euro) : Forbice × Euro :=
  if rifusoInPiu > 0 then ((Forbice.euri 100 500).somma (Forbice.euri 100 1000), rifusoInPiu)
  else (Forbice.euri 100 500, 0)
/-- @fonte tu_sanzioni 56 1 m
Art. 19 return not filed in time: «da euro 250 a euro 1000». -/
def assicM : Forbice := Forbice.euri 250 1000
/-- @fonte tu_sanzioni 56 1 n
Art. 12 return filed late «entro novanta giorni» from the deadline: «euro
250». -/
def assicN (giorniRitardo : Nat) : Option Euro :=
  if giorniRitardo > 0 && entroGiorni giorniRitardo 90 then some (euro 250) else none

/-! ## Art. 57 — Altre disposizioni -/

/-- @fonte tu_sanzioni 57 1
Sums collected under art. 56 are shared under L. 168/1951 «detratto il 10 per
cento per spese inerenti alla riscossione». Returns the amount to share. -/
def sommaDaRipartire (riscosso : Euro) : Euro := riscosso - pct riscosso 10 100

end LeanLeggi.Codice.Sanzioni
