import LeanLeggi.Codice.Sanzioni.VocabolarioA
/-!
# TU sanzioni tributarie (D.Lgs. 173/2024): artt. 27–32

Sanctions for violations on income-tax and IRAP returns, withholding-agent
returns, land-income variations, VAT returns and refunds, VAT documentation
and registration, exports.
-/
namespace LeanLeggi.Codice.Sanzioni
open LeanLeggi.Codice

/-- Status of a late return (shared by artt. 27, 28, 30). -/
structure Tardivita where
  /-- days after the deadline the return was filed (`none`: never filed) -/
  giorniRitardo : Option Nat
  /-- filed within the terms of art. 293 TU adempimenti (or art. 57 d.P.R.
  633/1972 for VAT) -/
  entroTermineAccertamento : Bool
  /-- formal knowledge of accessi, ispezioni, verifiche or assessment -/
  conoscenzaAccessi : Bool

/-- Filed late beyond ninety days but within the assessment terms and before
any formal knowledge of controls (artt. 27 c. 2, 28 c. 2, 30 cc. 2 and 4). -/
def tardivaOltre90Regolare (t : Tardivita) : Bool :=
  match t.giorniRitardo with
  | some g => decide (g > 90) && t.entroTermineAccertamento && !t.conoscenzaAccessi
  | none => false

/-! ## Art. 27 — Dichiarazione imposte sui redditi e IRAP -/

/-- @fonte tu_sanzioni 27 1
Omitted income-tax or IRAP return: «120 per cento dell'ammontare delle imposte
dovute, con un minimo di euro 250»; with no tax due «da euro 250 a euro
1.000», up to double for subjects keeping accounting records. -/
def omessaDichiarazioneRedditi (imposteDovute : Euro) (obbligatoScritture : Bool) : Forbice :=
  if imposteDovute > 0 then Forbice.fissa (percentualeConMinimo imposteDovute 120 (euro 250))
  else if obbligatoScritture then Forbice.euri 250 2000
  else Forbice.euri 250 1000

/-- @fonte tu_sanzioni 27 2
Return filed more than ninety days late but within art. 293 TU adempimenti
and before formal knowledge of controls: art. 38 c. 1 sanction «aumentata al
triplo» on the tax due; if no tax due, c. 1 second and third periods. -/
def dichiarazioneTardivaRedditi (imposteDovute : Euro) (obbligatoScritture : Bool) (t : Tardivita) :
    Forbice :=
  if !tardivaOltre90Regolare t then omessaDichiarazioneRedditi imposteDovute obbligatoScritture
  else if imposteDovute > 0 then Forbice.fissa (3 * sanzioneArt38c1 imposteDovute)
  else omessaDichiarazioneRedditi 0 obbligatoScritture

/-- @fonte tu_sanzioni 27 3
Unfaithful return (lower income or production value, lower tax, higher
credit, undue deductions or detractions even if granted at withholding):
«70 per cento della maggior imposta dovuta o della differenza del credito
utilizzato, con un minimo di euro 150». -/
def infedeleDichiarazioneRedditi (maggiorImpostaOCredito : Euro) : Euro :=
  percentualeConMinimo maggiorImpostaOCredito 70 (euro 150)

/-- @fonte tu_sanzioni 27 4
Violation of c. 3 emerging from a supplementary return within art. 293 terms
and before controls: art. 38 c. 1 «aumentata al doppio»; if no tax due, the
c. 3 minimum. -/
def integrativaRedditi (imposteDovute : Euro) : Euro :=
  if imposteDovute > 0 then 2 * sanzioneArt38c1 imposteDovute else euro 150

/-- @fonte tu_sanzioni 27 5
The c. 3 sanction «e' aumentata dalla meta' al doppio» when committed with
false documents or for non-existent operations, artifice, deceit, simulated
or fraudulent conduct. -/
def infedeleFraudolentaRedditi (maggiorImpostaOCredito : Euro) : Forbice :=
  dallaMetaAlDoppio (infedeleDichiarazioneRedditi maggiorImpostaOCredito)

/-- @fonte tu_sanzioni 27 6
Outside c. 5, reduced by one third when the higher tax or lower credit is
«complessivamente inferiori al tre per cento dell'imposta e del credito
dichiarati e comunque complessivamente inferiori a euro 30.000», or when the
infidelity is a timing error whose positive item was already taxed in the
assessed year or earlier; «Se non vi e' alcun danno per l'Erario, la sanzione
e' pari a euro 250». -/
def infedeleRedditiRidotta (maggiorImposta minoreCredito imposteDichiarate creditoDichiarato : Euro)
    (fraudolenta erroreImputazioneTemporale componenteGiaTassato nessunDanno : Bool) : Option Euro :=
  let diff := maggiorImposta + minoreCredito
  let s := infedeleDichiarazioneRedditi diff
  if fraudolenta then none
  else if erroreImputazioneTemporale && componenteGiaTassato && nessunDanno then some (euro 250)
  else if (decide (100 * diff < 3 * (imposteDichiarate + creditoDichiarato)) && decide (diff < euro 30000)) ||
      (erroreImputazioneTemporale && componenteGiaTassato)
  then some (ridottaDiUnTerzo s) else none

theorem infedele_ridotta :
    infedeleRedditiRidotta (euro 1000) 0 (euro 100000) 0 false false false false
      = some (euro 700 - euro 700 / 3) := by decide

/-- @fonte tu_sanzioni 27 7
«Per maggiore imposta si intende la differenza tra l'ammontare del tributo
liquidato in base all'accertamento e quello liquidabile in base alle
dichiarazioni» (artt. 243 and 245 TU adempimenti). -/
def maggioreImposta (liquidatoAccertamento liquidabileDichiarazione : Euro) : Euro :=
  liquidatoAccertamento - liquidabileDichiarazione

/-- Penalty protection by documentation (art. 27 cc. 8, 9, 9-bis; art. 28
c. 9). -/
structure DocumentazioneIdonea where
  /-- documentation delivered during the access, inspection or audit -/
  consegnata : Bool
  /-- documentation suitable under the provvedimento / decree (input) -/
  idonea : Bool
  /-- possession communicated in the required manner and terms -/
  comunicata : Bool

/-- Protection applies: suitable documentation delivered and its possession
communicated. -/
def protezioneDocumentale (d : DocumentazioneIdonea) : Bool :=
  d.consegnata && d.idonea && d.comunicata

/-- @fonte tu_sanzioni 27 8
Transfer pricing (art. 119 c. 8 TU redditi): the c. 3 sanction does not apply
if the taxpayer delivers suitable documentation during the audit and has
communicated its possession; without communication c. 3 applies. -/
def infedeleTransferPricing (maggiorImposta : Euro) (d : DocumentazioneIdonea) : Euro :=
  if protezioneDocumentale d then 0 else infedeleDichiarazioneRedditi maggiorImposta

/-- @fonte tu_sanzioni 27 9
Hybrid mismatches (capo IV D.Lgs. 142/2018): same protection with
documentation «avente data certa» indicated in a ministerial decree. -/
def infedeleIbridi (maggiorImposta : Euro) (d : DocumentazioneIdonea) (dataCerta : Bool) : Euro :=
  if protezioneDocumentale d && dataCerta then 0 else infedeleDichiarazioneRedditi maggiorImposta

/-- @fonte tu_sanzioni 27 9-bis
Rectification of the «maggiorazione» of art. 118 cc. 18–19 TU redditi: same
protection with the documentation of art. 118 c. 23. -/
def infedeleMaggiorazione (maggiorImposta : Euro) (d : DocumentazioneIdonea) : Euro :=
  if protezioneDocumentale d then 0 else infedeleDichiarazioneRedditi maggiorImposta

/-- @fonte tu_sanzioni 27 10
Residential lease rent (artt. 203–206 TU redditi) omitted or understated: the
c. 1 and c. 3 sanctions «si applicano in misura raddoppiata». -/
def canoneLocazioneOmesso (imposteDovute : Euro) (obbligatoScritture : Bool) : Forbice :=
  (omessaDichiarazioneRedditi imposteDovute obbligatoScritture).scala (2, 1)

/-- @fonte tu_sanzioni 27 10
Understated rent: double the c. 3 sanction. -/
def canoneLocazioneInfedele (maggiorImposta : Euro) : Euro :=
  2 * infedeleDichiarazioneRedditi maggiorImposta

/-- @fonte tu_sanzioni 27 10-bis
Costs of goods or services not actually exchanged (art. 255 TU adempimenti):
«dal 25 al 50 per cento dell'ammontare delle spese o altri componenti
negativi»; art. 13 never applies and the only reduction is art. 18 c. 3. -/
def costiOperazioniInesistenti (costi : Euro) : Forbice := Forbice.proporzionale costi (25, 100) (50, 100)

/-! ## Art. 28 — Dichiarazione dei sostituti d'imposta -/

/-- @fonte tu_sanzioni 28 1
Omitted withholding-agent return: «120 per cento dell'ammontare delle
ritenute non versate, con un minimo di euro 250»; if all withholdings were
paid, «da euro 250 a euro 2.000». -/
def omessaDichiarazioneSostituto (ritenuteNonVersate : Euro) : Forbice :=
  if ritenuteNonVersate > 0 then Forbice.fissa (percentualeConMinimo ritenuteNonVersate 120 (euro 250))
  else Forbice.euri 250 2000

/-- @fonte tu_sanzioni 28 2
Filed more than ninety days late within art. 293 terms and before controls:
art. 38 c. 1 «aumentata al triplo»; if no withholdings due, c. 1 second
period. -/
def dichiarazioneTardivaSostituto (ritenuteNonVersate : Euro) (t : Tardivita) : Forbice :=
  if !tardivaOltre90Regolare t then omessaDichiarazioneSostituto ritenuteNonVersate
  else if ritenuteNonVersate > 0 then Forbice.fissa (3 * sanzioneArt38c1 ritenuteNonVersate)
  else Forbice.euri 250 2000

/-- @fonte tu_sanzioni 28 3
Declared amounts lower than assessed: «70 per cento dell'importo delle
ritenute non versate riferibili alla differenza, con un minimo di euro 250». -/
def infedeleSostituto (ritenuteDifferenza : Euro) : Euro :=
  percentualeConMinimo ritenuteDifferenza 70 (euro 250)

/-- @fonte tu_sanzioni 28 4
From a supplementary return within art. 293 terms and before controls:
art. 38 c. 1 «aumentata al doppio»; with no withholdings due, the c. 3
minimum. -/
def integrativaSostituto (ritenuteNonVersate : Euro) : Euro :=
  if ritenuteNonVersate > 0 then 2 * sanzioneArt38c1 ritenuteNonVersate else euro 250

/-- @fonte tu_sanzioni 28 5
C. 3 sanction «aumentata dalla meta' al doppio» with false documents,
artifice, deceit, simulated or fraudulent conduct. -/
def infedeleSostitutoFraudolenta (ritenuteDifferenza : Euro) : Forbice :=
  dallaMetaAlDoppio (infedeleSostituto ritenuteDifferenza)

/-- @fonte tu_sanzioni 28 6
Outside c. 5, reduced by one third when unpaid withholdings on the difference
are below 3 % of the withholdings on the declared amounts «e comunque
inferiore a euro 30.000». -/
def infedeleSostitutoRidotta (ritenuteDifferenza ritenuteDichiarate : Euro) (fraudolenta : Bool) : Option Euro :=
  if !fraudolenta && decide (100 * ritenuteDifferenza < 3 * ritenuteDichiarate) &&
      decide (ritenuteDifferenza < euro 30000)
  then some (ridottaDiUnTerzo (infedeleSostituto ritenuteDifferenza)) else none

/-- @fonte tu_sanzioni 28 7
In addition to cc. 1–4, «euro 50 per ogni percipiente non indicato». -/
def sanzionePercipienti (percipientiNonIndicati : Nat) : Euro := euro 50 * percipientiNonIndicati

/-- @fonte tu_sanzioni 28 8
«Per ritenute non versate si intende la differenza tra l'ammontare delle
maggiori ritenute accertate e quelle liquidabili in base alle dichiarazioni». -/
def ritenuteNonVersate (maggioriRitenuteAccertate liquidabili : Euro) : Euro :=
  maggioriRitenuteAccertate - liquidabili

/-- @fonte tu_sanzioni 28 9
Transfer pricing affecting conventional rates on royalties and interest
(art. 38 c. 4 TU versamenti): no c. 3 sanction with suitable documentation
delivered and its possession communicated. -/
def infedeleSostitutoTransferPricing (ritenuteDifferenza : Euro) (d : DocumentazioneIdonea) : Euro :=
  if protezioneDocumentale d then 0 else infedeleSostituto ritenuteDifferenza

/-! ## Art. 29 — Omessa denuncia delle variazioni dei redditi fondiari -/

/-- @fonte tu_sanzioni 29 1
Failure to report, in time, situations that increase dominical and agrarian
income: «da euro 250 a euro 2.000». -/
def omessaDenunciaVariazioni (denunciataInTermine aumentoReddito : Bool) : Option Forbice :=
  if aumentoReddito && !denunciataInTermine then some (Forbice.euri 250 2000) else none

/-! ## Art. 30 — Dichiarazione IVA e rimborsi -/

/-- Inputs for the VAT due under art. 30 c. 1. -/
structure ImpostaIvaPeriodo where
  impostaOperazioni : Euro
  versamentiPeriodo : Euro
  creditoAnnoPrecedenteNonChiestoARimborso : Euro
  detraibileDaLiquidazioniRegolari : Euro

/-- @fonte tu_sanzioni 30 1
«Per determinare l'imposta dovuta sono computati in detrazione tutti i
versamenti effettuati relativi al periodo, il credito dell'anno precedente
del quale non e' stato chiesto il rimborso, nonche' le imposte detraibili
risultanti dalle liquidazioni regolarmente eseguite.» -/
def impostaDovutaIva (i : ImpostaIvaPeriodo) : Euro :=
  max 0 (i.impostaOperazioni - i.versamentiPeriodo - i.creditoAnnoPrecedenteNonChiestoARimborso -
    i.detraibileDaLiquidazioniRegolari)

/-- @fonte tu_sanzioni 30 1
Omitted annual VAT return: «120 per cento dell'ammontare del tributo dovuto
… con un minimo di euro 250» (for the special OSS/IOSS regimes, on the VAT
due in Italy). -/
def omessaDichiarazioneIva (impostaDovuta : Euro) : Euro :=
  percentualeConMinimo impostaDovuta 120 (euro 250)

/-- @fonte tu_sanzioni 30 1
Special regimes (artt. 70.1 and 74-quinquies–74-septies d.P.R. 633/1972):
return filed «entro tre anni» from the due date: «45 per cento … con un
minimo di euro 200»; filed within the deadline of the following period's
return: «25 per cento … con un minimo di euro 100». -/
def dichiarazioneRegimiSpecialiTardiva (impostaDovutaItalia : Euro)
    (entroTermineSuccessivo entroTreAnni : Bool) : Option Euro :=
  if entroTermineSuccessivo then some (percentualeConMinimo impostaDovutaItalia 25 (euro 100))
  else if entroTreAnni then some (percentualeConMinimo impostaDovutaItalia 45 (euro 200))
  else none

/-- @fonte tu_sanzioni 30 1
After the liquidation of art. 54-bis.1 d.P.R. 633/1972 has been
communicated, «per imposta dovuta si intende la differenza tra l'ammontare
del tributo liquidato in base all'accertamento e quello gia' liquidato». -/
def impostaDovutaDopoLiquidazione (liquidatoAccertamento giaLiquidato : Euro) : Euro :=
  liquidatoAccertamento - giaLiquidato

/-- @fonte tu_sanzioni 30 1-bis
Liquidation under art. 277 TU adempimenti showing tax to pay: the c. 1
sanction on the liquidated tax; once the outcome is communicated, c. 2 is no
longer available. -/
def sanzioneLiquidazioneArt277 (impostaLiquidata : Euro) : Euro := omessaDichiarazioneIva impostaLiquidata

/-- @fonte tu_sanzioni 30 2
Filed more than ninety days late within art. 57 terms and before controls
(and, by c. 1-bis, before the art. 277 outcome is communicated): art. 38
c. 1 «aumentata al triplo»; if no tax due, the c. 1 minimum (250 euro). -/
def dichiarazioneIvaTardiva (impostaDovuta : Euro) (t : Tardivita) (esitoArt277Comunicato : Bool) :
    Euro :=
  if tardivaOltre90Regolare t && !esitoArt277Comunicato then
    (if impostaDovuta > 0 then 3 * sanzioneArt38c1 impostaDovuta else euro 250)
  else omessaDichiarazioneIva impostaDovuta

/-- @fonte tu_sanzioni 30 3
Omitted monthly return on intra-EU purchases (art. 100 c. 1 TU IVA):
sanction on the tax due for those operations; an understated return: on the
higher tax due. Returns the base of the sanction. -/
def baseIntracomunitariMensile (omessa : Bool) (impostaOperazioni maggiorImposta : Euro) : Euro :=
  if omessa then impostaOperazioni else maggiorImposta

/-- @fonte tu_sanzioni 30 4
Only non-taxable operations, or the return of art. 101 c. 4 TU IVA, or any
case without tax debt: «da euro 250 a euro 2.000»; filed more than ninety
days late within art. 57 terms and before controls: «da euro 150 a euro
1.000». -/
def omessaDichiarazioneSenzaDebito (t : Tardivita) : Forbice :=
  if tardivaOltre90Regolare t then Forbice.euri 150 1000 else Forbice.euri 250 2000

/-- @fonte tu_sanzioni 30 5
Lower tax or higher deductible or refundable surplus: «70 per cento della
maggior imposta dovuta o della differenza di credito utilizzato, con un
minimo di 150 euro». -/
def infedeleIva (maggiorImpostaOCredito : Euro) : Euro :=
  percentualeConMinimo maggiorImpostaOCredito 70 (euro 150)

/-- @fonte tu_sanzioni 30 6
From a supplementary return within art. 57 terms and before controls: art. 38
c. 1 «aumentata al doppio»; if no tax due, the c. 5 minimum. -/
def integrativaIva (impostaDovuta : Euro) : Euro :=
  if impostaDovuta > 0 then 2 * sanzioneArt38c1 impostaDovuta else euro 150

/-- @fonte tu_sanzioni 30 7
C. 5 sanction «aumentata dalla meta' al doppio» with false invoices or
non-existent operations, artifice, fraud; against the purchaser using
subjectively non-existent invoices only «se e' provata la compartecipazione
alla frode». -/
def infedeleIvaFraudolenta (maggiorImposta : Euro) (soggettivamenteInesistente
    compartecipazioneProvata : Bool) : Forbice :=
  if soggettivamenteInesistente && !compartecipazioneProvata then Forbice.fissa (infedeleIva maggiorImposta)
  else dallaMetaAlDoppio (infedeleIva maggiorImposta)

/-- @fonte tu_sanzioni 30 8
Outside c. 7, reduced by one third when the difference is below 3 % of the
declared tax or surplus «e, comunque, complessivamente inferiore a euro
30.000». -/
def infedeleIvaRidotta (differenza dichiarato : Euro) (fraudolenta : Bool) : Option Euro :=
  if !fraudolenta && decide (100 * differenza < 3 * dichiarato) && decide (differenza < euro 30000)
  then some (ridottaDiUnTerzo (infedeleIva differenza)) else none

/-- @fonte tu_sanzioni 30 9
«Per imposta dovuta si intende la differenza tra l'ammontare del tributo
liquidato in base all'accertamento e quello liquidabile in base alle
dichiarazioni» (art. 54-bis d.P.R. 633/1972). -/
def impostaDovutaIvaAccertamento (liquidatoAccertamento liquidabile : Euro) : Euro :=
  liquidatoAccertamento - liquidabile

/-- Kind of undue VAT refund (art. 30 c. 10). -/
inductive RimborsoIndebito
  /-- refund of the surplus without the conditions of art. 114 TU IVA -/
  | art114
  /-- non-resident refund under art. 118 TU IVA -/
  | nonResidenteArt118
  /-- non-resident refund under art. 120 TU IVA -/
  | nonResidenteArt120
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 30 10
Refund requested without the conditions of art. 114 TU IVA: «25 per cento
del credito rimborsato»; non-residents (art. 118): 100–200 %; (art. 120):
200–400 % of the sum refunded. -/
def sanzioneRimborsoIndebito (k : RimborsoIndebito) (rimborsato : Euro) : Forbice :=
  match k with
  | .art114 => Forbice.fissa (pct rimborsato 25 100)
  | .nonResidenteArt118 => Forbice.proporzionale rimborsato (1, 1) (2, 1)
  | .nonResidenteArt120 => Forbice.proporzionale rimborsato (2, 1) (4, 1)

/-- @fonte tu_sanzioni 30 11
Omitted or materially defective start or change-of-activity return (artt. 68
and 70 TU IVA), or OSS registration with incomplete data (also e-mail and
URL) preventing identification: «da euro 500 a euro 2.000», reduced «ad un
quinto del minimo» if regularized within thirty days of the office's
invitation. -/
def dichiarazioneInizioAttivita (giorniDallInvitoRegolarizzazione : Option Nat) : Forbice :=
  match giorniDallInvitoRegolarizzazione with
  | some g => if entroGiorni g 30 then Forbice.fissa (frazione (euro 500) (1, 5)) else Forbice.euri 500 2000
  | none => Forbice.euri 500 2000

/-! ## Art. 31 — Documentazione e registrazione IVA -/

/-- @fonte tu_sanzioni 31 1
Breach of documentation and registration duties on taxable operations, or
of identification of products, or lower tax indicated: «70 per cento
dell'imposta relativa all'imponibile non correttamente documentato o
registrato»; «da euro 250 a euro 2.000» when the liquidation was not
affected. Minimum 300 euro by c. 6 for the first two periods. -/
def documentazioneImponibili (imposta : Euro) (incisoLiquidazione : Bool) : Forbice :=
  if incisoLiquidazione then Forbice.fissa (max (pct imposta 70 100) (euro 300))
  else Forbice.euri 250 2000

/-- @fonte tu_sanzioni 31 2
Non-taxable, exempt, out-of-scope or reverse-charge operations (artt. 65 and
139 cc. 7–8 TU IVA): «5 per cento dei corrispettivi non documentati o non
registrati» (minimum 300 euro, c. 6); «da euro 250 a euro 2.000» when not
relevant even for income. -/
def documentazioneNonImponibili (corrispettivi : Euro) (rilevaReddito : Bool) : Forbice :=
  if rilevaReddito then Forbice.fissa (max (pct corrispettivi 5 100) (euro 300))
  else Forbice.euri 250 2000

/-- @fonte tu_sanzioni 31 3
Daily takings (art. 82 cc. 1–4 TU IVA) not or late memorized or
transmitted, or with incomplete or untrue data: per operation «70 per cento
dell'imposta corrispondente all'importo non memorizzato o trasmesso»
(minimum 300 euro, c. 6); same when the instruments fail; failure to request
maintenance in time or to have them verified, with no omitted entries: «da
euro 250 a euro 2.000». -/
def memorizzazioneCorrispettivi (impostaPerOperazione : List Euro) : Euro :=
  impostaPerOperazione.foldl (fun s i => s + max (pct i 70 100) (euro 300)) 0

/-- @fonte tu_sanzioni 31 3
Maintenance or verification failure without omitted entries. -/
def manutenzioneStrumenti (omesseAnnotazioni : Bool) : Option Forbice :=
  if omesseAnnotazioni then none else some (Forbice.euri 250 2000)

/-- @fonte tu_sanzioni 31 4
Receipts, tickets or transport documents not issued or understated: «in ogni
caso pari al 70 per cento dell'imposta corrispondente all'importo non
documentato» (minimum 300 euro, c. 6); same for omitted entries when the
cash registers fail; failure to request maintenance, with no omitted
entries: «da euro 250 a euro 2.000». -/
def mancataEmissioneRicevute (impostaNonDocumentata : Euro) : Euro :=
  max (pct impostaNonDocumentata 70 100) (euro 300)

/-- @fonte tu_sanzioni 31 5
Technical means (art. 139 c. 1 d TU IVA): document not supplemented with
name and VAT number of the payer of the tax: «20 per cento del corrispettivo»
(or of the value on the physical medium for the producer); «aumentate al 40
per cento» if the indications are untrue; minimum 300 euro (c. 6). -/
def mezziTecnici (base : Euro) (nonVeritiere : Bool) : Euro :=
  max (pct base (if nonVeritiere then 40 else 20) 100) (euro 300)

/-- @fonte tu_sanzioni 31 6
In the cases of cc. 1 (first and second periods), 2 (first), 3 (first),
4 (first and second) and 5 «la sanzione non puo' essere inferiore a euro
300» (applied in the definitions above). -/
def minimoArt31 : Euro := euro 300

/-- @fonte tu_sanzioni 31 6-bis
The sanctions of this article apply to invoices between residents or
established persons issued otherwise than as required by art. 77 c. 3 TU IVA
(electronic invoicing via SdI). Whether the invoice counts as violating. -/
def fatturaNonConforme (entrambiResidentiOStabiliti modalitaArt77c3 : Bool) : Bool :=
  entrambiResidentiOStabiliti && !modalitaArt77c3

/-- @fonte tu_sanzioni 31 7
Several documentation and registration breaches on the same operation: «la
sanzione e' applicata una sola volta». -/
def sanzioneUnicaOperazione (sanzioniStessaOperazione : List Euro) : Euro :=
  sanzioniStessaOperazione.foldl max 0

/-- @fonte tu_sanzioni 31 8
Undue deduction: «70 per cento dell'ammontare della detrazione compiuta»;
VAT charged at a higher rate or on exempt/non-taxable operations, paid by
the supplier: purchaser «fra 250 euro e 10.000 euro», keeping deduction of
the tax actually due (fraud and abuse aside); none of these applies if the
violation led to an unfaithful return sanctioned by art. 30 c. 5. -/
def detrazioneIllegittima (detrazione : Euro) (aliquotaErrataAssoltaDalCedente
    dichiarazioneInfedeleArt30c5 : Bool) : Option Forbice :=
  if dichiarazioneInfedeleArt30c5 then none
  else if aliquotaErrataAssoltaDalCedente then some (Forbice.euri 250 10000)
  else some (Forbice.fissa (pct detrazione 70 100))

/-- @fonte tu_sanzioni 31 9
Intra-EU purchase: the sanction applies even if, without the communication
of art. 101 c. 3 TU IVA, the operation was taxed in another member state:
taxation abroad excuses only if the communication was made.
@parziale the excusing effect of the communication is inferred a contrario. -/
def sanzioneAcquistoIntraUE (violazione tassataAltroStato comunicazioneArt101c3 : Bool) : Bool :=
  violazione && (!tassataAltroStato || !comunicazioneArt101c3)

/-- @fonte tu_sanzioni 31 10
Purchaser without a (regular) invoice: «70 per cento dell'imposta, con un
minimo di euro 250», unless he notifies the Agenzia «entro novanta giorni»
from when the invoice was due or the irregular one issued; no duty to check
the issuer's legal assessments based on subjective requirements. -/
def acquistoSenzaFattura (imposta : Euro) (giorniComunicazione : Option Nat) : Euro :=
  match giorniComunicazione with
  | some g => if entroGiorni g 90 then 0 else percentualeConMinimo imposta 70 (euro 250)
  | none => percentualeConMinimo imposta 70 (euro 250)

/-- @fonte tu_sanzioni 31 11
Purchaser omitting reverse-charge duties (artt. 64, 133 c. 6, 139 cc. 7–8,
97 c. 1, 98 c. 1 TU IVA): «fra 500 euro e 10.000 euro»; if the operation is
not in the accounts, «5 per cento dell'imponibile, con un minimo di 1.000
euro»; plus c. 8 on the non-deductible tax unless an art. 30 c. 5 infidelity
results. Same when the supplier did not invoice and the purchaser did not
self-invoice and inform the office within ninety days. -/
def inversioneContabileOmessa (imponibile : Euro) (inContabilita : Bool) : Forbice :=
  if inContabilita then Forbice.euri 500 10000
  else Forbice.fissa (max (pct imponibile 5 100) (euro 1000))

/-- @fonte tu_sanzioni 31 11
Self-invoicing route of the fourth period: the purchaser avoids the sanction
by informing the office, issuing the invoice and charging the tax by reverse
charge within ninety days. -/
def autofatturaTempestiva (giorni : Nat) (informato emessa assolta : Bool) : Bool :=
  entroGiorni giorni 90 && informato && emessa && assolta

/-- @fonte tu_sanzioni 31 12
VAT wrongly charged by the supplier where reverse charge applied: the
purchaser keeps the deduction, does not owe the tax, but «e' punito con la
sanzione amministrativa compresa fra 250 euro e 10.000 euro», jointly with
the supplier; with proven awareness of evasion or fraud, c. 1 applies. -/
def reverseChargeAssoltoDalCedente (imposta : Euro) (consapevoleFrode : Bool) : Forbice :=
  if consapevoleFrode then documentazioneImponibili imposta true else Forbice.euri 250 10000

/-- @fonte tu_sanzioni 31 13
VAT wrongly self-charged by the purchaser where reverse charge did not apply:
the supplier owes 250–10,000 euro, jointly with the purchaser; with proven
awareness of fraud, c. 1 applies. -/
def reverseChargeAssoltoDalCessionario (imposta : Euro) (consapevoleFrode : Bool) : Forbice :=
  if consapevoleFrode then documentazioneImponibili imposta true else Forbice.euri 250 10000

/-- @fonte tu_sanzioni 31 14
Reverse charge applied to exempt or out-of-scope operations: both debit and
deduction are expunged; for non-existent operations, also «5 per cento
dell'imponibile, con un minimo di 1.000 euro»; with proven awareness of
fraud, c. 8 (70 % of the tax not deductible) instead. -/
def reverseChargeImproprio (imponibile impostaNonDetraibile : Euro)
    (operazioneInesistente consapevoleFrode : Bool) : Euro :=
  if operazioneInesistente && consapevoleFrode then pct impostaNonDetraibile 70 100
  else if operazioneInesistente then max (pct imponibile 5 100) (euro 1000)
  else 0

/-- @fonte tu_sanzioni 31 15
Purchaser of technical means with a defective document: «10 per cento del
corrispettivo», unless by the fifteenth day after the purchase he files a
document on the irregular operation with the office. -/
def acquistoMezziTecnici (corrispettivo : Euro) (giorniRegolarizzazione : Option Nat) : Euro :=
  match giorniRegolarizzazione with
  | some g => if entroGiorni g 15 then 0 else pct corrispettivo 10 100
  | none => pct corrispettivo 10 100

/-! ## Art. 32 — Esportazioni -/

/-- @fonte tu_sanzioni 32 1
Export without VAT (art. 45 c. 1 b–c TU IVA) with no transport out of the EU
in time, or intra-EU supply (art. 39 c. 1 a) where the goods do not arrive
«entro novanta giorni dalla consegna»: «50 per cento del tributo», not
applied if the tax is paid, after correcting the invoice, «nei trenta giorni
successivi». -/
def esportazioneNonAvvenuta (tributo : Euro) (giorniVersamento : Option Nat) : Euro :=
  match giorniVersamento with
  | some g => if entroGiorni g 30 then 0 else pct tributo 50 100
  | none => pct tributo 50 100

/-- @fonte tu_sanzioni 32 2
The c. 1 sanction applies to supplies to non-EU travellers (art. 51 c. 1 TU
IVA) not regularized in time. -/
def cessioneViaggiatoriNonRegolarizzata (tributo : Euro) (regolarizzata : Bool) : Euro :=
  if regolarizzata then 0 else pct tributo 50 100

/-- @fonte tu_sanzioni 32 3
Operations without VAT «in mancanza della dichiarazione d'intento» (art. 46
c. 1 b TU IVA): the supplier gets «70 per cento dell'imposta, fermo l'obbligo
del pagamento del tributo». If the letter was received but «rilasciata in
mancanza dei presupposti», the supplier did not act without it, so no c. 3
sanction falls on him, and «dell'omesso pagamento del tributo rispondono
esclusivamente» the issuers (who are themselves sanctioned under c. 6).
Returns (sanction on the supplier, who owes the tax: `true` = the issuer of
the letter). -/
def senzaDichiarazioneIntento (imposta : Euro) (dichiarazioneRicevuta
    rilasciataSenzaPresupposti : Bool) : Euro × Bool :=
  if !dichiarazioneRicevuta then (pct imposta 70 100, false)
  else (0, rilasciataSenzaPresupposti)

theorem intento_mancante :
    senzaDichiarazioneIntento (euro 1000) false false = (euro 700, false) := by decide
theorem intento_senza_presupposti :
    senzaDichiarazioneIntento (euro 1000) true true = (0, true) := by decide

/-- @fonte tu_sanzioni 32 4
C. 3 also applies to operations without the declaration of art. 48 c. 3 TU
IVA (navigation on the high seas) and to whoever issues it without the
conditions. -/
def senzaDichiarazioneAltoMare (imposta : Euro) : Euro := pct imposta 70 100

/-- @fonte tu_sanzioni 32 5
False declaration of actual high-seas navigation in the previous year
(art. 48 c. 3 TU IVA): c. 3 sanction. -/
def falsaDichiarazioneAltoMare (imposta : Euro) : Euro := pct imposta 70 100

/-- @fonte tu_sanzioni 32 6
Undue use of the plafond (art. 47 c. 1 TU IVA) or beyond the limit: c. 3
sanction; if exceeding results from the purchaser's failed export, «ridotta
alla meta'» and not applied if the tax is paid «entro trenta giorni» from the
export deadline after correcting the invoice. -/
def plafondSuperato (imposta : Euro) (perMancataEsportazione : Bool) (giorniVersamento : Option Nat) : Euro :=
  if perMancataEsportazione then
    match giorniVersamento with
    | some g => if entroGiorni g 30 then 0 else pct imposta 70 100 / 2
    | none => pct imposta 70 100 / 2
  else pct imposta 70 100

/-- @fonte tu_sanzioni 32 7
Supplier under art. 45 c. 1 d TU IVA not having checked online that the
letter of intent was filed: c. 3 sanction. -/
def mancatoRiscontroIntento (imposta : Euro) (riscontrato : Bool) : Euro :=
  if riscontrato then 0 else pct imposta 70 100

/-- @fonte tu_sanzioni 32 8
Supplier under art. 48 c. 1 TU IVA not having checked online the declaration
of art. 48 c. 3: c. 3 sanction. -/
def mancatoRiscontroAltoMare (imposta : Euro) (riscontrato : Bool) : Euro :=
  if riscontrato then 0 else pct imposta 70 100

/-- @fonte tu_sanzioni 32 9
Export invoices or customs declarations with different quantity, quality or
price: «70 per cento dell'imposta che sarebbe dovuta», on the differences;
not for quantitative differences «non superiori al 5 per cento». -/
def esportazioneDatiDiversi (impostaSulleDifferenze : Euro) (soloQuantita : Bool)
    (quantitaDichiarata quantitaReale : Int) : Euro :=
  if soloQuantita && decide ((quantitaDichiarata - quantitaReale).natAbs * 100 ≤ 5 * quantitaReale.natAbs)
  then 0 else pct impostaSulleDifferenze 70 100

end LeanLeggi.Codice.Sanzioni
