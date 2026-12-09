import LeanLeggi.Codice.Sanzioni.VocabolarioA
/-!
# TU sanzioni tributarie (D.Lgs. 173/2024), Titolo I: artt. 32-bis–37

Declarations of use of services, storage and communication duties, content
of returns, accounting, financial operators, other violations on direct taxes
and VAT, accessory sanctions.
-/
namespace LeanLeggi.Codice.Sanzioni
open LeanLeggi.Codice

/-! ## Art. 32-bis -/

/-- @fonte tu_sanzioni 32-bis 1
False declaration under art. 21 TU IVA (use of the service in the EU):
«30 per cento della differenza tra l'imposta … dovuta in base all'effettivo
utilizzo del servizio … e l'imposta indicata in fattura». -/
def dichiarazioneUtilizzoMendace (impostaEffettiva impostaInFattura : Euro) : Euro :=
  pct (max 0 (impostaEffettiva - impostaInFattura)) 30 100

/-! ## Art. 34 — Contabilita' (defined first: art. 32-ter refers to it) -/

/-- @fonte tu_sanzioni 34 1
Failure to keep or store as prescribed the accounting records, documents and
registers of direct taxes and VAT, or other tax books: «da euro 1.000 a euro
8.000». -/
def sanzioneScrittureContabili : Forbice := Forbice.euri 1000 8000

/-- @fonte tu_sanzioni 34 1-bis
Same sanction for failing to record the value of inventories (art. 34 TU
adempimenti) in the register of art. 23 as required by art. 31 c. 1. -/
def omessaAnnotazioneRimanenze (annotata : Bool) : Option Forbice :=
  if annotata then none else some sanzioneScrittureContabili

/-- @fonte tu_sanzioni 34 1-ter
Same sanction for failing to draw up the statement of art. 43 TU adempimenti
within the term of art. 1 d.P.R. 126/2003. -/
def omessoProspettoArt43 (redattoNelTermine : Bool) : Option Forbice :=
  if redattoNelTermine then none else some sanzioneScrittureContabili

/-- @fonte tu_sanzioni 34 2
Same sanction for refusing to show, declaring not to have, or withholding
from inspection during accessi the c. 1 records, or other records, even not
mandatory, «dei quali risulti con certezza l'esistenza». -/
def rifiutoEsibizione (rifiuto esistenzaCerta obbligatorio : Bool) : Option Forbice :=
  if rifiuto && (obbligatorio || esistenzaCerta) then some sanzioneScrittureContabili else none

/-- @fonte tu_sanzioni 34 3
May be reduced «fino alla meta' del minimo» for irregularities of minor
relevance not obstructing assessment; «irrogata in misura doppia» when
assessed evasion of direct taxes and VAT exceeds 50,000 euro in the year. -/
def scrittureContabiliGraduata (scarsaRilevanza ostacoloAccertamento : Bool) (evasioneAccertata : Euro) :
    Forbice :=
  let f := sanzioneScrittureContabili
  if evasioneAccertata > euro 50000 then f.scala (2, 1)
  else if scarsaRilevanza && !ostacoloAccertamento then ⟨f.min / 2, f.max⟩
  else f

/-- @fonte tu_sanzioni 34 4
Obligations breached because the thresholds of the simplified regime
(art. 93 TU IVA, art. 7 d.P.R. 542/1999) or the agricultural regime (art. 133
TU IVA) were exceeded «fino al 50 per cento»: «da euro 250 a euro 2.500».
Threshold and turnover as inputs. -/
def superamentoLimitiRegime (volumeAffari limite : Euro) : Option Forbice :=
  if volumeAffari > limite && 2 * volumeAffari ≤ 3 * limite then some (Forbice.euri 250 2500)
  else none

/-- @fonte tu_sanzioni 34 5
IRES return of audited entities not signed by the auditors: «fino al 30 per
cento del compenso contrattuale relativo all'attivita' di redazione della
relazione di revisione e, comunque, non superiore all'imposta effettivamente
accertata …, con un minimo di euro 250». -/
def mancataSottoscrizioneRevisore (compenso impostaAccertata : Euro) : Forbice :=
  ⟨euro 250, max (euro 250) (min (pct compenso 30 100) impostaAccertata)⟩

/-- @fonte tu_sanzioni 34 5-bis
Omitted country-by-country reporting (art. 200 c. 1 TU adempimenti) or
incomplete or untrue data: «da euro 10.000 a euro 50.000». -/
def rendicontazionePaesePerPaese : Forbice := Forbice.euri 10000 50000

/-! ## Art. 35 — Operatori finanziari -/

/-- @fonte tu_sanzioni 35 1
Omitted transmission of data and documents requested under art. 159 c. 2 l)
TU adempimenti, or untrue or incomplete documents: «da euro 1.500 a euro
15.000»; transmission out of time counts as omitted; «ridotta alla meta' se la
trasmissione avviene nei quindici giorni successivi». -/
def trasmissioneOperatoriFinanziari (giorniRitardo : Option Nat) (veritieraCompleta : Bool) : Option Forbice :=
  match giorniRitardo with
  | some 0 => if veritieraCompleta then none else some (Forbice.euri 1500 15000)
  | some g => if entroGiorni g 15 then some ((Forbice.euri 1500 15000).scala (1, 2))
              else some (Forbice.euri 1500 15000)
  | none => some (Forbice.euri 1500 15000)

/-- @fonte tu_sanzioni 35 2
The c. 1 sanction applies to the communication duties of art. 7 c. 6 TU
adempimenti. -/
def comunicazioniArt7c6 : Forbice := Forbice.euri 1500 15000

/-- @fonte tu_sanzioni 35 3
Operators breaching art. 22 c. 5 third period D.L. 124/2019: the c. 1 sanction
«per ogni omesso, tardivo o errato invio», without art. 13. -/
def inviiPagamentiElettronici (inviiIrregolari : Nat) : Forbice :=
  (Forbice.euri 1500 15000).scala (inviiIrregolari, 1)

/-- @fonte tu_sanzioni 35 4
The c. 1 sanction applies to breaches of requests to insurers, collection
and payment agents, financial intermediaries (also fiduciary), and Poste
italiane. -/
def richiesteIntermediari : Forbice := Forbice.euri 1500 15000

/-- @fonte tu_sanzioni 35 5
Imposed by the office of the fiscal domicile of the taxpayer to whom the
request refers. -/
def ufficioCompetenteArt35 (domicilioFiscaleContribuente : Nat) : Nat := domicilioFiscaleContribuente

/-! ## Art. 35-bis -/

/-- @fonte tu_sanzioni 35-bis 1
The art. 35 sanction applies to breaches of tax due-diligence or
communication duties of artt. 232–236 TU adempimenti (CRS/FATCA). -/
def adeguataVerificaFiscale : Forbice := Forbice.euri 1500 15000

/-! ## Art. 32-ter -/

/-- @fonte tu_sanzioni 32-ter 1
Breach of the storage duties of art. 103 TU IVA: the art. 34 c. 1 sanctions. -/
def conservazioneArt103 : Forbice := sanzioneScrittureContabili

/-- @fonte tu_sanzioni 32-ter 2
Breach of the communication duties of art. 104 TU IVA: the art. 35 c. 1
sanction. -/
def comunicazioneArt104 : Forbice := Forbice.euri 1500 15000

/-! ## Art. 33 — Contenuto e documentazione delle dichiarazioni -/

/-- @fonte tu_sanzioni 33 1
Outside artt. 27, 28, 30, a return not on the approved form, or omitting or
misstating data identifying the taxpayer or representative, data for the
tax or other elements for controls; also returns of artt. 156 c. 2, 149 c. 6,
151 c. 10 TU IVA: «da euro 250 a euro 2.000»; the maximum when the studi di
settore form is not filed even after a specific invitation. -/
def contenutoDichiarazione (omessoModelloStudiDopoInvito : Bool) : Forbice :=
  if omessoModelloStudiDopoInvito then Forbice.fissa (euro 2000) else Forbice.euri 250 2000

/-- @fonte tu_sanzioni 33 2
The c. 1 sanction for missing or incomplete deeds and documents whose
storage or exhibition is prescribed. -/
def documentiMancanti : Forbice := Forbice.euri 250 2000

/-- @fonte tu_sanzioni 33 3
Omissions concerning the elements of art. 4 d.P.R. 322/1998 (withholding
agents' returns): «da euro 500 a euro 4.000». -/
def elementiDichiarazioneSostituti : Forbice := Forbice.euri 500 4000

/-- «10 per cento … con un minimo di `lo` e un massimo di `hi`». -/
def diecipercentoTra (base : Euro) (lo hi : Int) : Euro :=
  min (euro hi) (max (euro lo) (pct base 10 100))

/-- @fonte tu_sanzioni 33 4
Expenses and negative items of art. 119 c. 12 TU redditi not shown: «10 per
cento dell'importo complessivo …, con un minimo di euro 500 e un massimo di
euro 30.000». -/
def speseParadisiNonIndicate (importo : Euro) : Euro := diecipercentoTra importo 500 30000

theorem spese_paradisi_min : speseParadisiNonIndicate (euro 1000) = euro 500 := by decide

/-- @fonte tu_sanzioni 33 5
Dividends and capital gains from entities in privileged-tax states not
shown: «10 per cento …, con un minimo di 1.000 euro e un massimo di 30.000
euro». -/
def dividendiParadisiNonIndicati (importo : Euro) : Euro := diecipercentoTra importo 1000 30000

/-- @fonte tu_sanzioni 33 6
CFC notice of art. 186 c. 14 TU redditi omitted: «10 per cento del reddito
conseguito dal soggetto estero … imputabile … in proporzione alla
partecipazione», min 1,000 and max 30,000 euro; the minimum also when the
CFC's income is negative. -/
def segnalazioneCFC (redditoEstero : Euro) (quota : Frazione) : Euro :=
  if redditoEstero ≤ 0 then euro 1000 else diecipercentoTra (frazione redditoEstero quota) 1000 30000

/-- @fonte tu_sanzioni 33 7
Notices of artt. 122 c. 6, 132 c. 7, 139 c. 5 TU redditi, art. 30 c. 4-quater
L. 724/1994 and art. 1 c. 8 D.L. 201/2011 omitted: «da euro 1.500 a euro
15.000». -/
def segnalazioniSocietaComodo : Forbice := Forbice.euri 1500 15000

/-- @fonte tu_sanzioni 33 7-bis
Values of assets and liabilities of art. 192 TU redditi not reported: the c. 4
sanction (10 %, min 500, max 30,000 euro). -/
def segnalazioneArt192 (importo : Euro) : Euro := speseParadisiNonIndicate importo

/-- @fonte tu_sanzioni 33 7-ter
Transfer of IRES surplus of the tax group (art. 131 TU redditi) without the
transferee's details and amount: the c. 1 sanction. -/
def cessioneEccedenzaConsolidato (estremiIndicati : Bool) : Option Forbice :=
  if estremiIndicati then none else some (Forbice.euri 250 2000)

/-! ## Art. 36 — Altre violazioni imposte dirette e IVA -/

/-- @fonte tu_sanzioni 36 1 a
«omissione di ogni comunicazione prescritta dalla legge tributaria … o invio di
tali comunicazioni con dati incompleti o non veritieri»: 250–2,000 euro. -/
def omessaComunicazione : Forbice := Forbice.euri 250 2000

/-- @fonte tu_sanzioni 36 1 b
«mancata restituzione dei questionari … o loro restituzione con risposte
incomplete o non veritiere»: 250–2,000 euro. -/
def questionariNonRestituiti : Forbice := Forbice.euri 250 2000

/-- @fonte tu_sanzioni 36 1 c
«inottemperanza all'invito a comparire e a qualsiasi altra richiesta fatta
dagli uffici o dalla Guardia di finanza»: 250–2,000 euro. -/
def inottemperanzaInvito : Forbice := Forbice.euri 250 2000

/-- @fonte tu_sanzioni 36 2
The c. 1 sanction, unless a more serious infringement, for offsetting items
against the civil code or failing to show them in the statement of artt. 54
and 56 TU adempimenti. -/
def compensoPartite (infrazionePiuGrave : Bool) : Option Forbice :=
  if infrazionePiuGrave then none else some (Forbice.euri 250 2000)

/-- Per-document sanction with a cap per period, halved if fixed within 15
days (art. 36 cc. 3 and 5). -/
def perDocumentoConTetto (documenti : Nat) (unitario tetto : Euro) (entro15 : Bool) : Euro :=
  if entro15 then min (unitario * documenti / 2) (tetto / 2) else min (unitario * documenti) tetto

/-- @fonte tu_sanzioni 36 3
Invoice data (art. 21 D.L. 78/2010) omitted or wrong: «euro 2 per ciascuna
fattura, comunque entro il limite massimo di euro 1.000 per ciascun
trimestre», halved (cap 500) if transmitted or corrected within fifteen
days; art. 13 does not apply. -/
def datiFatture (fattureTrimestre : Nat) (entro15 : Bool) : Euro :=
  perDocumentoConTetto fattureTrimestre (euro 2) (euro 1000) entro15

theorem dati_fatture_tetto : datiFatture 1000 false = euro 1000 := by decide

/-- @fonte tu_sanzioni 36 4
Periodic VAT liquidation data (art. 51 TU adempimenti) omitted, incomplete or
untrue: «da euro 500 a euro 2.000», halved if sent or corrected within
fifteen days. -/
def comunicazioneLiquidazioni (entro15 : Bool) : Forbice :=
  if entro15 then (Forbice.euri 500 2000).scala (1, 2) else Forbice.euri 500 2000

/-- @fonte tu_sanzioni 36 4-bis
Outside c. 1 a)–b), questionnaires or summons under art. 2 c. 4 D.Lgs.
68/2001 not complied with: «da 258 euro a 2065 euro». -/
def questionariGdF : Forbice := Forbice.euri 258 2065

/-- @fonte tu_sanzioni 36 5
Cross-border operations data (art. 77 c. 4 TU IVA): 2 euro per invoice, cap
1,000 per quarter (halved, cap 500, within fifteen days); for operations
«a partire dal 1° luglio 2022» cap 400 per month (halved, cap 200); art. 13
does not apply. -/
def datiTransfrontalieri (fatture : Nat) (dal1luglio2022 entro15 : Bool) : Euro :=
  if dal1luglio2022 then perDocumentoConTetto fatture (euro 2) (euro 400) entro15
  else perDocumentoConTetto fatture (euro 2) (euro 1000) entro15

/-- @fonte tu_sanzioni 36 6
Daily takings (art. 82 cc. 1–4 TU IVA) transmitted late, not at all or with
wrong data, without effect on the liquidation: «euro 100 per ciascuna
trasmissione, comunque entro il limite massimo di euro 1.000 per ciascun
trimestre»; art. 13 does not apply. Also for electronic payments data (art. 2
c. 3 D.Lgs. 127/2015) unless the discrepancy between operations paid
electronically and payments accepted is «non superiore al 5 per cento». -/
def trasmissioneCorrispettivi (trasmissioniTrimestre : Nat) (incisoLiquidazione : Bool) : Option Euro :=
  if incisoLiquidazione then none else some (min (euro 100 * trasmissioniTrimestre) (euro 1000))

/-- @fonte tu_sanzioni 36 6
Electronic payments: no sanction when the discrepancy is within 5 %. -/
def discrepanzaPagamentiTollerata (operazioniElettroniche pagamentiAccettati : Nat) : Bool :=
  decide (((operazioniElettroniche : Int) - pagamentiAccettati).natAbs * 100 ≤ 5 * pagamentiAccettati)

/-- @fonte tu_sanzioni 36 7
Intra-EU lists (art. 101 c. 6 TU IVA) omitted or defective: «da euro 500 a
euro 1.000 per ciascuno di essi», halved if filed within thirty days of the
request; no sanction if the data are integrated or corrected, also after
request. -/
def elenchiIntrastat (elenchi : Nat) (giorniDallaRichiesta : Option Nat) (integrati : Bool) : Forbice :=
  if integrati then Forbice.fissa 0
  else
    let f := (Forbice.euri 500 1000).scala (elenchi, 1)
    match giorniDallaRichiesta with
    | some g => if entroGiorni g 30 then f.scala (1, 2) else f
    | none => f

/-- @fonte tu_sanzioni 36 8
Losses above 50,000 euro (art. 110 c. 4 TU redditi) or above 5 million on
financial fixed assets (art. 52 TU versamenti) not communicated: «10 per
cento delle minusvalenze …, con un minimo di 500 euro e un massimo di 30.000
euro». -/
def comunicazioneMinusvalenze (minusvalenze : Euro) : Euro := diecipercentoTra minusvalenze 500 30000

/-- @fonte tu_sanzioni 36 9
Cash registers (art. 1 L. 18/1983) or the instruments of art. 82 c. 6 TU IVA
not installed, or the electronic-payment POS not connected: «da euro 1.000 a
euro 4.000». -/
def omessaInstallazione : Forbice := Forbice.euri 1000 4000

/-- @fonte tu_sanzioni 36 10
Unless a crime, tampering with art. 82 c. 6 TU IVA instruments, using or
letting others use them: «da euro 3.000 a euro 12.000»; for cash registers of
L. 18/1983, or forging prescribed forms and registers: «da euro 1.032 a euro
7.746». -/
def manomissione (misuratoreL18OStampati reato : Bool) : Option Forbice :=
  if reato then none
  else if misuratoreL18OStampati then some (Forbice.euri 1032 7746)
  else some (Forbice.euri 3000 12000)

/-- @fonte tu_sanzioni 36 11
Breach of art. 154 c. 3 TU IVA: «da euro 250 a euro 2.000». -/
def violazioneArt154c3 : Forbice := Forbice.euri 250 2000

/-- @fonte tu_sanzioni 36 12
Group VAT guarantee (art. 116 TU IVA) filed «con un ritardo non superiore a
novanta giorni»: «da euro 1.000 a euro 4.000» (beyond, art. 38 c. 9). -/
def garanziaGruppoTardiva (giorniRitardo : Nat) : Option Forbice :=
  if giorniRitardo > 0 && entroGiorni giorniRitardo 90 then some (Forbice.euri 1000 4000) else none

/-- @fonte tu_sanzioni 36 13
Missing ruling request (art. 11 c. 1 d L. 212/2000): the art. 33 c. 7
sanction, «raddoppiata» if the administration rejects the disapplication of
rules on deductions, credits or other positions. -/
def interpelloNonPresentato (disconosciuta : Bool) : Forbice :=
  if disconosciuta then segnalazioniSocietaComodo.scala (2, 1) else segnalazioniSocietaComodo

/-- @fonte tu_sanzioni 36 14
Recipient of a VAT-number closure order (art. 68 cc. 19–20 TU IVA): «euro
3.000», imposed with the closure order; art. 13 does not apply. -/
def cessazionePartitaIva : Euro := euro 3000

/-- @fonte tu_sanzioni 36 15
Fiscal representative (art. 64 c. 3 TU IVA) breaching art. 35 c. 7-quater
third period d.P.R. 633/1972: «da euro 3.000 a euro 50.000», art. 13 not
applicable. The text of c. 15 also embeds a «15-bis»: breach of art. 40 c. 4
TU versamenti carries the c. 1 sanctions (250–2,000 euro). -/
def rappresentanteFiscale : Forbice := Forbice.euri 3000 50000

/-- @fonte tu_sanzioni 36 15
The embedded «15-bis»: art. 40 c. 4 TU versamenti, c. 1 sanctions. -/
def violazioneArt40c4TUVersamenti : Forbice := Forbice.euri 250 2000

/-! ## Art. 37 — Sanzioni accessorie imposte dirette e IVA -/

/-- A span of time for accessory sanctions. -/
inductive Durata
  | giorni (n : Nat)
  | mesi (n : Nat)
  deriving DecidableEq, Repr

/-- A range of duration. -/
structure Periodo where
  da : Durata
  a : Durata
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 37 1
Sanction above 50,000 euro: an accessory sanction of title I «per un periodo
da tre a sei mesi»; up to twelve months above 100,000 euro. -/
def accessoriaPerImporto (sanzione : Euro) (sogliaBase : Euro := euro 50000)
    (sogliaAlta : Euro := euro 100000) : Option Periodo :=
  if sanzione > sogliaAlta then some ⟨.mesi 3, .mesi 12⟩
  else if sanzione > sogliaBase then some ⟨.mesi 3, .mesi 6⟩
  else none

/-- @fonte tu_sanzioni 37 2
Against recidivists (art. 7 c. 3) the thresholds of c. 1 «sono ridotte alla
meta'». -/
def accessoriaRecidivo (sanzione : Euro) (recidivo : Bool) : Option Periodo :=
  if recidivo then accessoriaPerImporto sanzione (euro 25000) (euro 50000)
  else accessoriaPerImporto sanzione

/-- @fonte tu_sanzioni 37 3
Four violations of the receipt duty contested (art. 18) within five years on
different days: suspension of licence or activity «da tre giorni ad un
mese»; «da un mese a sei mesi» if the takings contested exceed 50,000 euro;
immediately executable; also for memorization or transmission violations
(art. 2 D.Lgs. 127/2015), electronic payments with a discrepancy up to 5 %
excepted. -/
def sospensioneScontrini (violazioniInCinqueAnni : Nat) (corrispettiviContestati : Euro) : Option Periodo :=
  if violazioniInCinqueAnni ≥ 4 then
    if corrispettiviContestati > euro 50000 then some ⟨.mesi 1, .mesi 6⟩
    else some ⟨.giorni 3, .mesi 1⟩
  else none

/-- @fonte tu_sanzioni 37 4
Ordered by the regional directorate of the fiscal domicile; notified, on pain
of forfeiture, «entro sei mesi da quando e' stata contestata la quarta
violazione». -/
def sospensioneTempestiva (mesiDallaQuartaContestazione : Nat) : Bool :=
  decide (mesiDallaQuartaContestazione ≤ 6)

/-- Bodies executing and verifying the suspension. -/
inductive OrganoEsecuzione
  | agenziaEntrate | guardiaDiFinanza
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 37 5
Execution and verification by the Agenzia delle entrate or the Guardia di
finanza (art. 161 c. 13 TU adempimenti). -/
def organiEsecuzioneSospensione : List OrganoEsecuzione := [.agenziaEntrate, .guardiaDiFinanza]

/-- @fonte tu_sanzioni 37 6
Execution «assicurata con il sigillo dell'organo procedente e con le
sottoscrizioni del personale incaricato». -/
def esecuzioneRegolare (sigillo sottoscrizioni : Bool) : Bool := sigillo && sottoscrizioni

/-- @fonte tu_sanzioni 37 7
Also against public telecom operators and retailers of technical means
(art. 139 c. 1 c TU IVA) with «tre distinte violazioni» of the regularization
duty of art. 31 c. 15 «nel corso di dodici mesi». -/
def sospensioneMezziTecnici (violazioniInDodiciMesi : Nat) : Option Periodo :=
  if violazioniInDodiciMesi ≥ 3 then some ⟨.giorni 3, .mesi 1⟩ else none

/-- @fonte tu_sanzioni 37 8
Professionals in registers: four violations of the takings-document duty in
five years on different days: suspension from the register «da tre giorni a
un mese»; on recidivism «da quindici giorni a sei mesi»; immediately
executable; communicated to the order for publication; cc. 4–5 apply. -/
def sospensioneAlbo (violazioniInCinqueAnni : Nat) (recidiva : Bool) : Option Periodo :=
  if violazioniInCinqueAnni ≥ 4 then
    if recidiva then some ⟨.giorni 15, .mesi 6⟩ else some ⟨.giorni 3, .mesi 1⟩
  else none

/-- @fonte tu_sanzioni 37 9
Violations in an associated professional practice: the suspension is
ordered «nei confronti di tutti gli associati». -/
def destinatariSospensione (autore : Nat) (associati : List Nat) (formaAssociata : Bool) : List Nat :=
  if formaAssociata then associati else [autore]

/-- @fonte tu_sanzioni 37 10
Cash registers not installed: suspension of licence «da quindici giorni a due
mesi»; on recidivism «da due a sei mesi»; also for art. 82 c. 6 TU IVA
instruments not installed or tampered with and for a POS not connected. -/
def sospensioneMisuratori (recidiva : Bool) : Periodo :=
  if recidiva then ⟨.mesi 2, .mesi 6⟩ else ⟨.giorni 15, .mesi 2⟩

end LeanLeggi.Codice.Sanzioni
