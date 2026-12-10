import LeanLeggi.Codice.Sanzioni.VocabolarioA
/-!
# TU sanzioni tributarie (D.Lgs. 173/2024): artt. 58–69

Entertainment tax, RAI licence fee, government concession fees, tax
register and fiscal code, transport documents, cross-border transfers,
telematic transmission, intermediaries.
-/
namespace LeanLeggi.Codice.Sanzioni
open LeanLeggi.Codice

/-! ## Art. 58 — Intrattenimenti: fatturazione, dichiarazione, titoli d'accesso -/

/-- @fonte tu_sanzioni 58 1
Operations of art. 1 c. 1 d.P.R. 544/1999 not invoiced or recorded, or lower
tax indicated: «60 per cento dell'imposta …, con un minimo di euro 300»; «da
euro 250 a euro 2.000» when the liquidation was not affected. -/
def fatturazioneIntrattenimenti (imposta : Euro) (incisoLiquidazione : Bool) : Forbice :=
  if incisoLiquidazione then Forbice.fissa (percentualeConMinimo imposta 60 (euro 300))
  else Forbice.euri 250 2000

/-- @fonte tu_sanzioni 58 2
Return of artt. 2–3 d.P.R. 544/1999 omitted or understated: «90 per cento
dell'imposta o della maggiore imposta dovuta, con un minimo di euro 250»; if
filed with a delay «non superiore a trenta giorni»: «45 per cento …, con un
minimo di 150 euro». -/
def dichiarazioneIntrattenimenti (imposta : Euro) (giorniRitardo : Option Nat) : Euro :=
  match giorniRitardo with
  | some g => if entroGiorni g 30 then percentualeConMinimo imposta 45 (euro 150)
              else percentualeConMinimo imposta 90 (euro 250)
  | none => percentualeConMinimo imposta 90 (euro 250)

/-- @fonte tu_sanzioni 58 3
Access tickets or takings certificates not issued or understated, or entries
omitted when cash registers fail: «60 per cento dell'imposta corrispondente
all'importo non documentato con un minimo di euro 300». -/
def titoliAccesso (imposta : Euro) : Euro := percentualeConMinimo imposta 60 (euro 300)

/-! ## Art. 59 — Altre violazioni -/

/-- @fonte tu_sanzioni 59 1
«Si applica la sanzione da euro 250 a euro 1.000» for the violations a)–h). -/
def sanzioneArt59 : Forbice := Forbice.euri 250 1000

/-- Violations of art. 59 c. 1. -/
inductive ViolazioneArt59
  /-- @fonte tu_sanzioni 59 1 a
  «l'irregolare certificazione dei corrispettivi». -/
  | certificazioneIrregolare
  /-- @fonte tu_sanzioni 59 1 b
  «la mancata o irregolare tenuta o conservazione dei registri e dei
  documenti obbligatori». -/
  | registri
  /-- @fonte tu_sanzioni 59 1 c
  «l'omessa comunicazione degli intermediari incaricati della vendita dei
  titoli di accesso». -/
  | intermediariVendita
  /-- @fonte tu_sanzioni 59 1 d
  «la mancata emissione del documento riepilogativo degli incassi». -/
  | riepilogoIncassi
  /-- @fonte tu_sanzioni 59 1 e
  «l'omessa o infedele dichiarazione di effettuazione di attivita'». -/
  | dichiarazioneAttivita
  /-- @fonte tu_sanzioni 59 1 f
  «la mancata o irregolare compilazione delle distinte di contabilizzazione
  dei proventi delle case da gioco». -/
  | caseDaGioco
  /-- @fonte tu_sanzioni 59 1 g
  «l'omessa o infedele fornitura dei dati di cui all'articolo 142, comma 4»
  TU IVA. -/
  | datiArt142
  /-- @fonte tu_sanzioni 59 1 h
  «l'omessa o infedele comunicazione del numero e degli importi degli
  abbonamenti». -/
  | abbonamenti
  deriving DecidableEq, Repr

/-- Every art. 59 violation carries 250–1,000 euro. -/
def sanzioneViolazioneArt59 (_v : ViolazioneArt59) : Forbice := sanzioneArt59

/-! ## Art. 60 — Misuratori fiscali e biglietterie -/

/-- @fonte tu_sanzioni 60 1
Cash registers or automated ticketing not installed: «da euro 2.000 a euro
4.000». -/
def misuratoriNonInstallati : Forbice := Forbice.euri 2000 4000

/-- @fonte tu_sanzioni 60 2
Maintenance not requested in time: «da euro 250 a euro 2.000». -/
def manutenzioneMisuratori : Forbice := Forbice.euri 250 2000

/-! ## Art. 61 — Canone di abbonamento -/

/-- @fonte tu_sanzioni 61 1
Holding receivers without paying the licence fee as prescribed: the evaded
fee plus «sanzione pecuniaria da euro 103 a euro 516». Returns (fee, range). -/
def canoneEvaso (tributoEvaso : Euro) : Euro × Forbice := (tributoEvaso, Forbice.euri 103 516)

/-- @fonte tu_sanzioni 61 1-bis
Listening in public places without the special fee of art. 58 TU tributi
minori: the c. 1 sanctions, even if the private fee (art. 52) was paid. -/
def audizioniPubbliche (canoneSpecialeConcordato : Bool) : Option Forbice :=
  if canoneSpecialeConcordato then none else some (Forbice.euri 103 516)

/-- @fonte tu_sanzioni 61 1-ter
Abuse of the art. 54-ter relief: in addition to fee and default interest,
«tra euro 500 ed euro 2.000 per ciascuna annualita' evasa». -/
def abusoAgevolazioneCanone (annualitaEvase : Nat) : Forbice :=
  (Forbice.euri 500 2000).scala (annualitaEvase, 1)

/-! ## Art. 62 — Pagamento tardivo dell'abbonamento -/

/-- @fonte tu_sanzioni 62 1
Paid after the art. 52 c. 5 terms but before the violation is ascertained:
instead of art. 61, «un sesto dell'ammontare della semestralita'». -/
def pagamentoTardivoCanone (semestralita : Euro) : Euro := frazione semestralita (1, 6)

/-- @fonte tu_sanzioni 62 2
«ridotta a un dodicesimo della semestralita'» if paid before ascertainment
and «non oltre un mese dalla scadenza». -/
def pagamentoTardivoEntroMese (semestralita : Euro) (entroUnMese : Bool) : Euro :=
  if entroUnMese then frazione semestralita (1, 12) else pagamentoTardivoCanone semestralita

/-- @fonte tu_sanzioni 62 3
Quarterly instalments paid late but before ascertainment: «un dodicesimo
della semestralita'». -/
def rataTrimestraleTardiva (semestralita : Euro) : Euro := frazione semestralita (1, 12)

/-- Payment schedules of the licence fee. -/
inductive FormaPagamento
  | semestrale | trimestrale | annuale
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 62 4
A subscriber who by 31 January or 31 July has not paid for the half-year or
quarter «si presume abbia scelto la forma di pagamento semestrale». -/
def formaPresunta (pagatoEntroScadenza : Bool) (scelta : FormaPagamento) : FormaPagamento :=
  if pagatoEntroScadenza then scelta else .semestrale

/-! ## Art. 62-bis -/

/-- @fonte tu_sanzioni 62-bis 1
Communication and payment duties for fees of art. 61 c. 1 TU tributi minori:
respectively the sanctions of art. 30 c. 1 (120 %, min 250 euro) and art. 38
c. 1. -/
def canoniArt61TUMinori (dovuto : Euro) (violaComunicazione : Bool) : Euro :=
  if violaComunicazione then percentualeConMinimo dovuto 120 (euro 250) else sanzioneArt38c1 dovuto

/-! ## Art. 62-ter -/

/-- @fonte tu_sanzioni 62-ter 1
Fees of art. 2 c. 1 tariff (allegato 4) TU tributi minori not paid: «da euro
154,94 a euro 929,62 e, in caso di nuova violazione, da euro 258,23 a euro
1.549,37». -/
def tasseArt2Tariffa (nuovaViolazione : Bool) : Forbice :=
  if nuovaViolazione then ⟨25823, 154937⟩ else ⟨15494, 92962⟩

/-! ## Art. 62-quater -/

/-- @fonte tu_sanzioni 62-quater 1
Annual fee of art. 9 c. 1 b tariff paid late «entro il semestre»: «euro
361,52». -/
def tassaAnnualeTardiva (entroSemestre : Bool) : Option Euro :=
  if entroSemestre then some 36152 else none

/-! ## Art. 63 — Anagrafe tributaria e codice fiscale -/

/-- @fonte tu_sanzioni 63 1
«E' punito con la sanzione amministrativa da euro 103 a euro 2.065 chi»
commits one of a)–f). -/
def sanzioneCodiceFiscale : Forbice := Forbice.euri 103 2065

/-- Violations of art. 63 c. 1. -/
inductive ViolazioneCodiceFiscale
  /-- @fonte tu_sanzioni 63 1 a
  «non richiede entro i termini prescritti ovvero … richiede piu' volte
  l'attribuzione del numero del codice fiscale». -/
  | richiesta
  /-- @fonte tu_sanzioni 63 1 b
  «omette di indicare o indica in maniera inesatta il proprio numero di
  codice fiscale ovvero indica quello provvisorio …». -/
  | indicazione
  /-- @fonte tu_sanzioni 63 1 c
  «non comunica a terzi ovvero comunica in maniera inesatta il proprio
  numero di codice fiscale e i dati catastali». -/
  | comunicazioneATerzi
  /-- @fonte tu_sanzioni 63 1 d
  «omette di indicare il numero di codice fiscale comunicato da altri
  soggetti». -/
  | codiceAltrui
  /-- @fonte tu_sanzioni 63 1 e
  «non ottempera in qualita' di pubblico ufficiale» to art. 12 TU
  adempimenti. -/
  | pubblicoUfficiale
  /-- @fonte tu_sanzioni 63 1 f
  «non restituisce nel termine prescritto i questionari» of art. 8 TU
  adempimenti. -/
  | questionari
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 63 2
Communications of art. 7 TU adempimenti omitted: «da euro 206 a euro 5.164»;
«ridotta alla meta'» if incomplete or inexact. -/
def comunicazioniArt7 (soloIncompleteOInesatte : Bool) : Forbice :=
  if soloIncompleteOInesatte then (Forbice.euri 206 5164).scala (1, 2) else Forbice.euri 206 5164

/-! ## Art. 64 — Applicazione della sanzione -/

/-- Bodies imposing the art. 63 sanctions. -/
inductive OrganoArt64
  | ufficioAgenziaEntrate | conservatoriaRegistriImmobiliari
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 64 1
Imposed by the Agenzia offices or the land-registry offices, under the
procedure of title I (art. 18 ff.). -/
def organiArt64 : List OrganoArt64 := [.ufficioAgenziaEntrate, .conservatoriaRegistriImmobiliari]

/-! ## Art. 65 — Documento di accompagnamento dei beni viaggianti -/

/-- @fonte tu_sanzioni 65 1
Sender not filling in the documents of artt. 1–4 d.P.R. 627/1978, or
indicating different goods or quantities, or preventing identification of the
parties, or anyone using them to evade: «da euro 2.065 a euro 6.197». -/
def documentoMittente : Forbice := Forbice.euri 2065 6197

/-- Other defects of the transport documents (art. 65 c. 2). -/
inductive DifettoTrasporto
  /-- other indications missing or inexact: on the person bound to note them -/
  | altreIndicazioni
  /-- carrier not signing, or signing an incomplete document (art. 1 c. 3) -/
  | vettore
  /-- driver unable to show the documents, or document not signed -/
  | conducente
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 65 2
Other indications missing: «da euro 1.032 a euro 3.098»; carrier: «da euro
154 a euro 309»; driver unable to show the documents or document unsigned:
«da euro 51 a euro 185». -/
def difettoTrasporto : DifettoTrasporto → Forbice
  | .altreIndicazioni => Forbice.euri 1032 3098
  | .vettore => Forbice.euri 154 309
  | .conducente => Forbice.euri 51 185

/-- @fonte tu_sanzioni 65 3
«Ogni violazione diversa da quelle previste nei commi 1 e 2 e' punita con la
sanzione da euro 1.032 a euro 3.098.» -/
def altraViolazioneTrasporto : Forbice := Forbice.euri 1032 3098

/-- @fonte tu_sanzioni 65 4
Payment of «un sesto» of the maximum within fifteen days, or «un terzo» from
the sixteenth to the sixtieth day after delivery or notice of the report,
extinguishes the obligation. -/
def oblazioneTrasporto (f : Forbice) (giorni : Nat) : Option Euro :=
  if giorni ≤ 15 then some (frazione f.max (1, 6))
  else if giorni ≤ 60 then some (frazione f.max (1, 3))
  else none

theorem oblazione_15 : oblazioneTrasporto (Forbice.euri 51 185) 10 = some (frazione (euro 185) (1, 6)) := by decide

/-! ## Art. 66 — Recidiva e sanzioni accessorie -/

/-- Accessory measures of art. 66. -/
inductive MisuraArt66
  /-- assessment under TU adempimenti parte II titolo I and global control -/
  | accertamentoEControlloGlobale
  /-- withdrawal of the registration document of the vehicles, months -/
  | ritiroCartaCircolazione (minMesi maxMesi : Nat)
  /-- driving-licence suspension: days to months -/
  | sospensionePatente (minGiorni maxMesi : Nat)
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 66 1
Persons of art. 1 c. 2 a) and c) d.P.R. 627/1978 committing three art. 65
violations in three years are subject to assessment and to the global
control of all taxes. -/
def recidivaSoggetti (violazioniTriennio : Nat) : Option MisuraArt66 :=
  if violazioniTriennio ≥ 3 then some .accertamentoEControlloGlobale else none

/-- @fonte tu_sanzioni 66 2
The carrier with three violations in three years: withdrawal of the vehicle
registration «per un periodo non inferiore a un mese ne' superiore a cinque
mesi», ordered by the motor-vehicle office on the Agenzia's proposal. -/
def recidivaVettore (violazioniTriennio : Nat) : Option MisuraArt66 :=
  if violazioniTriennio ≥ 3 then some (.ritiroCartaCircolazione 1 5) else none

/-- @fonte tu_sanzioni 66 3
Outside c. 2, the driver punished three times in three years: licence
suspension «non inferiore a quindici giorni ne' superiore a tre mesi»,
ordered by the prefect. -/
def recidivaConducente (violazioniTriennio : Nat) (casoC2 : Bool) : Option MisuraArt66 :=
  if !casoC2 && violazioniTriennio ≥ 3 then some (.sospensionePatente 15 3) else none

/-- @fonte tu_sanzioni 66 4
Violations settled under art. 65 c. 4 also count. -/
def violazioniComputabili (punite oblate : Nat) : Nat := punite + oblate

/-! ## Art. 67 — Trasferimenti da e per l'estero -/

/-- @fonte tu_sanzioni 67 1
Transmission duties of art. 1 D.L. 167/1990 breached: «dal 10 al 25 per cento
dell'importo dell'operazione non segnalata». -/
def operazioneNonSegnalata (importo : Euro) : Forbice :=
  Forbice.proporzionale importo (10, 100) (25, 100)

/-- @fonte tu_sanzioni 67 2
Foreign assets not declared (art. 58 c. 1 TU adempimenti, RW): «dal 3 al 15
per cento»; in black-list states (DM 4.5.1999 and 21.11.2001) «dal 6 al 30
per cento»; declaration filed «entro novanta giorni dal termine»: «euro
258». -/
def monitoraggioFiscale (nonDichiarato : Euro) (paradisoFiscale : Bool) (giorniRitardo : Option Nat) :
    Forbice :=
  match giorniRitardo with
  | some g => if entroGiorni g 90 then Forbice.fissa (euro 258) else base
  | none => base
where
  base := if paradisoFiscale then Forbice.proporzionale nonDichiarato (6, 100) (30, 100)
          else Forbice.proporzionale nonDichiarato (3, 100) (15, 100)

/-! ## Art. 68 — Trasmissione telematica -/

/-- @fonte tu_sanzioni 68 1
Late or omitted transmission of returns by the intermediaries of art. 3 c. 3
d.P.R. 322/1998: «da euro 516 a euro 5.165». -/
def trasmissioneTelematica : Forbice := Forbice.euri 516 5165

/-- @fonte tu_sanzioni 68 2
The same for the persons of art. 15 DM 31 July 1998 who undertook to transmit
returns and deeds. -/
def trasmissioneImpegno (impegnoAssunto tardivaOOmessa : Bool) : Option Forbice :=
  if impegnoAssunto && tardivaOOmessa then some trasmissioneTelematica else none

/-! ## Art. 69 — Intermediari -/

/-- Outcome for a CAF or professional issuing an unfaithful visto. -/
structure EsitoVisto where
  sanzione : Forbice
  /-- sum of 30 % of the higher tax for the 730 case -/
  somma : Euro
  deriving Repr, DecidableEq

/-- @fonte tu_sanzioni 69 1 a
Unless a crime: unfaithful visto di conformita' or asseverazione (art. 81 TU
adempimenti): «da euro 258 ad euro 2.582»; for the 730 return (art. 13 DM
164/1999) instead the CAF or professional pays «una somma pari al 30 per
cento della maggiore imposta riscontrata», unless induced by the taxpayer's
wilful or grossly negligent conduct; reduced per art. 14 if a rectifying
return or communication is sent before the contestation; «punibile» only
when it emerges «in caso di liquidazione … e in caso di controllo» (artt. 243,
245 ff., 283 ff. TU adempimenti: `emersaInLiquidazioneOControllo`) and «a
condizione che non trovi applicazione l'articolo 123, comma 1» TU versamenti;
not increased under art. 7 c. 3. -/
def vistoInfedele (dichiarazione730 indottoDalContribuente : Bool) (maggiorImposta : Euro)
    (art123Applicabile reato : Bool) (emersaInLiquidazioneOControllo : Bool := true) :
    Option EsitoVisto :=
  if reato || art123Applicabile || !emersaInLiquidazioneOControllo then none
  else if dichiarazione730 then
    if indottoDalContribuente then none else some ⟨Forbice.fissa 0, pct maggiorImposta 30 100⟩
  else some ⟨Forbice.euri 258 2582, 0⟩

/-- Status of the power to issue vistos (art. 69 c. 1 a). -/
inductive StatoFacolta
  | attiva
  /-- suspension in years -/
  | sospesa (minAnni maxAnni : Nat)
  | inibita
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 69 1 a
«In caso di ripetute violazioni, ovvero di violazioni particolarmente gravi»
(failure to pay the sanction is particularly grave): suspension «da uno a tre
anni»; repeated violations after the suspension: «inibizione». -/
def facoltaVisto (ripetuteOGravi mancatoPagamento giaSospeso ripetuteDopoSospensione : Bool) : StatoFacolta :=
  if giaSospeso && ripetuteDopoSospensione then .inibita
  else if ripetuteOGravi || mancatoPagamento then .sospesa 1 3
  else .attiva

/-- @fonte tu_sanzioni 69 1 b
Unfaithful tax certification (art. 82 TU adempimenti): «da euro 516 ad euro
5.165»; three violations in two years: suspension one to three years;
further or particularly serious ones (including non-payment): inhibition. -/
def certificazioneTributariaInfedele (violazioniBiennio : Nat) (ulterioriOGravi : Bool) :
    Forbice × StatoFacolta :=
  (Forbice.euri 516 5165,
   if ulterioriOGravi then .inibita else if violazioniBiennio ≥ 3 then .sospesa 1 3 else .attiva)

/-- @fonte tu_sanzioni 69 2
Title I applies as far as compatible; the CAF for which the offender worked
«e' obbligato solidalmente» for the sanction and the c. 1 sums. -/
def obbligoSolidaleCAF (sanzione somme : Euro) (operavaPerCAF : Bool) : Euro :=
  if operavaPerCAF then sanzione + somme else 0

/-- @fonte tu_sanzioni 69 3
Contested and imposed by the regional directorate of the offender's fiscal
domicile; one contestation act «per ciascun anno solare», amendable until the
forfeiture terms; measures sent to the professional orders. Violations are
grouped by calendar year. -/
def attoUnicoPerAnno (anniViolazioni : List Nat) : List Nat := anniViolazioni.eraseDups

/-- @fonte tu_sanzioni 69 4
Withholding agents breaching art. 83 cc. 2 and 5 TU adempimenti: «da euro 258
a euro 2.582». -/
def sostitutiArt83 : Forbice := Forbice.euri 258 2582

/-- Status of the CAF authorization (art. 69 c. 5). -/
inductive StatoCAF
  | autorizzato
  /-- suspension in months -/
  | sospeso (minMesi maxMesi : Nat)
  | sospensioneCautelare
  | revocato
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 69 5
CAF authorization (art. 79 c. 3 TU adempimenti) suspended «per un periodo da
tre a dodici mesi» for serious and repeated violations or false or incomplete
data; revoked on repeated or particularly serious violations; precautionary
suspension in particularly serious cases. -/
def statoCAF (graviERipetute datiFalsi ripetuteOPartGravi particolareGravita : Bool) : StatoCAF :=
  if ripetuteOPartGravi then .revocato
  else if particolareGravita then .sospensioneCautelare
  else if graviERipetute || datiFalsi then .sospeso 3 12
  else .autorizzato

/-- @fonte tu_sanzioni 69 6
Settlement under art. 18 c. 3 «non impedisce l'applicazione della
sospensione, dell'inibizione e della revoca». -/
def misureNonolteDaDefinizione (misuraDovuta _definizioneAgevolata : Bool) : Bool := misuraDovuta

/-- @fonte tu_sanzioni 69 7
Inadequate service levels: «da 516 euro a 5.165 euro». -/
def livelliServizio : Forbice := Forbice.euri 516 5165

end LeanLeggi.Codice.Sanzioni
