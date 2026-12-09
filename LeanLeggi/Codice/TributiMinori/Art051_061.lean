import LeanLeggi.Codice.TributiMinori.VocabolarioA
/-!
# TU tributi erariali minori, Titolo VI: canone di abbonamento alle radioaudizioni, artt. 51–61
-/
namespace LeanLeggi.Codice.TributiMinori
open LeanLeggi.Codice

/-! ## Art. 51 — Oggetto -/

/-- Facts about a household for the canone. -/
structure FattiCanone where
  detieneApparecchio : Bool
  /-- antenna, substitute device, or internal lines for radio equipment -/
  impiantoAereoOLinee : Bool
  /-- electricity supply where the person has registered residence -/
  utenzaElettricaResidenza : Bool
  /-- DPR 445/2000 declaration of non-detention filed in the year (from 2016) -/
  dichiarazioneNonDetenzioneAnno : Bool

/-- @fonte tu_tributi_minori 51 2
Detention is presumed from an antenna or substitute device or internal lines,
and from an electricity supply at the registered residence; from 2016 the
presumptions are rebutted «esclusivamente» by a DPR 445/2000 declaration,
valid for the year in which it is filed. -/
def detenzionePresunta (f : FattiCanone) : Bool :=
  presunzione (f.impiantoAereoOLinee || f.utenzaElettricaResidenza) f.dichiarazioneNonDetenzioneAnno

/-- @fonte tu_tributi_minori 51 1
«Chiunque detenga uno o piu' apparecchi atti o adattabili alla ricezione
delle radioaudizioni e' obbligato al pagamento del canone». -/
def obbligatoCanone (f : FattiCanone) : Bool := f.detieneApparecchio || detenzionePresunta f

/-- @fonte tu_tributi_minori 51 3
Due «una sola volta» for apparatus held in the residences or dwellings of the
same person and of members of the same famiglia anagrafica (DPR 223/1989
art. 4). Number of canoni due by a family. -/
def canoniDovutiFamiglia (membri : List FattiCanone) : Nat :=
  if membri.any obbligatoCanone then 1 else 0

/-! ## Art. 52 — Misura -/

/-- @fonte tu_tributi_minori 52 1
«nella misura di 90 euro annui», by calendar year, for private use. -/
def canoneAnnuo : Euro := 9000

/-- How the canone is paid. -/
inductive ModalitaCanone | unicaSoluzione | semestrale | trimestrale | dueSemestriInsieme
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 52 2
Payment in one instalment (the c. 1 amount) or in two instalments for the
semesters January–June and July–December (save art. 54 cc. 1–2 for new
subscribers). Amount of one instalment. -/
def rataSemestrale : Euro := canoneAnnuo / 2

/-- @fonte tu_tributi_minori 52 3
Tacit yearly renewal: the subscriber owes the canone each year «senza bisogno
di alcun preavviso». -/
def dovutoAnnoSuccessivo (abbonatoAnnoPrecedente : Bool) : Bool := abbonatoAnnoPrecedente

/-- @fonte tu_tributi_minori 52 4
Whoever starts or renews paying the January–June instalment «e' in ogni caso
obbligato» to pay the July–December one. -/
def obbligoSecondaRata (pagataPrimaRata : Bool) : Bool := pagataPrimaRata

/-- @fonte tu_tributi_minori 52 4
Amount still owed for the year by a semester subscriber (new from the first
semester, or renewed by paying the January–June instalment): the July–December
instalment is owed «in ogni caso», whatever happens to the apparatus. -/
def residuoSemestrale (pagataPrimaRata pagataSecondaRata : Bool) : Euro :=
  if obbligoSecondaRata pagataPrimaRata && !pagataSecondaRata then rataSemestrale else 0

/-- @fonte tu_tributi_minori 52 5
Semester instalments in advance by 31 January and 31 July; optional quarterly
instalments (31 January, 30 April, 31 July, 31 October) each increased by
«un venticinquesimo»; paying the next semester together gives a reduction of
one twenty-fifth of the semester. Returns the list of (deadline, amount). -/
def scadenzeCanone (anno : Nat) : ModalitaCanone → List (Data × Euro)
  | .unicaSoluzione => [(⟨anno, 1, 31⟩, canoneAnnuo)]
  | .semestrale => [(⟨anno, 1, 31⟩, rataSemestrale), (⟨anno, 7, 31⟩, rataSemestrale)]
  | .trimestrale =>
      let r := canoneAnnuo / 4 + canoneAnnuo / 4 / 25
      [(⟨anno, 1, 31⟩, r), (⟨anno, 4, 30⟩, r), (⟨anno, 7, 31⟩, r), (⟨anno, 10, 31⟩, r)]
  | .dueSemestriInsieme => [(⟨anno, 1, 31⟩, 2 * rataSemestrale - rataSemestrale / 25)]

/-- @fonte tu_tributi_minori 52 3
@fonte tu_tributi_minori 55 1
Tacit renewal: a subscriber of the previous year owes, without notice, the
canone of `anno` at the c. 1 amount in the chosen way (and, for electricity
customers, art. 53); since 2016 the «suggellamento» cancellation is no longer
available to stop the renewal. -/
def canoneRinnovo (abbonatoAnnoPrecedente : Bool) (anno : Nat) (m : ModalitaCanone) : List (Data × Euro) :=
  if dovutoAnnoSuccessivo abbonatoAnnoPrecedente then scadenzeCanone anno m else []

theorem trimestrale_es : (scadenzeCanone 2027 .trimestrale).map (·.2) = [2340, 2340, 2340, 2340] := by decide

/-! ## Art. 53 — Addebito in bolletta -/

/-- @fonte tu_tributi_minori 53 1
Holders of an electricity supply pay in ten monthly instalments charged on
the bills, deemed due on the first day of each month January–October, shown
separately and not taxable; the electricity companies remit by the 20th of
the month after collection and the whole canone by 20 December, with no duty
to advance. -/
def rateBolletta (anno : Nat) (canone : Euro) : List (Data × Euro) :=
  (List.range 10).map fun i => (⟨anno, i + 1, 1⟩, canone / 10)

def termineRiversamento (incasso : Data) : Data :=
  let m := incasso.mAss + 1
  let d : Data := ⟨annoDi m, meseDi m, 20⟩
  if d.le ⟨incasso.anno, 12, 20⟩ then d else ⟨incasso.anno, 12, 20⟩

/-- The canone instalment in the bill is not part of the taxable amount. -/
def imponibileBolletta (fornitura _rataCanone : Euro) : Euro := fornitura

/-! ## Art. 54 — Primo pagamento -/

/-- @fonte tu_tributi_minori 54 1
New subscriber paying for the whole year: due from the month detention began
for the months left to 31 December. -/
def primoPagamentoAnnuale (meseInizio : Nat) : Euro := canoneAnnuo * ((13 - meseInizio : Nat) : Int) / 12

/-- @fonte tu_tributi_minori 54 2
Paying by semesters: from the month detention began for the months left to
30 June or 31 December. -/
def primoPagamentoSemestrale (meseInizio : Nat) : Euro :=
  let fine := if meseInizio ≤ 6 then 7 else 13
  canoneAnnuo * ((fine - meseInizio : Nat) : Int) / 12

theorem primo_ottobre : primoPagamentoAnnuale 10 = 2250 := by decide

/-- @fonte tu_tributi_minori 54 3
Annual renewal paid in advance «entro il mese di gennaio». -/
def termineRinnovoAnnuale (anno : Nat) : Data := ⟨anno, 1, 31⟩

/-- @fonte tu_tributi_minori 54 4
Semester renewal paid in advance «entro il mese di gennaio e di luglio». -/
def terminiRinnovoSemestrale (anno : Nat) : List Data := [⟨anno, 1, 31⟩, ⟨anno, 7, 31⟩]

/-! ## Artt. 54-bis – 54-quater — Esenzioni -/

/-- @fonte tu_tributi_minori 54-bis 1
Exempt: military hospitals, servicemen's clubs, and bodies paying the fixed
compulsory radio contribution. -/
def esenteMilitariEnti (ospedaleMilitareOSalaConvegno pagaContributoFisso : Bool) : Bool :=
  ospedaleMilitareOSalaConvegno || pagaContributoFisso

/-- @fonte tu_tributi_minori 54-bis 2
Exempt: apparatus «adoperati per uso militare», on land, ships or aircraft. -/
def esenteUsoMilitare (usoMilitare : Bool) : Bool := usoMilitare

/-- Facts for the over-75 exemption. -/
structure Over75 where
  eta : Nat
  redditoProprioEConiuge : Euro
  /-- lives with other persons with own income, other than domestic workers -/
  conviventiConReddito : Bool
  apparecchioTelevisivoResidenza : Bool

/-- @fonte tu_tributi_minori 54-ter 1
From 2020, for persons aged 75 or more with own and spouse's income «non
superiore complessivamente a euro 8.000 annui», not living with others with
own income (domestic workers aside), the canone is abolished «esclusivamente
per l'apparecchio televisivo ubicato nel luogo di residenza». -/
def esenteOver75 (anno : Nat) (o : Over75) : Bool :=
  anno ≥ 2020 && o.eta ≥ 75 && o.redditoProprioEConiuge ≤ 800000 && !o.conviventiConReddito &&
    o.apparecchioTelevisivoResidenza

/-- Managers listed in art. 54-quater c. 2. -/
inductive GestoreCentro
  | etsNonCommerciale | promozioneSociale | fondazioneOPatronato | volontariato
  | altroPubblicoOPrivato | altro
  deriving DecidableEq, Repr

/-- Facts about a senior citizens' social centre. -/
structure CentroAnziani where
  /-- c. 2: who manages the centre -/
  gestore : GestoreCentro
  /-- c. 2: the manager's aims fall within the L. 328/2000 integrated system of
  social services -/
  finalitaL328 : Bool
  /-- c. 2: in particular, aimed at socialisation and integration of the elderly -/
  finalitaSocializzazioneAnziani : Bool
  apparecchiAscoltoCollettivo : Bool
  attivitaOccasionaleInAttuazioneFinalita : Bool
  /-- c. 3: request to Ufficio Canone TV with documentation -/
  richiestaCanonePresentata : Bool
  /-- c. 3: request to the assessing office before each event -/
  richiestaIntrattenimentoPrimaDellaManifestazione : Bool

/-- @fonte tu_tributi_minori 54-quater 2
The exemption goes to centres managed by the bodies listed, whose aims fall in
L. 328/2000 and are aimed at socialisation and integration of the elderly. -/
def centroQualificato (c : CentroAnziani) : Bool :=
  c.gestore != .altro && c.finalitaL328 && c.finalitaSocializzazioneAnziani

/-- @fonte tu_tributi_minori 54-quater 3
Requests: for the canone, to Ufficio Canone TV with documentation of the
c. 2 requirements; for the entertainment tax, to the assessing office
«prima dell'inizio di ciascuna manifestazione». -/
def richiesteRegolari (c : CentroAnziani) : Bool × Bool :=
  (c.richiestaCanonePresentata, c.richiestaIntrattenimentoPrimaDellaManifestazione)

/-- @fonte tu_tributi_minori 54-quater 1
Centres with apparatus for collective listening are exempt from the canone,
and from the entertainment tax for tariff activities carried out
occasionally and for their aims. Returns (canone exempt, entertainment tax
exempt). -/
def esenzioniCentroAnziani (c : CentroAnziani) : Bool × Bool :=
  let q := centroQualificato c
  (q && c.apparecchiAscoltoCollettivo && (richiesteRegolari c).1,
   q && c.attivitaOccasionaleInAttuazioneFinalita && (richiesteRegolari c).2)

/-! ## Art. 55 — Cessazione -/

/-- @fonte tu_tributi_minori 55 1
From 1 January 2016 the cancellation «per suggellamento» can no longer be
filed (assessment, coercive collection and special-subscription rules
remain). -/
def suggellamentoAmmesso (dataDenuncia : Data) : Bool := dataDenuncia.lt ⟨2016, 1, 1⟩

/-! ## Art. 56 — Riscossione -/

/-- @fonte tu_tributi_minori 56 1
Private-use canoni not paid on time are paid «secondo le modalita' di cui
all'articolo 53». -/
def canoneArretratoInBolletta (nonCorrispostoAScadenza : Bool) : Bool := nonCorrispostoAScadenza

/-- @fonte tu_tributi_minori 56 1
How an overdue private-use canone of `anno` is paid: in the art. 53 way,
i.e. by instalments charged on the electricity bills (deemed due on the first
of the months January–October). -/
def versamentoArretrato (nonCorrispostoAScadenza : Bool) (anno : Nat) (arretrato : Euro) : List (Data × Euro) :=
  if canoneArretratoInBolletta nonCorrispostoAScadenza then rateBolletta anno arretrato else []

/-- @fonte tu_tributi_minori 56 2
Coercive collection of unpaid canoni and sanctions by the Agenzia delle
entrate is by ruolo (TU versamenti parte I titolo V). @parziale renvoi. -/
def riscossioneMedianteRuolo (canoneNonCorrisposto : Bool) : Bool := canoneNonCorrisposto

/-! ## Art. 57 — Privilegio -/

inductive Privilegio | art2758SuApparecchi | art2752GeneraleMobili
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 57 1
Canone credits are within the privilege of art. 2758 c.c. on the receivers. -/
def privilegioSpeciale : Privilegio := .art2758SuApparecchi

/-- @fonte tu_tributi_minori 57 2
They are also within the general privilege on movables of art. 2752 c.c. -/
def privilegiCanone : List Privilegio := [privilegioSpeciale, .art2752GeneraleMobili]

/-! ## Art. 58 — Locali pubblici -/

/-- @fonte tu_tributi_minori 58 1
For audiences in public places the canone is by calendar year and fixed «mediante
speciali convenzioni di abbonamento con la societa' concessionaria» (an input). -/
def canoneLocalePubblico (importoConvenzione : Euro) : Euro := importoConvenzione

/-- @fonte tu_tributi_minori 58 2
Tacit yearly renewal unless cancelled by registered letter with receipt
«non oltre il mese di novembre». Returns whether next year's canone is due. -/
def rinnovoLocalePubblico (anno : Nat) (disdetta : Option Data) : Bool :=
  match disdetta with
  | some d => !(d.le ⟨anno, 11, 30⟩)
  | none => true

/-- @fonte tu_tributi_minori 58 4
Artt. 56, 57 and TU adempimenti art. 332 also apply to apparatus in public
places. @parziale only the art. 57 privileges are carried over here; the
renvoi to art. 56 (collection) and to TU adempimenti art. 332 is not
re-encoded. -/
def privilegiLocalePubblico : List Privilegio := privilegiCanone

/-! ## Art. 59 — Trattenuta sulla pensione -/

/-- @fonte tu_tributi_minori 59 1
On request filed «entro il 15 novembre dell'anno precedente», pension payers
withhold the canone from pensions not above 18.000 euro in at most eleven
instalments without interest from January. Returns the instalments. Also
extendable by convention to other taxes. -/
def trattenutaPensione (anno : Nat) (redditoPensione : Euro) (richiesta : Option Data) (canone : Euro) : Option (List Euro) :=
  match richiesta with
  | some r =>
    if redditoPensione ≤ 1800000 && r.le ⟨anno - 1, 11, 15⟩ then
      some ((List.range 11).map fun i => if i == 10 then canone - 10 * (canone / 11) else canone / 11)
    else none
  | none => none

theorem pensione_es : (trattenutaPensione 2027 1500000 (some ⟨2026, 11, 1⟩) 9000).map somma = some 9000 := by decide

/-! ## Art. 60 — Abbonamento speciale -/

/-- @fonte tu_tributi_minori 60 1
Businesses and companies state in their income-tax return the special
subscription number, the tariff category and the other data of the form. -/
structure DatiAbbonamentoSpeciale where
  numeroAbbonamento : String
  categoriaTariffa : String
  altriElementi : List String

/-! ## Art. 61 — Disposizioni finali -/

/-- @fonte tu_tributi_minori 61 1
A ministerial decree sets terms and ways of remittance, and interest on
delays; the electricity sellers «non sono considerate sostituti di imposta».
@parziale the remittance terms are delegated to the decree. -/
def venditoreSostitutoImposta : Bool := false

/-- @fonte tu_tributi_minori 61 3
Bodies authorised to exchange and use the data on families, electricity
supplies, payers, beneficiaries and exempt persons, only for this title. -/
def autorizzatiScambioDati : List String :=
  ["Anagrafe tributaria", "ARERA", "Acquirente Unico S.p.A.", "Ministero dell'interno", "comuni",
   "altri soggetti pubblici o privati che ne hanno la disponibilita'"]

/-- @fonte tu_tributi_minori 61 4
Direct-debit authorisations given to financial intermediaries by electricity
customers for their bills «si intendono in ogni caso estese al pagamento del
canone», including those already given on 1 January 2016, unless the whole
authorisation is revoked. -/
def addebitoEsteso (autorizzazioneAddebitoBollette revocataNelComplesso : Bool) : Bool :=
  autorizzazioneAddebitoBollette && !revocataNelComplesso

/-- @fonte tu_tributi_minori 61 5 a
The Agenzia delle entrate gives the electricity companies, through the
Acquirente Unico integrated information system, the list of exempt persons
and of those who filed the art. 51 c. 2 declaration, and data to identify
the obliged. A customer on that list is not charged in the bill. -/
def addebitareInBolletta (titolareUtenzaResidenza inElencoEsentiODichiaranti : Bool) : Bool :=
  titolareUtenzaResidenza && !inElencoEsentiODichiaranti

/-- @fonte tu_tributi_minori 61 5 b
On new supply contracts the company obtains the customer's declaration on
registered residence at the supply address; the customer communicates every
later change. -/
structure DichiarazioneResidenzaCliente where
  residenzaAnagraficaNelLuogoDiFornitura : Bool
  variazioniComunicate : Bool

/-- @fonte tu_tributi_minori 61 5
«In applicazione di quanto disposto dal presente titolo» a) and b): the
residence declaration of b) feeds the art. 51 c. 2 presumption. -/
def utenzaResidenzaDaDichiarazione (d : DichiarazioneResidenzaCliente) : Bool :=
  d.residenzaAnagraficaNelLuogoDiFornitura

end LeanLeggi.Codice.TributiMinori
