import LeanLeggi.Codice.Iva.Art076_077
/-!
# TU IVA (D.Lgs. 10/2026), artt. 78–85: operatori sanitari, tax free
elettronico, San Marino, commercio al minuto, corrispettivi telematici,
certificazione dei corrispettivi, noleggio autoveicoli
-/
namespace LeanLeggi.Codice.Iva
open LeanLeggi.Codice

/-! ## Art. 78 — Operatori sanitari -/

/-- @fonte tu_iva 78 1
Those sending data to the Sistema tessera sanitaria (art. 67 cc. 2, 5 TU
adempimenti) cannot issue SdI e-invoices (art. 77 c. 3) for invoices whose data
go to that system; those data may be used only by public administrations for
tax and customs purposes or, aggregated, for health-spending monitoring (uses
and limits by decree after the Garante). Returns (SdI allowed, use allowed). -/
def fatturaSanitaria (soggettoTS datiDaInviareTS : Bool) : Bool := !(soggettoTS && datiDaInviareTS)

inductive UsoDatiTS | tributarioDoganalePA | monitoraggioSpesaAggregato | altro
  deriving DecidableEq, Repr

def usoDatiTSAmmesso (u : UsoDatiTS) : Bool := u != .altro

/-! ## Art. 79 — Tax free elettronico -/

/-- @fonte tu_iva 79 1
From 1 September 2018 invoices for art. 51 tax-free sales must be electronic
(dates yyyymmdd). -/
def taxFreeElettronicaObbligatoria (data : Nat) : Bool := data ≥ 20180901

/-- @fonte tu_iva 79 2
For interoperability with OTELLO, an ADM determination (with the Agenzia delle
entrate) sets simplified invoice contents for these sales, derogating art. 72
c. 2: the simplified contents replace the art. 72 c. 2 list.
@parziale the contents are in the determination -/
def contenutoFatturaTaxFree (contenutoSemplificatoDeterminazione : Bool) : Bool :=
  contenutoSemplificatoDeterminazione

/-- @fonte tu_iva 79 3
An ADM provvedimento, to be adopted «entro centoventi giorni» of the entry into
force of the provision, simplifies refunds at exit with a single validation for
all invoices to the same buyer. Returns the adoption deadline.
@parziale the procedure is in the provvedimento -/
def termineProvvedimentoOtello (giornoEntrataInVigore : Giorno) : Giorno := giornoEntrataInVigore + 120

/-!
@nonnormativo tu_iva 79 4 allocation of extra revenue to the government bond redemption fund
-/

/-! ## Art. 80 — San Marino -/

/-- @fonte tu_iva 80 1
Obligations on trade with San Marino (d.m. 21 June 2021) are performed
electronically under decrees based on agreements, saving statutory exemptions
from general e-invoicing; technical rules by provvedimento.
@parziale procedures are in the decrees -/
def sanMarinoElettronico (esoneroLegale : Bool) : Bool := !esoneroLegale

/-! ## Art. 81 — Commercio al minuto e assimilati -/

/-- Activities of art. 81 c. 1 exempt from invoicing unless requested. -/
inductive AttivitaMinuto
  /-- a) authorised retailers in shops, internal outlets, vending machines, mail
  order, door-to-door, itinerant -/
  | a_commercioMinuto
  /-- b) hotels, restaurants, bars, company canteens, food vending -/
  | b_alberghiSomministrazioni
  /-- c) passenger transport with vehicles and luggage -/
  | c_trasportoPersone
  /-- d) services in premises open to the public, itinerant or at customers' homes -/
  | d_serviziAlPubblico
  /-- e) custody of securities and other bank/finance services -/
  | e_bancari
  /-- f) art. 37 c. 1 a)–e), g), h), m), s), aa) exempt operations -/
  | f_esentiElencate
  /-- g) excursions and city tours by travel agencies -/
  | g_escursioni
  /-- h) B2C telecom, broadcasting and electronic services -/
  | h_tbeB2C
  /-- i) votive lamps in cemeteries -/
  | i_lampadeVotive
  /-- c. 2: other categories added by ministerial decree -/
  | decretoC2
  deriving DecidableEq, Repr

/-- @fonte tu_iva 81 1
For a)–i) the invoice is not mandatory unless the customer asks for it «non
oltre il momento di effettuazione dell'operazione». -/
def fatturaObbligatoriaMinuto (_ : AttivitaMinuto) (richiestaEntroEffettuazione : Bool) : Bool :=
  richiestaEntroEffettuazione

/-- @fonte tu_iva 81 2
A ministerial decree may extend c. 1 to other categories serving the public
with uniform, frequent, small-value services where invoicing is particularly
burdensome (the `decretoC2` case). -/
def estensioneDecreto (categoriaIndividuata : Bool) : Option AttivitaMinuto :=
  if categoriaIndividuata then some .decretoC2 else none

/-- @fonte tu_iva 81 3
Entrepreneurs buying goods of their own trade from retailers allowed to
invoice must ask for the invoice; motor-fuel purchases at road stations by
taxable persons must be documented by e-invoice. Returns (must request invoice,
must have e-invoice). -/
def obblighiAcquirenteMinuto (imprenditore beneAttivitaPropria carburanteStradale
    soggettoPassivo : Bool) : Bool × Bool :=
  (imprenditore && beneAttivitaPropria, soggettoPassivo && carburanteStradale)

/-- @fonte tu_iva 81 4
For i) (votive lamps) the obligation to certify takings (art. 1 d.P.R.
696/1996) remains. -/
def certificazioneLampadeVotive (a : AttivitaMinuto) : Bool := a == .i_lampadeVotive

/-- @fonte tu_iva 81 5
c. 4 applies from 1 January 2019 (yyyymmdd). -/
def art81c4Applicabile (data : Nat) : Bool := data ≥ 20190101

/-! ## Art. 82 — Corrispettivi telematici -/

/-- Facts on a retailer for the e-receipt obligation. -/
structure Esercente where
  /-- carries on art. 81 activities -/
  attivitaArt81 : Bool
  volumeAffari : Euro
  carburanti : Bool := false
  distributoriAutomatici : Bool := false
  /-- exempted by ministerial decree for its type of activity -/
  esoneratoDM : Bool := false
  /-- opted by 31 Dec 2018 (relevant for the 2019 period) -/
  opzioneEntro2018 : Bool := false

/-- @fonte tu_iva 82 1
From 1 January 2020 (from 1 July 2019 if volume d'affari > 400,000 euro) art. 81
operators store and transmit daily takings data, replacing the art. 87 c. 1
records; 2019 options made by 31 Dec 2018 remain valid; decree exemptions by
type of activity. Returns the start date (yyyymmdd) of the obligation (an
option made by 31 Dec 2018 binds from 1 January 2019). -/
def decorrenzaCorrispettivi (e : Esercente) : Option Nat :=
  if !e.attivitaArt81 || e.esoneratoDM then none
  else if e.distributoriAutomatici then some 20170401
  else if e.carburanti then some 20180701
  else if e.opzioneEntro2018 then some 20190101
  else if e.volumeAffari > 40000000 then some 20190701
  else some 20200101

def obbligoCorrispettiviTelematici (e : Esercente) (data : Nat) : Bool :=
  match decorrenzaCorrispettivi e with
  | some d => data ≥ d
  | none => false

/-- @fonte tu_iva 82 2
From 1 July 2018 compulsory for petrol and diesel motor-fuel supplies; data,
rules, terms and gradual phasing by provvedimento. -/
theorem carburanti_2018 : obbligoCorrispettiviTelematici
    { attivitaArt81 := true, volumeAffari := 0, carburanti := true } 20180701 = true := by decide

/-- @fonte tu_iva 82 3
For EV charging stations (reg. 2023/1804) a provvedimento, «entro centottanta
giorni» of d.lgs. 81/2025's entry into force, sets data, rules and terms.
Returns the adoption deadline.
@parziale the rules are in the provvedimento -/
def terminiRicaricaElettrica (entrataInVigoreDlgs81_2025 : Giorno) : Giorno := entrataInVigoreDlgs81_2025 + 180

/-- @fonte tu_iva 82 4
From 1 April 2017 compulsory for vending machines (solutions not affecting
their operation; later dates by provvedimento for special machines). -/
theorem distributori_2017 : obbligoCorrispettiviTelematici
    { attivitaArt81 := true, volumeAffari := 0, distributoriAutomatici := true } 20170401 = true := by decide

/-- @fonte tu_iva 82 5
Storage and transmission use tools ensuring unalterability and security and
full integration with electronic payments: the POS is always connected to the
recording tool, which records individually and transmits in aggregate the
takings and daily electronic payments. -/
def strumentoConforme (inalterabile sicuro posCollegato : Bool) : Bool :=
  inalterabile && sicuro && posCollegato

/-!
@nonnormativo tu_iva 82 6 pure delegation to an Agenzia provvedimento of data, technical rules, terms and forms
-/

/-- @fonte tu_iva 82 7
Storage and transmission replace the receipt/ticket certification (art. 84 c. 1,
d.P.R. 696/1996); invoices on request remain due; storage and, on request,
delivery of the documents happen no later than completion of the operation. -/
def certificazioneSostituita (obbligoTelematico : Bool) : Bool := obbligoTelematico

def memorizzazioneTempestiva (giornoUltimazione giornoMemorizzazione : Giorno) : Bool :=
  giornoMemorizzazione ≤ giornoUltimazione

/-- @fonte tu_iva 82 8
From 1 July 2022, operators with advanced card-payment systems ensuring
storage, unalterability and security may fulfil the obligations through them
(features by provvedimento). -/
def sistemaEvolutoAmmesso (data : Nat) (memorizzazioneInalterabilitaSicurezza : Bool) : Bool :=
  data ≥ 20220701 && memorizzazioneInalterabilitaSicurezza

/-- @fonte tu_iva 82 9
Daily data are transmitted «entro dodici giorni» from the operation (art. 24);
daily storage and periodic settlement terms stay; in the first half-year of the
obligation (from 1 July 2019 for > 400,000 euro, until 1 January 2021 for
others) no penalties if sent by the end of the following month. -/
def termineTrasmissioneCorrispettivi (giornoOperazione : Giorno) : Giorno := giornoOperazione + 12

def sanzioniEscluse (primoSemestre : Bool) (giornoTrasmissione fineMeseSuccessivo : Giorno) : Bool :=
  primoSemestre && giornoTrasmissione ≤ fineMeseSuccessivo

/-- @fonte tu_iva 82 10
Sistema tessera sanitaria senders may meet c. 1 by sending all daily takings
data to that system; the data may be used only by PAs for tax and customs or,
aggregated, for health-spending monitoring (decree after the Garante). -/
def adempimentoViaTS (soggettoTS tuttiICorrispettiviInviatiTS : Bool) : Bool :=
  soggettoTS && tuttiICorrispettiviInviatiTS

/-! ## Art. 83 — Procedure software -/

/-- @fonte tu_iva 83 1
Anonymous daily takings (art. 82 c. 1) may be stored and transmitted by software
ensuring security and unalterability. -/
def softwareAmmesso (sicuro inalterabile : Bool) : Bool := sicuro && inalterabile

/-- @fonte tu_iva 83 2
The software must allow full integration with electronic payment when the
sale is paid electronically. -/
def softwareConforme (sicuro inalterabile pagamentoElettronico integrazionePagamenti : Bool) : Bool :=
  softwareAmmesso sicuro inalterabile && (!pagamentoElettronico || integrazionePagamenti)

/-!
@nonnormativo tu_iva 83 3 pure delegation to Agenzia provvedimenti of technical specifications and certification of the software
@nonnormativo tu_iva 83 4 financial-neutrality clause
-/

/-! ## Art. 84 — Certificazione dei corrispettivi -/

/-- How takings are certified. -/
inductive Certificazione
  | trasmissioneTelematica | ricevutaFiscale | scontrinoFiscale
  /-- public collective transport: the ticket acts as fiscal receipt -/
  | bigliettoTrasporto
  | esonerato
  deriving DecidableEq, Repr

/-- @fonte tu_iva 84 1
Outside art. 82 obligations and save exemptions, takings for which invoices
are only on request are certified by fiscal receipt or ticket (d.P.R.
696/1996); for public collective transport the ticket serves (with features set
by decree from 1 January 1993). -/
def certificazioneRichiesta (obbligoArt82 esonero trasportoCollettivo : Bool) : Certificazione :=
  if obbligoArt82 then .trasmissioneTelematica
  else if esonero then .esonerato
  else if trasportoCollettivo then .bigliettoTrasporto
  else .ricevutaFiscale

/-- @fonte tu_iva 84 2
Ministerial decrees (after parliamentary opinions within thirty days) may
exempt categories of taxpayers or repetitive low-relevance services; until then,
those exempted from invoicing under art. 81 c. 2 are exempted from
certification. -/
def esoneroCertificazione (esoneratoDecretoC2 esoneratoArt81c2 : Bool) : Bool :=
  esoneratoDecretoC2 || esoneratoArt81c2

/-!
@nonnormativo tu_iva 84 3 pure delegation to a ministerial decree of the features of receipts and cash registers and issuing modalities
@nonnormativo tu_iva 84 4 pure delegation to a ministerial decree coordinating with l. 249/1976 and l. 18/1983
@nonnormativo tu_iva 84 5 repeal clause for conflicting rules once the c. 2 decrees are in force
-/

/-! ## Art. 85 — Noleggio autoveicoli -/

/-- @fonte tu_iva 85 1
The car-hire company must issue an invoice showing the identification details
of the hire contract. -/
def fatturaNoleggioConforme (fatturaEmessa estremiContratto : Bool) : Bool :=
  fatturaEmessa && estremiContratto

end LeanLeggi.Codice.Iva
