import LeanLeggi.Codice.Iva.Art149_151
/-!
# TU IVA (D.Lgs. 10/2026), artt. 152–157: soggetti identificati altrove,
riscossione OSS, mezzi di trasporto nuovi, contrassegni, regime speciale
importazioni, franchigia nazionale
-/
namespace LeanLeggi.Codice.Iva.ParteB
open LeanLeggi.Codice

/-! ## Art. 152 — Soggetti identificati in un altro Stato membro -/

/-- Kinds of subject using a special scheme registered elsewhere. -/
structure SoggettoIdentificatoAltrove where
  extraUE : Bool                       -- else EU-resident, identified in its State
  /-- sections of title XII chap. 6 Dir. 2006/112 used (2, 3, 4) -/
  sezioni : List Nat
  identificatoAncheInItalia : Bool

/-- @fonte tu_iva 152 1
For services in Italy, distance sales arriving in Italy and platform domestic
supplies to non-taxable persons, non-EU subjects using sections 2, 3, 4 and EU
subjects using sections 3, 4 in another Member State follow those schemes'
duties and this article. -/
def soggettoArt152 (s : SoggettoIdentificatoAltrove) : Bool :=
  if s.extraUE then s.sezioni.any fun x => [2, 3, 4].contains x
  else s.sezioni.any fun x => [3, 4].contains x

/-- How input tax is recovered (c. 2). -/
inductive Recupero | detrazioneSuAltreAttivita | rimborsoArt118 | rimborsoArt120c2
  deriving DecidableEq, Repr

/-- @fonte tu_iva 152 2
If also identified in Italy, input tax is deducted from tax on non-scheme
activities; otherwise refunded under art. 118 (EU residents, even notwithstanding
its c. 1 second sentence) or art. 120 c. 2 (non-EU). -/
def recuperoImposta (s : SoggettoIdentificatoAltrove) : Recupero :=
  if s.identificatoAncheInItalia then .detrazioneSuAltreAttivita
  else if s.extraUE then .rimborsoArt120c2 else .rimborsoArt118

/-- @fonte tu_iva 152 3
They supply documentation of operations on request. -/
def documentazioneSuRichiesta (richiesta : Bool) : Bool := richiesta

/-- @fonte tu_iva 152 4
For these operations in Italy they are relieved from the duties of title XII. -/
def dispensaArt152 (s : SoggettoIdentificatoAltrove) : Bool := soggettoArt152 s

/-- @fonte tu_iva 152 4
Number of the title of the dispensation, as written: «titolo XII». -/
def titoloDispensaArt152 : Nat := 12

/-! ## Art. 153 — Riscossione e ripartizione -/

/-- @fonte tu_iva 153 1
OSS/IOSS payments (artt. 149 c. 10, 150, 151 c. 14) are made without offset
under art. 3 TU versamenti. Returns whether offset is allowed. -/
def compensazioneAmmessaOSS (versamentoOSS : Bool) : Bool := !versamentoOSS

/-- @fonte tu_iva 153 2
A special account at the Bank of Italy in the Agenzia's name; sums unused at
31 December stay available for allocation. Returns the balance carried. -/
def saldoContabilitaSpeciale (saldo31Dicembre : Euro) : Euro := saldo31Dicembre

/-! ## Art. 154 — Mezzi di trasporto nuovi -/

/-- @fonte tu_iva 154 1
Private sellers of new means of transport dispatched to another Member State
get a refund at sale of the tax paid on acquisition, capped at the tax that
would apply on a domestic sale. -/
def rimborsoMezzoNuovo (privato destinatarioAltroStato speditoInAltroStato : Bool)
    (impostaAcquisto prezzoCessione : Euro) (aliquota : Int) : Euro :=
  if privato && destinatarioAltroStato && speditoInAltroStato then
    min impostaAcquisto (pct prezzoCessione aliquota 100)
  else 0

/-- @fonte tu_iva 154 3
Registration offices may not register new means of transport bought intra-EU
unless IVA duties are fulfilled; they cooperate with tax offices. -/
def immatricolabile (acquistoUE obblighiIvaAdempiuti : Bool) : Bool :=
  !acquistoUE || obblighiIvaAdempiuti

/-- @fonte tu_iva 154 4
The registered holder of a vehicle bought intra-EU, having paid the tax, may
file the tax documentation instead of the declaration of R.D. 1814/1927
art. 6 n. 3. -/
def documentazioneSostitutiva (intestatario impostaAssolta : Bool) : Bool := intestatario && impostaAssolta

/-- @fonte tu_iva 154 5
Taxable persons send to the transport department, within fifteen days of the
purchase and in any case before registration, the intra-EU id (or supplier's
tax code for later domestic passages) and chassis number; without it no
registration; also within fifteen days of an intra-EU sale or export.
Returns the deadline. -/
def termineComunicazioneTelaio (acquisto immatricolazione : Data) : Data :=
  let q := acquisto.addGiorni 15
  if decide (immatricolazione < q) then immatricolazione else q

def immatricolazioneConsentita (comunicazioneEffettuata : Bool) : Bool := comunicazioneEffettuata

/-! ## Art. 155 — Contrassegni -/

/-- Categories of c. 1. -/
inductive CategoriaContrassegno | a_tessiliPelli | b_apparecchiAudioVideoFoto | c_supportiFonografici
  deriving DecidableEq, Repr

/-- @fonte tu_iva 155 1
The Minister may require labels on products of categories a)–c).
@parziale the obligation arises only by decree -/
def obbligoContrassegno (categoria : Option CategoriaContrassegno) (previstoDaDecreto : Bool) : Bool :=
  categoria.isSome && previstoDaDecreto

/-- Label content. -/
structure Contrassegno where
  partitaIva : Option String
  voceDoganale : Option String
  numeroProgressivo : Option Nat

/-- @fonte tu_iva 155 2
Labels are applied by the producer, importer or intra-EU purchaser before any
marketing; they show the VAT number and, for a), the customs heading
(statistical code for sub-headings), for b) a progressive number.
@parziale characteristics and controls by decree -/
def contrassegnoConforme (c : CategoriaContrassegno) (k : Contrassegno) : Bool :=
  k.partitaIva.isSome &&
  match c with
  | .a_tessiliPelli => k.voceDoganale.isSome
  | .b_apparecchiAudioVideoFoto => k.numeroProgressivo.isSome
  | .c_supportiFonografici => true

/-- @fonte tu_iva 155 3
Later decrees may extend c. 2 to other textile or leather products.
@parziale enabling power -/
def estensioneContrassegni (prodottoTessutoOPelle nonIndumento : Bool) : Bool := prodottoTessutoOPelle && nonIndumento

/-! ## Art. 156 — Regime speciale importazioni ≤ 150 euro -/

/-- @fonte tu_iva 156 1
Persons presenting goods at customs for the consignee may use this regime for
non-excise imports ending in Italy, in consignments ≤ 150 euro, not under
IOSS. -/
def regimeSpecialeImportazione (v : VenditaImportata) (trasportoConclusoInItalia ioss : Bool) : Bool :=
  !v.accisa && v.valoreIntrinseco ≤ euro 150 && trasportoConclusoInItalia && !ioss

/-- @fonte tu_iva 156 2
Monthly electronic return of tax collected from consignees, by the payment
deadline. -/
def dichiarazioneMensileImportazioni (impostaRiscossa : List Euro) : Euro := impostaRiscossa.foldl (· + ·) 0

/-- @fonte tu_iva 156 3
Collected tax is paid monthly by the customs-duty payment deadline. -/
def terminePagamentoImportazioni (termineDazio : Data) : Data := termineDazio

/-- @fonte tu_iva 156 4
Records kept under art. 95, detailed enough for checks, given electronically
on request. -/
def conservazioneImportazioni (dettagliata : Bool) : Bool := dettagliata

/-- @fonte tu_iva 156 5
For c. 1 the euro value uses the ECB rate of the first working day of October,
effective from 1 January of the next year. -/
def valoreEuroImportazione (tassoOttobre : Int → Int) (anno : Int) (importoValuta : Int) : Euro :=
  valoreEuroIOSS tassoOttobre anno importoValuta

/-- @fonte tu_iva 156 7
Goods under this regime bear the standard rate (art. 34 c. 1); the consignee
may choose the ordinary import procedure (art. 11) to get a reduced rate. -/
def aliquotaImportazioneSpeciale (aliquotaOrdinaria : Int) (aliquotaRidotta : Option Int) (proceduraOrdinaria : Bool) : Int :=
  if proceduraOrdinaria then aliquotaRidotta.getD aliquotaOrdinaria else aliquotaOrdinaria

/-! ## Art. 157 — Regime nazionale di franchigia -/

/-- @fonte tu_iva 157 1
Natural persons in business, arts or professions apply for IVA the regime of
TU redditi part II title I chapter XXI (flat-rate regime); its conditions
are computed in `Collegamenti.Iva.regimeFranchigiaNazionaleC`. -/
def regimeFranchigiaNazionale (personaFisica requisitiCapoXXI : Bool) : Bool := personaFisica && requisitiCapoXXI

/-!
@nonnormativo tu_iva 153 3 delegation to the ministerial decree on allocation and accounting of OSS tax
@nonnormativo tu_iva 154 2 delegation to a ministerial decree on terms for art. 8 c. 3 e) and c. 1 refunds
@nonnormativo tu_iva 156 6 delegation to a determination of the customs director on operational measures
-/

theorem es154 : rimborsoMezzoNuovo true true true 5000 10000 22 = 2200 := by decide

end LeanLeggi.Codice.Iva.ParteB
