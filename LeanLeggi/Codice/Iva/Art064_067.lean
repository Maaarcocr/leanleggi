import LeanLeggi.Codice.Iva.Art056_063
/-!
# TU IVA (D.Lgs. 10/2026), artt. 64–67: debitore d'imposta, reverse charge,
split payment, operazioni intraunionali, importazioni
-/
namespace LeanLeggi.Codice.Iva
open LeanLeggi.Codice

/-! ## Art. 64 — Debitore d'imposta -/

/-- Who owes the tax on an operation. -/
inductive Debitore
  | cedente
  /-- reverse charge: the buyer / customer -/
  | cessionario
  /-- the State-side customer pays to the Treasury (split payment, art. 65) -/
  | committentePA
  /-- c. 11 option: the customer pays in the supplier's name, supplier jointly liable -/
  | committentePerContoPrestatore
  deriving DecidableEq, Repr

/-- @fonte tu_iva 64 1
The tax is owed by those making taxable supplies, paid to the Treasury
cumulatively for all operations, net of the art. 56 deduction. -/
def debitoreOrdinario : Debitore := .cedente

def versamentoCumulativo (impostePeriodo : List Euro) (detrazione : Euro) : Euro :=
  somma impostePeriodo - detrazione

/-- @fonte tu_iva 64 2
Supplies in Italy by non-residents to taxable persons established in Italy
(including art. 17 c. 2 b), c) entities): the obligations fall on the buyer;
if the supplier is established in another member state, the buyer invoices
and records under artt. 97 and 98. -/
def debitoreNonResidente (cedenteNonResidente cessionarioSoggettoStabilito : Bool) : Debitore :=
  if cedenteNonResidente && cessionarioSoggettoStabilito then .cessionario else .cedente

/-- Facts on a non-resident without stabile organizzazione. -/
structure NonResidente where
  identificatoArt70 : Bool
  rappresentanteNominato : Bool
  /-- nomination communicated to the other party before the operation -/
  nominaComunicata : Bool
  /-- representative meets art. 8 c. 1 a)–d) d.m. 164/1999 (for legal persons,
  its legal representative) -/
  requisitiRappresentante : Bool
  /-- only non-taxable transport and ancillary operations -/
  soloTrasportiNonImponibili : Bool

/-- @fonte tu_iva 64 3
Non-residents without stabile organizzazione act directly if identified under
art. 70, or through a resident fiscal representative (art. 1 c. 4 d.P.R.
441/1997), jointly liable, whose appointment is communicated to the other party
beforehand; for only non-taxable transport operations, obligations are limited
to invoicing (art. 72); the representative must meet the d.m. 164/1999
requirements; a decree may require a guarantee. Returns whether obligations
can be validly fulfilled. -/
def adempimentoNonResidente (n : NonResidente) : Bool :=
  n.identificatoArt70 ||
    (n.rappresentanteNominato && n.nominaComunicata && n.requisitiRappresentante)

def rappresentanteSolidale : Bool := true

/-- @fonte tu_iva 64 4
cc. 2 and 3 do not apply when the operations are made or received through an
Italian stabile organizzazione. -/
def applicaC2C3 (tramiteStabileOrganizzazione : Bool) : Bool := !tramiteStabileOrganizzazione

/-- Operations subject to domestic reverse charge (art. 64 cc. 5–6). -/
inductive OperazioneReverseCharge
  /-- c. 5: investment gold (taxable), gold material and semi-finished ≥ 325/1000 -/
  | oro (purezzaMillesimi : Nat) (oroInvestimento : Bool)
  /-- c. 6 a): building services by subcontractors (not to a general contractor) -/
  | a_subappaltoEdile (versoContraenteGenerale : Bool)
  /-- c. 6 b): building supplies of art. 37 c. 1 i), l) with option -/
  | b_fabbricatiConOpzione
  /-- c. 6 c): cleaning, demolition, installation, completion of buildings -/
  | c_serviziEdifici
  /-- c. 6 d): services to logistics firms (not to art. 65 entities), subject to
  EU authorisation (c. 10) -/
  | d_logistica (versoArt65 : Bool)
  | e_telefoniCellulari
  | f_consoleTabletLaptopChip
  | g_quoteEmissione
  | h_altreUnitaCertificati
  | i_gasEnergiaRivenditore
  /-- c. 7: further operations identified by ministerial decree -/
  | decretoC7
  deriving DecidableEq, Repr

/-- @fonte tu_iva 64 5
Taxable investment gold, gold material and semi-finished products of purity
≥ 325/1000: the buyer pays if a taxable person in Italy; invoice without tax
marked «inversione contabile», completed by the buyer with rate and tax and
recorded in the art. 86 or 87 register within the month of receipt or at the
latest within fifteen days (for that month), and in the art. 88 register. -/
def reverseChargeOro (purezza : Nat) (oroInvestimento cessionarioSoggettoItalia : Bool) : Bool :=
  cessionarioSoggettoItalia && (oroInvestimento || purezza ≥ 325)

def giorniIntegrazioneReverseCharge : Nat := 15

/-- @fonte tu_iva 64 6
c. 5 also applies to a)–i) (a) not to services to a general contractor with all
works; d) not to art. 65 entities). -/
def reverseChargeC6 (o : OperazioneReverseCharge) (autorizzazioneUELogistica : Bool) : Bool :=
  match o with
  | .a_subappaltoEdile gen => !gen
  | .b_fabbricatiConOpzione | .c_serviziEdifici => true
  | .d_logistica art65 => !art65 && autorizzazioneUELogistica
  | .e_telefoniCellulari | .f_consoleTabletLaptopChip | .g_quoteEmissione
  | .h_altreUnitaCertificati | .i_gasEnergiaRivenditore => true
  | _ => false

/-- @fonte tu_iva 64 7
c. 5 also applies to operations identified by ministerial decrees under artt.
199, 199-bis, 199-ter (quick reaction) dir. 2006/112/CE, or by decree under
art. 17 c. 3 l. 400/1988 when an art. 395 derogation is needed.
@parziale the operations are listed by the decrees -/
def reverseChargeDecreto (individuataDaDecreto : Bool) : Bool := individuataDaDecreto

/-- @fonte tu_iva 64 8
c. 6 e)–i) apply to operations «fino al 31 dicembre 2026» (yyyymmdd). -/
def termineC6eI (o : OperazioneReverseCharge) (data : Nat) : Bool :=
  match o with
  | .e_telefoniCellulari | .f_consoleTabletLaptopChip | .g_quoteEmissione
  | .h_altreUnitaCertificati | .i_gasEnergiaRivenditore => data ≤ 20261231
  | _ => true

/-- @fonte tu_iva 64 10
c. 6 d) is effective only once the EU Council authorises an art. 395
derogation. -/
def efficaciaLogistica (autorizzazioneConsiglioUE : Bool) : Bool := autorizzazioneConsiglioUE

/-- Combined test: reverse charge applies (cc. 5–8, 10). -/
def reverseCharge (o : OperazioneReverseCharge) (cessionarioSoggettoItalia autorizzazioneUE : Bool)
    (data : Nat) : Bool :=
  cessionarioSoggettoItalia && termineC6eI o data &&
    match o with
    | .oro p inv => reverseChargeOro p inv cessionarioSoggettoItalia
    | .decretoC7 => true
    | _ => reverseChargeC6 o (efficaciaLogistica autorizzazioneUE)

theorem rc_cellulari_2027 : reverseCharge .e_telefoniCellulari true false 20270101 = false ∧
    reverseCharge .e_telefoniCellulari true false 20261231 = true := by decide

/-- @fonte tu_iva 64 9
Public administrations give, on request and in time, the data needed for
art. 395 derogation requests and art. 199-bis notices. -/
def obbligoCollaborazionePA (richiesta : Bool) : Bool := richiesta

/-- Facts on the logistics option of art. 64 cc. 11–14. -/
structure OpzioneLogistica where
  /-- both parties opted (also contractor/subcontractor) -/
  opzione : Bool
  /-- day the c. 12 notice was sent (effective from then, c. 13) -/
  giornoComunicazione : Giorno
  giornoOperazione : Giorno
  /-- years since the option (three-year term) -/
  anniDecorsi : Nat

/-- @fonte tu_iva 64 11
Pending c. 6 d), for logistics services the parties may opt for the customer
to pay the IVA in the supplier's name (supplier jointly liable; also
contractor/subcontractor); the supplier invoices (art. 72), the customer pays by
F24 without set-off by the art. 8 TU versamenti deadline of the month after the
invoice. -/
def debitoreLogistica (o : OpzioneLogistica) (logisticaEfficace : Bool) : Debitore :=
  if logisticaEfficace then .cessionario
  else if o.opzione && o.giornoOperazione ≥ o.giornoComunicazione && o.anniDecorsi < 3 then
    .committentePerContoPrestatore
  else .cedente

/-- @fonte tu_iva 64 12
The option lasts three years and is communicated by the customer on the
approved form. -/
def durataOpzioneLogisticaAnni : Nat := 3

/-- @fonte tu_iva 64 13
The option is exercised from the date the c. 12 notice is sent. -/
def opzioneLogisticaEfficace (giornoComunicazione giorno : Giorno) : Bool := giorno ≥ giornoComunicazione

/-- @fonte tu_iva 64 14
If the tax was not due, art. 115 c. 2 applies and the refund goes to the
customer if it proves payment; the customer is liable to the art. 31 c. 12
first-period TU sanzioni penalty, the supplier jointly. Returns (refund to
customer, supplier jointly liable for penalty). -/
def esitoNonDovuta (versamentoProvato : Bool) (impostaVersata : Euro) : Euro × Bool :=
  (if versamentoProvato then impostaVersata else 0, true)

/-!
@nonnormativo tu_iva 64 15 pure delegation to an Agenzia provvedimento of terms and procedures for c. 6 d) and cc. 10–14
-/

/-! ## Art. 65 — Split payment -/

/-- Recipients of art. 65. -/
inductive SoggettoSplit
  /-- c. 1: public administrations (art. 1 c. 2 l. 196/2009) not liable as buyers -/
  | pa
  /-- c. 2 a): national, regional, local public economic bodies, special
  companies, ASP -/
  | a_entePubblicoEconomico
  /-- c. 2 b): foundations with ≥ 70 % of endowment from PAs -/
  | b_fondazione (quotaPAPct : Nat)
  /-- c. 2 c): companies controlled (2359 c. 1 n. 2) directly by the Presidency
  or Ministries -/
  | c_controllataMinisteri
  /-- c. 2 d): companies controlled (2359 c. 1 n. 1) by PAs or a)–c), e) entities -/
  | d_controllataPA
  /-- c. 2 e): companies ≥ 70 % owned by PAs or a)–d) entities -/
  | e_partecipata (quotaPct : Nat)
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_iva 65 2
c. 1 also applies to a)–e), with the 70 % thresholds for b) and e). -/
def soggettoSplitC2 : SoggettoSplit → Bool
  | .a_entePubblicoEconomico | .c_controllataMinisteri | .d_controllataPA => true
  | .b_fondazione q | .e_partecipata q => q ≥ 70
  | _ => false

/-- Facts on a supply for split payment. -/
structure FattiSplit where
  soggetto : SoggettoSplit
  /-- the PA is the debtor under other IVA rules (e.g. reverse charge) -/
  debitoreAltroTitolo : Bool := false
  /-- c. 5: public bodies managing collective domain, for civic-use rights -/
  demanioCollettivoUsiCivici : Bool := false
  /-- c. 6: services whose fees bear withholding tax (final or art. 38 TU versamenti) -/
  compensiConRitenuta : Bool := false
  /-- c. 3: the EU art. 395 derogation is still in force -/
  derogaUEVigente : Bool := true

/-- @fonte tu_iva 65 1
For supplies to public administrations (l. 196/2009) that are not debtors
under IVA rules, the tax is in any case paid by them, as set by decree. -/
def splitPayment (f : FattiSplit) : Bool :=
  f.derogaUEVigente && !f.debitoreAltroTitolo && !f.demanioCollettivoUsiCivici &&
    !f.compensiConRitenuta && (f.soggetto == .pa || soggettoSplitC2 f.soggetto)

/-- @fonte tu_iva 65 3
The article applies until the EU art. 395 derogation expires (field
`derogaUEVigente` of `FattiSplit`). -/
def art65Vigente (scadenzaDeroga giorno : Giorno) : Bool := giorno ≤ scadenzaDeroga

/-- @fonte tu_iva 65 4
On the supplier's request, buyers must issue an attestation that they fall
under the article; suppliers holding it must apply split payment. -/
def obbligoSplitDaAttestazione (attestazioneRicevuta : Bool) : Bool := attestazioneRicevuta

/-- @fonte tu_iva 65 5
Not for public bodies managing collective domain, for civic-use rights. -/
def esclusoDemanioCollettivo (f : FattiSplit) : Bool := f.demanioCollettivoUsiCivici

/-- @fonte tu_iva 65 6
Not for services whose fees bear final income-tax withholding or the art. 38 TU
versamenti advance withholding. -/
def esclusoRitenute (f : FattiSplit) : Bool := f.compensiConRitenuta

/-! ## Art. 66 — Debitore per le operazioni intraunionali -/

/-- @fonte tu_iva 66 1
Tax on taxable intra-EU operations is owed by those making the supplies and
the intra-EU acquisitions. -/
def debitoreIntra (acquisto : Bool) : Debitore := if acquisto then .cessionario else .cedente

/-- @fonte tu_iva 66 2
For art. 8 c. 8 triangulation the designated buyer owes the tax, complying with
artt. 97, 98 and 101 c. 6. -/
def debitoreTriangolazione : Debitore := .cessionario

/-- @fonte tu_iva 66 3
Non-residents without stabile organizzazione: direct identification (art. 70)
or a resident representative (art. 64 c. 3); with only non-taxable or exempt
operations, representation may be limited to art. 97 invoicing and art. 101
c. 6 lists. -/
def rappresentanzaLimitata (soloOperazioniSenzaImposta : Bool) : Bool := soloOperazioniSenzaImposta

/-- @fonte tu_iva 66 4
For art. 16 c. 3 distance sales by an EU-resident supplier, obligations are
fulfilled directly (art. 70) or through a fiscal representative (art. 64 c. 3). -/
def adempimentoVenditaDistanza (identificatoArt70 rappresentante : Bool) : Bool :=
  identificatoArt70 || rappresentante

/-! ## Art. 67 — Importazioni -/

/-- @fonte tu_iva 67 1
Import tax is assessed, settled and collected per operation; disputes and
penalties follow the customs-duty rules (d.lgs. 141/2024). -/
def impostaPerOperazione (imposteImport : List Euro) : List Euro := imposteImport

/-- @fonte tu_iva 67 2
An importer who, without the conditions, declares the plafond at customs or
exceeds it is liable to the art. 32 c. 6 TU sanzioni penalty, unless a customs
crime. Returns whether the penalty applies. -/
def sanzioneImportPlafond (presuppostiMancanti oltreLimiti reatoDoganale : Bool) : Bool :=
  (presuppostiMancanti || oltreLimiti) && !reatoDoganale

/-- @fonte tu_iva 67 3
Tax on postal imports is paid as set by ministerial decree.
@parziale the procedure is in the decree -/
def impostaPostale (impostaDovuta : Euro) : Euro := impostaDovuta

/-- @fonte tu_iva 67 4
Art. 3 c. 4 entities may claim refund of import tax on goods shipped to another
member state, proving the intra-EU acquisition was taxed there. -/
def rimborsoImportEnte (impostaImport : Euro) (speditiAltroStato tassatiADestinazione : Bool) : Euro :=
  if speditiAltroStato && tassatiADestinazione then impostaImport else 0

/-- @fonte tu_iva 67 5
Imports of gold material and semi-finished products ≥ 325/1000 by Italian
taxable persons: tax assessed in the customs declaration (on attestation) is
paid by reverse charge, recording the customs document for the month of issue
in the art. 86/87 and art. 88 registers. -/
def importOroReverseCharge (purezza : Nat) (soggettoPassivoItalia : Bool) : Bool :=
  soggettoPassivoItalia && purezza ≥ 325

/-- @fonte tu_iva 67 6
c. 5 also applies to imports of the goods of art. 139 cc. 7 and 8. -/
def importArt139ReverseCharge (beniArt139c7c8 soggettoPassivoItalia : Bool) : Bool :=
  beniArt139c7c8 && soggettoPassivoItalia

/-- @fonte tu_iva 67 7
Supplies and imports of silver bars or grains of purity ≥ 900/1000 follow c. 5
and art. 64 c. 5 (reverse charge); both of those require the importer, or the
buyer, to be a taxable person in Italy. -/
def argentoReverseCharge (purezza : Nat) (lingottiOGrani soggettoPassivoItalia : Bool) : Bool :=
  lingottiOGrani && purezza ≥ 900 && soggettoPassivoItalia

end LeanLeggi.Codice.Iva
