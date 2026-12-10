import LeanLeggi.Codice.Iva.Art039_045
/-!
# TU IVA (D.Lgs. 10/2026), artt. 46–52: esportatori abituali, operazioni
assimilate, servizi internazionali, Vaticano e San Marino, tax free, altre
operazioni non imponibili
-/
namespace LeanLeggi.Codice.Iva
open LeanLeggi.Codice

/-! ## Art. 46 — Condizioni per gli acquisti in sospensione -/

/-- Facts for the habitual-exporter status. -/
structure FattiEsportatoreAbituale where
  /-- exports under art. 45 c. 1 a)–c) recorded in the previous year -/
  esportazioniAnnoPrecedente : Euro
  /-- volume d'affari (art. 62) of the previous year, excluding supplies of goods
  in transit or in customs-supervised places and art. 72 c. 7 operations -/
  volumeAffariRettificato : Euro
  /-- mobile option: exports and volume of the previous twelve months -/
  esportazioni12Mesi : Euro
  volumeAffari12Mesi : Euro
  /-- activity started less than twelve months ago (excluded from the mobile option) -/
  attivitaDaMenoDi12Mesi : Bool
  sceltaMobile : Bool

/-- @fonte tu_iva 46 1 a
Exports «superiore al 10 per cento del volume d'affari» of the previous year
(adjusted); or, by choice and unless activity is younger than twelve months,
month by month over the previous twelve months. -/
def esportatoreAbituale (f : FattiEsportatoreAbituale) : Bool :=
  if f.sceltaMobile && !f.attivitaDaMenoDi12Mesi then
    f.esportazioni12Mesi * 10 > f.volumeAffari12Mesi
  else f.esportazioniAnnoPrecedente * 10 > f.volumeAffariRettificato

/-- Facts on a declaration of intent. -/
structure DichiarazioneIntento where
  /-- on the approved form, sent electronically, receipt with protocol number -/
  trasmessaConRicevuta : Bool
  /-- protocol number shown on the supplier's invoice or in the customs declaration -/
  protocolloIndicato : Bool

/-- @fonte tu_iva 46 1 b
The intent must result from a declaration on the approved form, sent
electronically (receipt with protocol, may cover several operations); its
protocol must be shown on the invoices or, by the importer, in the customs
declaration (customs checks it on the Agenzia's database). -/
def dichiarazioneValida (d : DichiarazioneIntento) : Bool :=
  d.trasmessaConRicevuta && d.protocolloIndicato

/-! ## Art. 47 — Limite degli acquisti in sospensione -/

/-- @fonte tu_iva 47 1
Purchases and imports without tax in each year up to the total of art. 45 c. 1
a)–c), art. 48 and art. 49 operations and intra-EU supplies recorded (art. 86)
in the previous calendar year; or month by month, those recorded in the
previous twelve months. Returns the plafond available. -/
def plafondArt47 (esportazioniAC art48 art49 cessioniIntra : Euro) : Euro :=
  esportazioniAC + art48 + art49 + cessioniIntra

def acquistoInSospensione (f : FattiEsportatoreAbituale) (d : DichiarazioneIntento)
    (plafond giaUtilizzato importo : Euro) : Bool :=
  esportatoreAbituale f && dichiarazioneValida d && giaUtilizzato + importo ≤ plafond

/-! ## Art. 48 — Operazioni assimilate alle esportazioni -/

/-- Facts on a ship for art. 48. -/
structure Nave where
  /-- voyages on the high seas, and total voyages, in the previous year (or the
  current year on first use) -/
  viaggiAltoMare : Nat
  viaggiTotali : Nat
  commercialeOPesca : Bool
  /-- coastal fishing, rescue or assistance at sea, or demolition -/
  pescaCostieraSoccorsoDemolizione : Bool
  /-- pleasure craft under d.lgs. 171/2005 -/
  diporto : Bool

/-- @fonte tu_iva 48 3
A ship is used for high-seas navigation if more than 70 % of its voyages in
the previous year (or, on first use, in the current year) are on the high
seas (a voyage between two ports passing the territorial-waters limit). The
operator attests it by electronic declaration (protocol on the invoices or
customs declaration); provisional percentages are checked at year end. -/
def altoMare (n : Nave) : Bool := n.viaggiAltoMare * 100 > n.viaggiTotali * 70

/-- Operations of art. 48 c. 1. -/
inductive OperazioneArt48
  /-- a) high-seas commercial or fishing ships; coastal fishing, rescue, demolition ships; not pleasure craft -/
  | a_navi (n : Nave)
  /-- b) navy ships of artt. 239, 243 d.lgs. 66/2010 -/
  | b_naviMilitari
  /-- c) aircraft and satellites to State bodies -/
  | c_aeromobiliStato
  /-- d) aircraft to airlines mainly doing international transport -/
  | d_aeromobiliCompagnie (prevalentementeInternazionale : Bool)
  /-- e) engines, parts, equipment, fuel and provisions for a)–d) craft; no
  ship's stores for coastal fishing -/
  | e_dotazioniRifornimenti (perMezzoQualificato provvisteBordoPescaCostiera : Bool)
  /-- f) building, repair, hire etc. services for a)–d) craft; demolition for a)–c) -/
  | f_serviziCostruzione (perMezzoQualificato : Bool)
  /-- g) other services for the needs of a), b), d) craft and their cargo -/
  | g_altriServizi (perMezzoQualificato : Bool)

/-- @fonte tu_iva 48 1
Assimilated to exports (if not in art. 45): a)–g). -/
def assimilataEsportazione : OperazioneArt48 → Bool
  | .a_navi n => !n.diporto && ((altoMare n && n.commercialeOPesca) || n.pescaCostieraSoccorsoDemolizione)
  | .b_naviMilitari | .c_aeromobiliStato => true
  | .d_aeromobiliCompagnie p => p
  | .e_dotazioniRifornimenti q pc => q && !pc
  | .f_serviziCostruzione q | .g_altriServizi q => q

/-- @fonte tu_iva 48 2
The art. 45 c. 2 plafond applies, on the total of c. 1 operations, to purchases
of goods (not buildings or building land) and services made in the business's
own activity. -/
def acquistoPlafondArt48 (fabbricatoOArea attivitaPropria : Bool) : Bool :=
  !fabbricatoOArea && attivitaPropria

/-! ## Art. 49 — Servizi internazionali -/

/-- Non-taxable international services of art. 49 c. 1. -/
inductive ServizioInternazionale
  /-- a) passenger transport partly in Italy and partly abroad under one contract -/
  | a_trasportoPersoneMisto
  /-- b) transport of goods for export, transit, inward processing, or import
  when its price is in the art. 33 c. 1 base; `committenteQualificato` = c. 3 -/
  | b_trasportoBeni (committenteQualificato : Bool)
  /-- c) hire of ships, aircraft, vehicles, wagons, containers for a) or b) transport -/
  | c_noleggiMezzi
  /-- d) forwarding for such transport; customs services -/
  | d_spedizione
  /-- e) ancillary forwarding services, if in the art. 33 base -/
  | e_accessoriSpedizioni
  /-- f) loading, unloading, storage etc. on export/transit/import goods -/
  | f_movimentazione
  /-- g) port, airport, border-rail services; maritime agents -/
  | g_portualiAeroportuali
  /-- h) intermediation on import/export/transit, international transport, c)
  hires, operations outside the EU; export licences -/
  | h_intermediazione
  /-- i) intermediation for travel agencies (art. 141) on services outside the EU -/
  | i_agenzieViaggio
  /-- l) usual handling in customs warehouses -/
  | l_manipolazioniDepositi
  /-- m) processing of foreign goods not yet imported, or of goods to be
  exported by or for the supplier or the non-resident customer -/
  | m_trattamenti
  /-- n) services of export consortia (art. 13 l. 240/1981) to members -/
  | n_consorziExport
  deriving DecidableEq, Repr

/-- @fonte tu_iva 49 1
The services a)–n) are non-taxable (b) subject to c. 3; for imports the
connected price must be in the art. 33 c. 1 base: an input `inBaseArt33`). -/
def servizioInternazionaleNonImponibile (s : ServizioInternazionale) (relativoImport inBaseArt33 : Bool) : Bool :=
  (!relativoImport || inBaseArt33) &&
    match s with
    | .b_trasportoBeni q => q
    | _ => true

/-- Customers of a goods-transport service, art. 49 c. 3. -/
inductive CommittenteTrasporto
  | esportatore | titolareTransito | importatore | destinatario | spedizioniere | altro
  deriving DecidableEq, Repr

/-- @fonte tu_iva 49 3
b) excludes transport services rendered to persons other than the exporter,
the transit holder, the importer, the consignee or the forwarder of c. 1 d),
even through intermediaries. -/
def committenteQualificato (c : CommittenteTrasporto) : Bool := c != .altro

/-- @fonte tu_iva 49 2
The art. 45 c. 2 plafond applies, on the total of c. 1 operations, to purchases
of goods (not buildings or building land) and services in the business's own
activity. -/
def acquistoPlafondArt49 (fabbricatoOArea attivitaPropria : Bool) : Bool :=
  !fabbricatoOArea && attivitaPropria

/-! ## Art. 50 — Vaticano e San Marino -/

/-- @fonte tu_iva 50 1
Artt. 45–49 apply to supplies transported or delivered into the Vatican City
(and the extraterritorial areas of the 1930 customs convention) or San
Marino, and connected services, under ministerial decrees based on agreements.
@parziale procedures are in the decrees -/
def regimeVaticanoSanMarino (consegnaInVaticanoOSanMarino modalitaDMRispettate : Bool) : Regime :=
  if consegnaInVaticanoOSanMarino && modalitaDMRispettate then .nonImponibile else .imponibile

/-- @fonte tu_iva 50 2
Goods introduced into Italy from the Vatican or San Marino: the taxpayer
introducing them (or on whose behalf) pays the tax under art. 64 c. 2. -/
def debitoreIntroduzioneSanMarino : String := "contribuente che effettua l'introduzione (art. 64 c. 2)"

/-- @fonte tu_iva 50 3
Foreign goods bound for San Marino: customs holds the IVA on deposit and
refunds it to San Marino after the goods enter its territory. Returns the
amount refunded to San Marino. -/
def rimborsoSanMarino (impostaInDeposito : Euro) (introdottiInSanMarino : Bool) : Euro :=
  if introdottiInSanMarino then impostaInDeposito else 0

/-! ## Art. 51 — Tax free shopping -/

/-- Facts on a tax-free sale to a non-EU traveller. Months counted from the
month of the operation. -/
structure TaxFree where
  /-- total amount including IVA -/
  importoIvato : Euro
  usoPersonale : Bool
  fatturaEmessa : Bool
  /-- months after the operation in which goods left the EU -/
  meseUscita : Option Nat
  /-- months after the operation in which the stamped invoice came back -/
  meseRestituzione : Option Nat

/-- @fonte tu_iva 51 1
Sales over 70 euro (IVA included) for personal use to non-EU travellers may be
made without tax, if invoiced, the goods leave the EU by the third month after
the operation, and the stamped invoice copy comes back by the sixth month;
otherwise the supplier regularises under art. 92 c. 1 within one month of that
deadline. Returns (sale without tax allowed, regularisation due). -/
def taxFreeSenzaImposta (t : TaxFree) : Bool × Bool :=
  let ammessa := t.importoIvato > 7000 && t.usoPersonale && t.fatturaEmessa
  let rispettata := (t.meseUscita.map (fun m => decide (m ≤ 3))).getD false &&
    (t.meseRestituzione.map (fun m => decide (m ≤ 6))).getD false
  (ammessa, ammessa && !rispettata)

/-- Deadline (months after the operation) for regularisation under 51 c. 1. -/
def meseRegolarizzazioneTaxFree : Nat := 6 + 1

/-- @fonte tu_iva 51 2
If the supplier charged the tax, the buyer gets a refund of the tax paid if the
goods leave the EU by the third month and the stamped invoice is returned by
the sixth; the supplier refunds and recovers it as a variation in the art. 88
register. The refund concerns «le cessioni di cui al comma 1», so the c. 1
conditions on the sale (over 70 euro IVA included, personal or family use)
must hold too. Returns the refund. -/
def rimborsoTaxFree (t : TaxFree) (impostaPagata : Euro) : Euro :=
  if t.importoIvato > 7000 && t.usoPersonale &&
     (t.meseUscita.map (fun m => decide (m ≤ 3))).getD false && (t.meseRestituzione.map (fun m => decide (m ≤ 6))).getD false then
    impostaPagata else 0

/-- @fonte tu_iva 51 3
Refunds may be made by intermediaries registered as payment institutions
(art. 114-septies TUB). -/
def intermediarioRimborsoAmmesso (iscrittoAlbo114septies : Bool) : Bool := iscrittoAlbo114septies

/-! ## Art. 52 — Altre operazioni non imponibili -/

/-- Beneficiaries of art. 52 c. 1. -/
inductive BeneficiarioArt52
  /-- a) diplomatic and consular missions and staff, with reciprocity -/
  | a_diplomatici (reciprocita : Bool) (beneficiarioEffettivoDiverso : Bool)
  /-- b) NATO commands and headquarters, institutional functions -/
  | b_nato
  /-- c) armed forces of other member states in a CSDP effort -/
  | c_forzeArmateUE
  /-- d) supplies to another member state for armed forces of a third member
  state in a CSDP effort -/
  | d_forzeArmateAltroStato
  /-- e) EU, Euratom, ECB, EIB and protocol 7 bodies, without distortion of
  competition, within the protocol's limits -/
  | e_istituzioniUE (entroLimitiProtocollo : Bool)
  /-- f) Commission and EU agencies for COVID-19 tasks, unless resold for
  consideration -/
  | f_covidUE (rivendutiOnerosamente : Bool)
  /-- g) UN and its specialised agencies -/
  | g_onu
  /-- h) European University Institute and European School of Varese -/
  | h_iueVarese
  /-- i) other recognised international bodies, within their conventions -/
  | i_altriOrganismi (entroLimitiConvenzione : Bool)

/-- @fonte tu_iva 52 1
Supplies to the listed beneficiaries are non-taxable and assimilated to artt.
45, 48 and 49. -/
def nonImponibileArt52Base : BeneficiarioArt52 → Bool
  | .a_diplomatici r _ => r
  | .b_nato | .c_forzeArmateUE | .d_forzeArmateAltroStato | .g_onu | .h_iueVarese => true
  | .e_istituzioniUE l | .i_altriOrganismi l => l
  | .f_covidUE riv => !riv

/-- @fonte tu_iva 52 2
For a), e), g), h), i) only operations «di importo superiore ad euro 300»; for
a) not if the beneficiary is someone else; for excise goods the 300 euro limit
does not apply and non-taxability follows the excise exemption. -/
def nonImponibileArt52 (b : BeneficiarioArt52) (importo : Euro) (accisa esenzioneAccisa : Bool) : Bool :=
  nonImponibileArt52Base b &&
    (match b with
     | .a_diplomatici _ diverso => !diverso
     | _ => true) &&
    (match b with
     | .a_diplomatici _ _ | .e_istituzioniUE _ | .g_onu | .h_iueVarese | .i_altriOrganismi _ =>
         if accisa then esenzioneAccisa else importo > 30000
     | _ => true)

theorem soglia300 : nonImponibileArt52 .g_onu 30000 false false = false ∧
    nonImponibileArt52 .g_onu 30001 false false = true := by decide

/-- @fonte tu_iva 52 3
Treaty provisions on turnover taxes refer to IVA. -/
def impostaCifraAffariNeiTrattati : String := "imposta sul valore aggiunto"

/-- @fonte tu_iva 52 4
f) and the related import relief of art. 44 c. 1 c) apply from 1 January 2021;
operations taxed before l. 215/2021 entered into force are made non-taxable by
art. 92 credit notes. Dates as yyyymmdd. Returns (non-taxable, credit note due). -/
def covidUEApplicabile (dataOperazione : Nat) (giaAssoggettataPrimaL215 : Bool) : Bool × Bool :=
  let ok := dataOperazione ≥ 20210101
  (ok, ok && giaAssoggettataPrimaL215)

end LeanLeggi.Codice.Iva
