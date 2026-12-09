import LeanLeggi.Codice.Iva.Art001_010
/-!
# TU IVA (D.Lgs. 10/2026), artt. 11–23: importazioni, buoni-corrispettivo,
territorialità
-/
namespace LeanLeggi.Codice.Iva
open LeanLeggi.Codice

/-! ## Art. 11 — Importazioni -/

/-- Customs operations of art. 11 c. 1. -/
inductive OperazioneDoganale
  | a_liberaPratica
  | b_perfezionamentoAttivo223
  /-- c) temporary admission for re-export as such; `esenzioneTotaleDazi` = it
  enjoys full relief from import duties -/
  | c_ammissioneTemporanea (esenzioneTotaleDazi : Bool)
  /-- d) release for consumption of goods from Athos, Canaries, Åland, French
  art. 349/355 territories, Campione d'Italia, Lake Lugano waters -/
  | d_immissioneConsumoTerritoriEsclusi
  | altra
  deriving DecidableEq, Repr

/-- @fonte tu_iva 11 1
Imports: operations a)–d) on goods brought into Italy that originate outside
the EU and are not already in free circulation in another member state, or
that come from the territories excluded by art. 2. -/
def importazione (originariExtraUE giaLiberaPraticaUE daTerritorioEscluso : Bool)
    (op : OperazioneDoganale) : Bool :=
  ((originariExtraUE && !giaLiberaPraticaUE) || daTerritorioEscluso) &&
    match op with
    | .a_liberaPratica | .b_perfezionamentoAttivo223 | .d_immissioneConsumoTerritoriEsclusi => true
    | .c_ammissioneTemporanea esente => !esente
    | .altra => false

/-- @fonte tu_iva 11 2
Re-imports after outward processing and re-introductions of goods previously
exported outside the EU are also taxable. -/
def reimportazioneTassata (reimportazionePerfezionamentoPassivo reintroduzione : Bool) : Bool :=
  reimportazionePerfezionamentoPassivo || reintroduzione

/-- @fonte tu_iva 11 3
For c. 1 a) imports, payment is suspended for goods to be transferred to
another member state (possibly after the manipulations of annex 71-03 reg.
2015/2446, authorised in advance by customs). -/
def sospensioneImportazione (op : OperazioneDoganale) (destinatiAltroStatoUE
    manipolazioniAutorizzateOAssenti : Bool) (requisitiC4 : Bool) : Bool :=
  op == .a_liberaPratica && destinatiAltroStatoUE && manipolazioniAutorizzateOAssenti && requisitiC4

/-- @fonte tu_iva 11 4
To get the suspension the importer gives its VAT number, the customer's VAT
number in the other state and, on request, documents proving the transfer. -/
def requisitiSospensione (partitaIva idCessionarioUE : Bool) (richiestaDocumentazione documentazione : Bool) : Bool :=
  partitaIva && idCessionarioUE && (!richiestaDocumentazione || documentazione)

/-- Facts on the guarantee of art. 11 c. 5. -/
structure CauzioneImport where
  impostaSospesa : Euro
  documentazioneRichiesta : Bool
  /-- AEO authorisation (art. 38 reg. 952/2013) or exempted under art. 51 annex 1 d.lgs. 141/2024 -/
  esonerato : Bool
  /-- days from release to receipt of the documents (`none` = not received) -/
  giorniArrivoDocumentazione : Option Nat
  documentazioneProbante : Bool

/-- @fonte tu_iva 11 5
Customs may demand a guarantee «pari all'importo dell'imposta sospesa» when
documents are requested (not from AEO or exempted persons); it is forfeited
if the documents do not arrive «entro quarantacinque giorni dallo svincolo» or
do not prove the transfer. Returns (max guarantee, forfeited?). -/
def cauzione (c : CauzioneImport) : Euro × Bool :=
  let importo := if c.documentazioneRichiesta && !c.esonerato then c.impostaSospesa else 0
  let incamerata := importo > 0 &&
    (match c.giorniArrivoDocumentazione with
     | none => true
     | some g => g > 45 || !c.documentazioneProbante)
  (importo, incamerata)

/-! ## Artt. 12–14 — Buoni-corrispettivo -/

/-- @fonte tu_iva 12 1
A voucher is an instrument that must be accepted as (part) consideration for
goods or services and indicates the goods/services or the potential
suppliers, including its general conditions of use. -/
def buonoCorrispettivo (obbligoAccettazione indicaBeniOFornitori : Bool) : Bool :=
  obbligoAccettazione && indicaBeniOFornitori

inductive TipoBuono | monouso | multiuso
  deriving DecidableEq, Repr

/-- @fonte tu_iva 13 1
Single-purpose if, at issue, the VAT treatment of the underlying supply is
known. -/
def tipoBuono (disciplinaNotaAllEmissione : Bool) : TipoBuono :=
  if disciplinaNotaAllEmissione then .monouso else .multiuso

/-- @fonte tu_iva 14 1
Multi-purpose if, at issue, the VAT treatment is not known (complement of
13 c. 1). -/
theorem multiuso_se_ignota : tipoBuono false = .multiuso := rfl

/-- @fonte tu_iva 13 2
Each transfer of a single-purpose voucher before the supply «costituisce
effettuazione di detta cessione o prestazione». -/
def trasferimentoEffettuaOperazione : TipoBuono → Bool
  | .monouso => true
  | .multiuso => false

/-- @fonte tu_iva 14 2
Transfers of a multi-purpose voucher before its acceptance are not the
supply. -/
theorem multiuso_trasferimento : trasferimentoEffettuaOperazione .multiuso = false := rfl

/-- @fonte tu_iva 13 3
If the supply is made by someone other than the issuer, it is relevant and
is deemed made to the issuer of the single-purpose voucher. -/
def destinatarioPrestazioneMonouso (fornitoreDiversoDallEmittente : Bool) : String :=
  if fornitoreDiversoDallEmittente then "emittente del buono" else "cliente"

/-- @fonte tu_iva 14 3
The supply is effected on the events of art. 24, taking the acceptance of the
voucher as payment. Returns the day of the triggering payment event. -/
def momentoMultiuso (giornoAccettazione : Giorno) (altroEventoArt24 : Option Giorno) : Giorno :=
  match altroEventoArt24 with
  | some g => min g giornoAccettazione
  | none => giornoAccettazione

/-- @fonte tu_iva 14 4
For transfers of a multi-purpose voucher other than between the final
supplier and the customer, distribution and similar services are separately
taxable. -/
def distribuzioneRilevante (traFornitoreECliente : Bool) : Bool := !traFornitoreECliente

/-! ## Art. 15 — Territorialità delle cessioni di beni -/

/-- Kinds of goods for art. 15. -/
inductive BeneArt15
  | immobile (inItalia : Bool)
  /-- movable goods: Union goods or under inward processing / temporary
  admission, existing in Italy -/
  | mobile (esistenteInItalia unionaleOPerfezionamento : Bool)
  /-- movable goods shipped from another member state and installed or
  assembled in Italy by the supplier -/
  | mobileInstallato
  deriving DecidableEq, Repr

/-- @fonte tu_iva 15 1
Supplies (other than cc. 2 and 3) are in Italy if they concern immovables
there, Union movables (or under inward processing / temporary admission)
existing there, or goods from another state installed there by the supplier. -/
def cessioneInItalia : BeneArt15 → Bool
  | .immobile i => i
  | .mobile e u => e && u
  | .mobileInstallato => true

/-- @fonte tu_iva 15 2
Supplies on board ships, aircraft or trains during the EU part of passenger
transport are in Italy «se il luogo di partenza del trasporto è ivi situato». -/
def cessioneABordoInItalia (parteInUE partenzaInItalia : Bool) : Bool :=
  parteInUE && partenzaInItalia

/-- Facts on a supply of gas, electricity, heat or cold through networks. -/
structure CessioneEnergia where
  /-- the buyer is a taxable reseller: main activity is resale and own
  consumption negligible -/
  rivenditore : Bool
  cessionarioStabilitoInItalia : Bool
  /-- part used or consumed in Italy -/
  usataInItalia : Euro
  /-- part not actually used by the buyer -/
  nonUsata : Euro
  /-- the purchase is made by an Italian-domiciled person for a foreign
  stabile organizzazione -/
  perStabileOrganizzazioneEstera : Bool

/-- @fonte tu_iva 15 3 a
Supply to a taxable reseller established in Italy is in Italy (reseller:
resale is the main activity and own consumption negligible). -/
def energiaRivenditore (c : CessioneEnergia) : Bool := c.rivenditore && c.cessionarioStabilitoInItalia

/-- @fonte tu_iva 15 3 b
To other buyers, in Italy for the part used or consumed in Italy; the part
not used is in Italy if the buyer (also non-business) is established in Italy,
except purchases for foreign stabili organizzazioni. Returns the amount of the
supply located in Italy. -/
def energiaInItalia (c : CessioneEnergia) (totale : Euro) : Euro :=
  if c.rivenditore then (if c.cessionarioStabilitoInItalia then totale else 0)
  else c.usataInItalia +
    (if c.cessionarioStabilitoInItalia && !c.perStabileOrganizzazioneEstera then c.nonUsata else 0)

/-! ## Art. 16 — Territorialità delle operazioni intraunionali -/

/-- @fonte tu_iva 16 1
Intra-EU acquisitions are in Italy if the goods, originating in or released
into free circulation in another member state, are shipped from there into
Italy. -/
def acquistoIntraInItalia (beniUnionali speditiDaAltroStatoInItalia : Bool) : Bool :=
  beniUnionali && speditiDaAltroStatoInItalia

/-- @fonte tu_iva 16 2
Also in Italy when the buyer is taxable here (Italian VAT number used),
unless it is proved that the acquisition was taxed in the destination state;
no tax is due on goods shipped to another state and supplied there to a
designated taxable person (triangulation). Returns (in Italy, tax payable). -/
def acquistoIntraNumeroItaliano (acquirenteSoggettoInItalia tassatoNelloStatoDestinazione
    triangolazioneConDesignazione : Bool) : Bool × Bool :=
  let inItalia := acquirenteSoggettoInItalia && !tassatoNelloStatoDestinazione
  (inItalia, inItalia && !triangolazioneConDesignazione)

/-- Facts on the 10,000 euro threshold (artt. 16 c. 4, 23 cc. 2–3), net of IVA,
EU-wide B2C TBE services and intra-EU distance sales. -/
structure SogliaDiecimila where
  stabilitoInUnSoloStato : Bool
  ammontareAnnoPrecedente : Euro
  ammontareAnnoInCorso : Euro
  opzione : Bool

/-- The common test: «non ha superato nell'anno solare precedente l'importo di
10.000 euro e fino a quando, nell'anno in corso, tale limite non è superato». -/
def sottoSoglia (s : SogliaDiecimila) : Bool :=
  s.stabilitoInUnSoloStato && s.ammontareAnnoPrecedente ≤ 1000000 &&
    s.ammontareAnnoInCorso ≤ 1000000 && !s.opzione

/-- @fonte tu_iva 16 4
c. 3 does not apply if the supplier is established in another member state
and a)–c) hold jointly (single establishment, 10,000 euro threshold, no option).
The threshold aggregates the B2C services «di cui all'articolo 23, comma 2,
lettera b)» and intra-EU distance sales. -/
def soglia16c4 (cedenteAltroStato : Bool) (s : SogliaDiecimila) : Bool :=
  cedenteAltroStato && sottoSoglia s

/-- @fonte tu_iva 16 3
Intra-EU distance sales from another member state are in Italy if the arrival
is in Italy, «in deroga all'articolo 15», save c. 4. -/
def venditaDistanzaInItalia (arrivoInItalia : Bool) (esclusaC4 : Bool) : Bool :=
  arrivoInItalia && !esclusaC4

/-- @fonte tu_iva 16 5
Distance sales of goods imported into another member state are in Italy if
arrival is in Italy; those imported into Italy with arrival in Italy only if
declared under the special scheme of art. 151. -/
def venditaDistanzaImportInItalia (importatiInItalia arrivoInItalia dichiarataArt151 : Bool) : Bool :=
  arrivoInItalia && (!importatiInItalia || dichiarataArt151)

/-! ## Art. 17 — Territorialità delle prestazioni di servizi (regola generale) -/

/-- Facts on the customer for services. -/
structure FattiCommittente where
  /-- c. 2 a): carries on a business, art or profession (a natural person only
  when acting as such) -/
  esercenteAttivita : Bool
  /-- c. 2 b): art. 3 c. 4 entity, even outside its commercial activity -/
  enteArt3c4 : Bool
  /-- c. 2 c): non-taxable entity identified for VAT -/
  enteIdentificato : Bool

/-- @fonte tu_iva 17 2
Taxable persons for place-of-supply purposes: a) businesses and
professionals (natural persons only when acting as such); b) art. 3 c. 4
entities, also outside their commercial activity; c) non-taxable entities
identified for VAT. -/
def committenteSoggettoPassivo (c : FattiCommittente) : Committente :=
  if c.esercenteAttivita || c.enteArt3c4 || c.enteIdentificato then .soggettoPassivo
  else .nonSoggettoPassivo

/-- @fonte tu_iva 17 1
General rule: in Italy a) B2B if the customer is established in Italy;
b) B2C if the supplier is established in Italy. -/
def servizioInItaliaGenerale (c : Committente) (committenteStabilitoInItalia
    prestatoreStabilitoInItalia : Bool) : Bool :=
  match c with
  | .soggettoPassivo => committenteStabilitoInItalia
  | .nonSoggettoPassivo => prestatoreStabilitoInItalia

/-! ## Art. 18 — Prestazioni particolari (deroghe a 17 c. 1) -/

/-- Services of art. 18 c. 1 with their connecting fact. -/
inductive ServizioArt18
  /-- a) services on immovables (also appraisals, agency, hotel accommodation,
  camping, rights of use, works coordination) -/
  | a_immobile (immobileInItalia : Bool)
  /-- b) passenger transport: km in Italy and total km -/
  | b_trasportoPasseggeri (kmItalia kmTotali : Nat)
  /-- c) restaurant and catering other than on board -/
  | c_ristorazione (eseguitaInItalia : Bool)
  /-- d) restaurant on board in the EU part of passenger transport -/
  | d_ristorazioneABordo (parteUE partenzaInItalia : Bool)
  /-- e) short-term hire of means of transport -/
  | e_noleggioBreve (messoADisposizioneInItalia utilizzatoInUE messoADisposizioneExtraUE
      utilizzatoInItalia : Bool)

/-- @fonte tu_iva 18 1
Place of the services a)–e), whoever the customer. Returns the fraction
(num, den) of the service located in Italy (b) is pro rata of the distance). -/
def quotaInItaliaArt18 : ServizioArt18 → Int × Int
  | .a_immobile i => if i then (1, 1) else (0, 1)
  | .b_trasportoPasseggeri km tot => (km, max tot 1)
  | .c_ristorazione e => if e then (1, 1) else (0, 1)
  | .d_ristorazioneABordo p r => if p && r then (1, 1) else (0, 1)
  | .e_noleggioBreve mI uUE mExtra uI =>
      if (mI && uUE) || (mExtra && uI) then (1, 1) else (0, 1)

/-! ## Art. 19 — Servizi culturali, artistici, sportivi ecc. -/

/-- Facts on a cultural, artistic, sporting... service. -/
structure ServizioCulturale where
  committente : Committente
  /-- admission to events (and ancillary services connected with admission) -/
  accesso : Bool
  svoltaInItalia : Bool
  /-- streamed or otherwise made virtually available -/
  virtuale : Bool
  committenteDomiciliatoOResidenteInItalia : Bool

/-- @fonte tu_iva 19 1 a
B2C: cultural etc. services, organisers' services and ancillary services, and
admission, are in Italy if physically carried out there; if streamed or
virtual, if the customer is domiciled (or resident without foreign domicile)
in Italy. -/
def culturaleB2C (s : ServizioCulturale) : Bool :=
  if s.virtuale then s.committenteDomiciliatoOResidenteInItalia else s.svoltaInItalia

/-- @fonte tu_iva 19 1 b
B2B admission to events, and connected ancillary services, is in Italy when
the event takes place there; not when attendance is virtual (then the general
rule of art. 17 applies). Returns `none` when art. 17 governs. -/
def culturaleB2B (s : ServizioCulturale) : Option Bool :=
  if s.accesso && !s.virtuale then some s.svoltaInItalia else none

/-! ## Art. 20 — Prestazioni B2C particolari -/

/-- Services of art. 20 c. 1 (to non-taxable customers). -/
inductive ServizioArt20
  /-- a) intermediation in the name and for the account of the customer -/
  | a_intermediazione (operazioneSottostanteInItalia : Bool)
  /-- b) non-intra-EU goods transport, pro rata of distance -/
  | b_trasportoBeni (kmItalia kmTotali : Nat)
  /-- c) intra-EU goods transport -/
  | c_trasportoIntraUE (inizioInItalia : Bool)
  /-- d) work on movables, appraisals, ancillary transport services -/
  | d_lavorazioni (eseguitaInItalia : Bool)
  /-- e) long-term hire of transport other than pleasure boats -/
  | e_noleggioLungo (committenteDomiciliatoInItalia utilizzatoInUE committenteExtraUE
      utilizzatoInItalia : Bool)
  /-- f) long-term hire of pleasure boats -/
  | f_noleggioDiporto (messaADisposizioneInItalia prestatoreStabilitoInItalia utilizzataInUE
      messaADisposizioneExtraUEDaPrestatoreLi utilizzataInItalia
      messaADisposizioneAltroStatoDaStabilimento : Bool)
      (committenteDomiciliatoInItalia committenteExtraUE : Bool)

/-- Rule e) of art. 20, reused by f) third period. -/
def regolaNoleggioLungo (domIt utUE extra utIt : Bool) : Bool :=
  (domIt && utUE) || (extra && utIt)

/-- @fonte tu_iva 20 1
B2C services a)–f) located in Italy, «in deroga» to art. 17 c. 1 b). Returns
the fraction in Italy (b) is pro rata). For f): in Italy if made available
in Italy by a supplier established there and used in the EU; if made
available outside the EU by a supplier established there, when used in Italy;
if made available in a state other than the supplier's, rule e). -/
def quotaInItaliaArt20 : ServizioArt20 → Int × Int
  | .a_intermediazione s => if s then (1, 1) else (0, 1)
  | .b_trasportoBeni km tot => (km, max tot 1)
  | .c_trasportoIntraUE i => if i then (1, 1) else (0, 1)
  | .d_lavorazioni e => if e then (1, 1) else (0, 1)
  | .e_noleggioLungo d u x i => if regolaNoleggioLungo d u x i then (1, 1) else (0, 1)
  | .f_noleggioDiporto mI pI uUE mExtra uI altroStato dom extra =>
      let dentro :=
        if altroStato then regolaNoleggioLungo dom uUE extra uI
        else (mI && pI && uUE) || (mExtra && uI)
      if dentro then (1, 1) else (0, 1)

/-! ## Art. 21 — Imbarcazioni da diporto -/

/-- @fonte tu_iva 21 1
Hire of pleasure boats (artt. 18 c. 1 e), 20 c. 1 f)) is located outside the
EU when actual use and enjoyment outside the EU is proved by adequate means
(set by the Agenzia delle entrate). Returns whether the service stays located
by artt. 18/20. -/
def diportoLocalizzatoUE (provaUtilizzoExtraUE : Bool) : Bool := !provaUtilizzoExtraUE

/-- @fonte tu_iva 21 2
c. 1 applies to operations effected from 1 November 2020 (dates as
yyyymmdd). -/
def art21c1Applicabile (dataOperazione : Nat) : Bool := dataOperazione ≥ 20201101

/-- Facts on the user's declaration of art. 21 c. 3. -/
structure DichiarazioneDiporto where
  /-- declared share of use in the EU (percent) -/
  percentualeDichiarata : Nat
  /-- actual share at the end of the calendar year (percent) -/
  percentualeEffettiva : Nat
  /-- the share was declared provisionally on expected use -/
  provvisoria : Bool
  /-- the declaration was false -/
  mendace : Bool
  /-- the supplier checked the filing electronically before supplying -/
  riscontroPrestatore : Bool
  presentata : Bool

/-- @fonte tu_iva 21 3
Provisional declarations are checked at year-end and supplemented «entro il
primo mese dell'anno successivo»; the supplier issues an art. 92 variation note
without penalties or interest. For a false declaration the office recovers
from the user the difference between tax due on actual EU use and tax
invoiced, imposes the art. 32-bis TU sanzioni penalty and legal-rate
interest. A supplier who did not check the filing is liable for the tax on
actual EU use. Returns (variation: extra(+)/less(−) tax, amount recovered from
the user, supplier liable?). Penalty and interest are external. -/
def esitoDichiarazioneDiporto (d : DichiarazioneDiporto) (corrispettivo : Euro) (aliquotaPct : Int) :
    Euro × Euro × Bool :=
  let dovuta := imposta (corrispettivo * d.percentualeEffettiva / 100) aliquotaPct
  let fatturata := imposta (corrispettivo * d.percentualeDichiarata / 100) aliquotaPct
  let variazione := if d.provvisoria && !d.mendace then dovuta - fatturata else 0
  let recupero := if d.mendace then max 0 (dovuta - fatturata) else 0
  (variazione, recupero, !d.riscontroPrestatore || !d.presentata)

/-- Months of supplement: «entro il primo mese dell'anno successivo». -/
def meseIntegrazione : Nat := 1

/-- @fonte tu_iva 21 4
Agenzia delle entrate provvedimento approves the forms and criteria; «Entro
centoventi giorni dall'adozione del provvedimento» it gives customs the
high-seas declarations database. Returns the deadline day.
@parziale form contents are left to the provvedimento -/
def scadenzaBancaDati (giornoProvvedimento : Giorno) : Giorno := giornoProvvedimento + 120

/-- @fonte tu_iva 21 5
c. 3, art. 48 c. 3 and art. 32 cc. 4, 5, 8 TU sanzioni apply to operations
from the sixtieth day after the c. 4 provvedimento. -/
def art21c3Applicabile (giornoProvvedimento giornoOperazione : Giorno) : Bool :=
  giornoOperazione ≥ giornoProvvedimento + 60

/-! ## Art. 22 — Servizi a non soggetti passivi extra-UE -/

/-- Services of art. 22 c. 1 a)–h). -/
inductive ServizioArt22
  | a_dirittiAutoreBrevetti | b_pubblicita | c_consulenzaDati
  /-- d) banking, finance, insurance (not safe-deposit hire) -/
  | d_finanziarie (cassetteSicurezza : Bool)
  | e_personale | f_noleggioBeniMobiliNonTrasporto | g_accessoReti
  | h_nonFareRelativo
  deriving DecidableEq, Repr

/-- @fonte tu_iva 22 1
Services a)–h) to non-taxable customers domiciled and resident outside the EU
are not in Italy (safe-deposit hire excluded from d)). -/
def fuoriItaliaArt22 (s : ServizioArt22) (committenteNonSoggetto extraUE : Bool) : Bool :=
  committenteNonSoggetto && extraUE &&
    match s with
    | .d_finanziarie cassette => !cassette
    | _ => true

/-! ## Art. 23 — Servizi TBE a non soggetti passivi -/

/-- @fonte tu_iva 23 1
B2C electronic services are in Italy when the customer is domiciled in Italy
(or resident without foreign domicile); telecom and broadcasting also need use
in the EU. -/
def tbeInItalia (elettronico committenteInItalia utilizzatoInUE : Bool) : Bool :=
  committenteInItalia && (elettronico || utilizzatoInUE)

/-- @fonte tu_iva 23 2
Supplier established in another member state: c. 1 does not apply to
customers in Italy if a) single establishment, b) 10,000 euro threshold not
exceeded (previous and current year), c) no option. -/
def tbeEsclusoC2 (prestatoreAltroStato : Bool) (s : SogliaDiecimila) : Bool :=
  prestatoreAltroStato && sottoSoglia s

/-- @fonte tu_iva 23 3
Supplier established in Italy: c. 1 does not apply to customers in other
member states (i.e. taxed in Italy) under the same conditions, the option
being for taxation in the other state. -/
def tbeEsclusoC3 (prestatoreInItalia : Bool) (s : SogliaDiecimila) : Bool :=
  prestatoreInItalia && sottoSoglia s

/-- @fonte tu_iva 23 4
The c. 3 option is communicated in the return for the year of exercise and
lasts until revoked «e comunque per almeno due anni». -/
def opzioneTbeVincolante (annoEsercizio anno : Nat) (annoRevoca : Option Nat) : Bool :=
  anno ≥ annoEsercizio &&
    match annoRevoca with
    | none => true
    | some r => anno < max r (annoEsercizio + 2)

theorem soglia_ex : sottoSoglia ⟨true, 1000000, 500000, false⟩ = true ∧
    sottoSoglia ⟨true, 1000001, 0, false⟩ = false := by decide

end LeanLeggi.Codice.Iva
