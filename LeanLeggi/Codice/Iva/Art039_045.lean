import LeanLeggi.Codice.Iva.Art034_038
/-!
# TU IVA (D.Lgs. 10/2026), artt. 39–45: cessioni intraunionali, call-off stock
in uscita, cessioni a catena, acquisti e importazioni non imponibili,
esportazioni
-/
namespace LeanLeggi.Codice.Iva
open LeanLeggi.Codice

/-! ## Art. 39 — Cessioni intraunionali non imponibili -/

/-- Facts on an outbound intra-EU supply. -/
structure FattiCessioneIntra where
  oneroso : Bool
  /-- goods transported to another member state by the supplier, the buyer or
  third parties on their behalf (processing for the buyer allowed) -/
  trasportoAltroStato : Bool
  /-- buyer is a taxable person or a non-taxable art. 3 c. 4 entity -/
  cessionarioSoggettoOEnte : Bool
  /-- buyer is one of the art. 8 c. 6 c) persons, exempt from intra-EU
  acquisition tax in its state and not opting -/
  cessionarioEsoneratoNonOptante : Bool
  beniAccisa : Bool
  /-- excise goods moved under the excise movement rules -/
  circolazioneAccisaRegolare : Bool
  /-- c. 3: gas, electricity, heat, cold via networks, or supplier under the franchigia scheme -/
  escluseC3 : Bool := false
  /-- c. 4: the buyer gave its VAT number from another member state -/
  numeroIdentificazioneComunicato : Bool
  /-- c. 4: the supplier filed the art. 101 c. 6 list, or justified its gap -/
  elencoCompilatoOGiustificato : Bool

/-- @fonte tu_iva 39 1 a
Onerous supplies transported to another member state to taxable persons or
art. 3 c. 4 entities, processing allowed; not for non-excise goods sold to the
exempt non-opting persons of art. 8 c. 6 c); excise goods only if moved under
excise rules. -/
def cessioneIntraLetteraA (f : FattiCessioneIntra) : Bool :=
  f.oneroso && f.trasportoAltroStato && f.cessionarioSoggettoOEnte &&
    (if f.beniAccisa then f.circolazioneAccisaRegolare else !f.cessionarioEsoneratoNonOptante)

/-- @fonte tu_iva 39 4
a) and c. 2 b) supplies are non-taxable only if the buyer gave its VAT number
from another member state and the supplier filed the recapitulative list (art.
101 c. 6) or justified its gaps. -/
def condizioniC4 (f : FattiCessioneIntra) : Bool :=
  f.numeroIdentificazioneComunicato && f.elencoCompilatoOGiustificato

/-- @fonte tu_iva 39 3
Supplies of gas, electricity, heat or cold via networks and supplies by
persons under the franchigia scheme are not intra-EU supplies. -/
def nonCessioneIntra (f : FattiCessioneIntra) : Bool := f.escluseC3

/-- Combined art. 39 c. 1 a), cc. 3, 4. -/
def cessioneIntraNonImponibile (f : FattiCessioneIntra) : Bool :=
  !nonCessioneIntra f && cessioneIntraLetteraA f && condizioniC4 f

/-- @fonte tu_iva 39 1 b
Intra-EU distance sales to another member state are non-taxable in Italy,
except when the Italian-established supplier meets 1) single establishment,
2) the 10,000 euro threshold, 3) no option for the other state (option lasting
until revoked and at least two years). -/
def venditaDistanzaUscitaNonImponibile (cedenteInItalia : Bool) (s : SogliaDiecimila) : Bool :=
  !(cedenteInItalia && sottoSoglia s)

/-- @fonte tu_iva 39 1 c
Distance sales of goods imported into Italy and shipped to another member
state are non-taxable. -/
def venditaDistanzaImportatiUscita (importatiInItalia speditiAltroStato : Bool) : Bool :=
  importatiInItalia && speditiAltroStato

/-- @fonte tu_iva 39 1 d
Supplies shipped from Italy of goods to be installed or assembled in another
member state by the supplier are non-taxable. -/
def installazioneAltroStato (spedizioneDaItalia installatiDalFornitore : Bool) : Bool :=
  spedizioneDaItalia && installatiDalFornitore

/-- Facts on an own-goods transfer to another member state (art. 39 c. 2 b), c. 5). -/
structure InvioBeniPropri where
  /-- appraisal, processing or usual handling, with goods returned to the
  Italian taxable principal -/
  perizieConRientro : Bool
  /-- temporary use for services, or eligible for full temporary admission -/
  usoTemporaneo : Bool

/-- @fonte tu_iva 39 5
c. 2 b) does not apply to goods sent for appraisal or processing and returned
to the Italian principal, or for temporary use / temporary admission. -/
def invioEscluso (i : InvioBeniPropri) : Bool := i.perizieConRientro || i.usoTemporaneo

/-- @fonte tu_iva 39 2
Assimilated to a): a) onerous supplies of new means of transport (art. 8
c. 4) sent to another member state, even by private persons or to private
buyers; b) transfers of own goods to another member state on a title other
than c. 5. -/
def assimilataCessioneIntra (mezzoNuovoOneroso : Bool) (invio : Option InvioBeniPropri) : Bool :=
  mezzoNuovoOneroso ||
    match invio with
    | some i => !invioEscluso i
    | none => false

/-- @fonte tu_iva 39 6
Supplies under cc. 1 and 2 count for the percentage and limits of artt. 45,
48 and 49 (the «comma 2» of those articles): they add to the plafond base. -/
def ammontarePlafond (esportazioni cessioniIntraC1C2 altreOperazioniArt48_49 : Euro) : Euro :=
  esportazioni + cessioniIntraC1C2 + altreOperazioniArt48_49

/-! ## Art. 40 — Call-off stock in uscita -/

/-- Conditions of art. 40 c. 1. -/
structure CallOffUscita where
  /-- a) goods sent to be later supplied to a taxable person with a right to buy
  under a pre-existing agreement -/
  accordoPreesistente : Bool
  /-- b) the sender has no seat or stabile organizzazione in the destination state -/
  mittenteNonStabilito : Bool
  /-- c) the recipient is VAT-identified there and known at dispatch -/
  destinatarioIdentificatoNoto : Bool
  /-- d) the transfer is recorded in the art. 101 c. 5 register and the
  recipient listed in the art. 101 c. 6 summary -/
  annotazioneEdElenco : Bool

/-- @fonte tu_iva 40 1
The transfer is an intra-EU supply under art. 39 c. 1 a) (not a c. 2 b)
transfer) when a)–d) hold. -/
def regimeCallOffUscita (c : CallOffUscita) : Bool :=
  c.accordoPreesistente && c.mittenteNonStabilito && c.destinatarioIdentificatoNoto &&
    c.annotazioneEdElenco

/-- @fonte tu_iva 40 2
The supply happens when ownership passes to the recipient (or its c. 5
substitute) within twelve months of arrival, with the c. 1 conditions met then. -/
def cessioneCallOffUscita (dodici giornoTrasferimento : Nat) (condizioniAlTrasferimento : Bool) :
    Option Nat :=
  if giornoTrasferimento ≤ dodici && condizioniAlTrasferimento then some giornoTrasferimento else none

/-- @fonte tu_iva 40 3
The sender makes an art. 39 c. 2 b) transfer: a) the day after twelve months
if unsold; b) when a c. 1 condition fails; c) before a supply to another
person; d) before shipment to another state; e) on destruction, theft, loss
(same timing as the inbound rule of art. 9 c. 3, mirrored). -/
def esitoCallOffUscita (dodici : GiorniDodiciMesi) (e : EventoCallOff) : EsitoCallOff :=
  esitoCallOff dodici e

/-- @fonte tu_iva 40 4
No supply for unsold goods returned to Italy within twelve months if the
sender records their return in the art. 101 c. 5 register. -/
def rientroSenzaCessione (dodici g : Nat) (annotatoDalMittente : Bool) : Bool :=
  g ≤ dodici && annotatoDalMittente

/-- @fonte tu_iva 40 5
c. 1 continues to apply if within twelve months the recipient is replaced, if
all c. 1 conditions hold at substitution and the sender records it in the
art. 101 c. 5 register. -/
def sostituzioneUscitaValida (dodici g : Nat) (condizioniC1 annotata : Bool) : Bool :=
  g ≤ dodici && condizioniC1 && annotata

/-! ## Art. 41 — Cessioni a catena -/

/-- @fonte tu_iva 41 1 a
Chain transactions: successive supplies of goods moved in a single transport
from one member state to another directly from the first supplier to the last
buyer. -/
def catena (numeroCessioni : Nat) (unicoTrasporto traStatiMembri : Bool) : Bool :=
  numeroCessioni ≥ 2 && unicoTrasporto && traStatiMembri

/-- @fonte tu_iva 41 1 b
Intermediary operator: a supplier other than the first who transports the
goods, directly or through a third party for it. Positions are 0-based in the
chain (0 = first supplier). -/
def operatoreIntermedio (posizione : Nat) (trasporta : Bool) : Bool :=
  posizione > 0 && trasporta

/-- @fonte tu_iva 41 2
Transport from Italy by the intermediary at position `i` (supplies indexed
0..n−1; supply `k` is from party `k` to party `k+1`): the intra-EU supply is
the one to the intermediary (supply `i−1`), or, if the intermediary gave its
supplier its Italian VAT number, its own supply (`i`). Supplies after it are
not in Italy. Returns the index of the intra-EU supply. -/
def cessioneIntraInCatenaDaItalia (i : Nat) (comunicaPartitaIvaItaliana : Bool) : Nat :=
  if comunicaPartitaIvaItaliana then i else i - 1

/-- @fonte tu_iva 41 3
Transport ending in Italy by the intermediary at position `i`: the intra-EU
acquisition is the intermediary's (acquisition through supply `i−1`), or, if it
gave its supplier the VAT number of the departure state, its buyer's (supply
`i`). The supply by the acquirer and later ones are in Italy. Returns the index
of the supply giving rise to the intra-EU acquisition. -/
def acquistoIntraInCatenaInItalia (i : Nat) (comunicaNumeroStatoPartenza : Bool) : Nat :=
  if comunicaNumeroStatoPartenza then i else i - 1

/-- @fonte tu_iva 41 4
Art. 41 does not apply to distance sales through an art. 7 deemed-reseller
platform. -/
def catenaApplicabile (venditaDistanzaPiattaformaArt7 : Bool) : Bool := !venditaDistanzaPiattaformaArt7

/-! ## Art. 42 — Acquisti intraunionali non imponibili o esenti -/

/-- @fonte tu_iva 42 1
Intra-EU acquisitions of goods whose domestic supply would be non-taxable
under artt. 45, 48, 49 or exempt under art. 37 are not taxed. -/
def regimeAcquistoIntra (regimeCessioneInterna : Regime) (nonImponibileArt45_48_49 : Bool) : Regime :=
  if nonImponibileArt45_48_49 then .nonImponibile
  else if regimeCessioneInterna == .esente then .esente
  else .imponibile

/-- @fonte tu_iva 42 2
For acquisitions without tax under art. 45 cc. 1 d), 2 (plafond), art. 46 c. 1
b) does not apply. -/
def art46c1bApplicabile (acquistoConPlafond : Bool) : Bool := !acquistoConPlafond

/-! ## Art. 43 — Cessioni con trasporto a cura del cedente -/

/-- @fonte tu_iva 43 1
Supplies (also through agents) whose goods are sent to another member state by
or in the name of the supplier, also on the buyer's instructions and after
processing, are non-taxable, also for the art. 45 c. 2 plafond. -/
def nonImponibileArt43 (trasportoAltroStatoACuraCedente : Bool) : Regime :=
  if trasportoAltroStatoACuraCedente then .nonImponibile else .imponibile

/-! ## Art. 44 — Importazioni non soggette -/

/-- The cases of art. 44 c. 1. -/
inductive ImportazioneNonSoggetta
  /-- a) goods of art. 45 c. 1 d), art. 48, art. 49 c. 1 (up to the m)
  amounts), if those conditions hold -/
  | a_plafondEAssimilate (condizioni : Bool)
  /-- b) free samples of small value, marked -/
  | b_campioni
  /-- c) final imports of goods whose supply is exempt or under art. 52; for
  investment gold, with an attestation in the customs declaration -/
  | c_esenteOArt52 (oroDaInvestimento attestazione : Bool)
  /-- d) re-importation in the original state by the exporter, under customs relief -/
  | d_reintroduzione (franchigiaDoganale : Bool)
  /-- e) goods donated to public bodies or to recognised associations or
  foundations with exclusively welfare, charity, education, instruction, study
  or research aims (`destinatarioQualificato`), or donated to populations hit
  by disasters declared under l. 996/1970 (`calamitaDichiarata`) -/
  | e_donazioni (destinatarioQualificato calamitaDichiarata : Bool)
  /-- f) gas, electricity, heat, cold via networks (and LNG ships into networks) -/
  | f_gasEnergia
  /-- g) imports declared under the art. 151 IOSS scheme, with the IOSS number
  in the customs declaration -/
  | g_ioss (numeroIossIndicato : Bool)

/-- @fonte tu_iva 44 1
«Non sono soggette all'imposta» the imports a)–g), with their conditions. -/
def importazioneNonSoggetta : ImportazioneNonSoggetta → Bool
  | .a_plafondEAssimilate c => c
  | .b_campioni | .f_gasEnergia => true
  | .e_donazioni d c => d || c
  | .c_esenteOArt52 oro att => !oro || att
  | .d_reintroduzione fr => fr
  | .g_ioss n => n

/-! ## Art. 45 — Esportazioni -/

/-- Kinds of export of art. 45 c. 1. -/
inductive Esportazione
  /-- a) direct export by or in the name of the supplier; postal exports per
  decree -/
  | a_diretta (provaUscitaDoganale : Bool)
  /-- b) export by the non-resident buyer within 90 days of delivery, not for
  pleasure-craft provisions or personal luggage -/
  | b_triangolareNonResidente (giorniDaConsegna : Nat) (dotazioneBordoOBagagli : Bool)
      (provaUscitaOVidimazione : Bool)
  /-- c) humanitarian exports to public administrations and registered
  development-cooperation bodies, within 180 days -/
  | c_umanitaria (giorniDaConsegna : Nat) (provaUscitaDoganale : Bool)
  /-- d) supplies (not buildings/building land) and services to habitual
  exporters using the plafond -/
  | d_esportatoreAbituale (fabbricatoOAreaEdificabile : Bool) (entroPlafond : Bool)

/-- @fonte tu_iva 45 1
Non-taxable export supplies a)–d) with their terms (90 days for b), 180 days
for c)) and proofs. -/
def esportazioneNonImponibile : Esportazione → Bool
  | .a_diretta prova => prova
  | .b_triangolareNonResidente g esclusi prova => g ≤ 90 && !esclusi && prova
  | .c_umanitaria g prova => g ≤ 180 && prova
  | .d_esportatoreAbituale fabbricato plafond => !fabbricato && plafond

/-- @fonte tu_iva 45 5
a) exports are non-taxable provided exit is proved by customs, whatever the
issuer of the art. 72 documents (forwarders or carriers). -/
def provaEsportazione (provaUscitaDoganale : Bool) (_documentiEmessiDaSpedizioniere : Bool) : Bool :=
  provaUscitaDoganale

/-- @fonte tu_iva 45 4
Goods for building, repairing, maintaining, equipping or supplying drilling
platforms in territorial waters, or links to the mainland, count as exported
outside the EU. -/
def esportatoPiattaforme (destinazionePiattaforme : Bool) (fuoriUE : Bool) : Bool :=
  fuoriUE || destinazionePiattaforme

/-- Facts on a habitual exporter's plafond for the year. -/
structure Plafond where
  /-- exports under c. 1 a) (if resident) and b) of the previous calendar
  year, plus art. 39 cc. 1–2 supplies and the art. 48/49 operations -/
  esportazioniAnnoPrecedente : Euro
  /-- purchases in the year of goods to be exported as such within six months -/
  acquistiRiesportatiTalQuali : Euro
  /-- other purchases of goods or services without tax in the year -/
  altriAcquisti : Euro
  /-- supplies made to the exporter in the year under c. 1 a) -/
  cessioniRicevuteLetteraA : Euro
  /-- written declaration of intent, under the exporter's responsibility -/
  dichiarazioneIntento : Bool
  /-- applies the art. 133 agricultural scheme -/
  regimeAgricolo : Bool := false

/-- @fonte tu_iva 45 2
Purchases without tax on a written declaration, within the total of the
previous calendar year's a) and b) exports; the full amount for goods re-exported
as such within six months; for other goods and services only within the
difference between it and the supplies received under c. 1 a) in the year.
Returns whether the year's purchases stay within the plafond. -/
def entroPlafond (p : Plafond) : Bool :=
  p.dichiarazioneIntento && !p.regimeAgricolo &&
    p.acquistiRiesportatiTalQuali + p.altriAcquisti ≤ p.esportazioniAnnoPrecedente &&
    p.altriAcquisti ≤ p.esportazioniAnnoPrecedente - p.cessioniRicevuteLetteraA

/-- @fonte tu_iva 45 3
In a business lease the transfer of the plafond is effective only if the
contract expressly provides it and the competent office is notified «entro
trenta giorni». -/
def trasferimentoPlafondAffitto (previstoNelContratto : Bool) (giorniComunicazione : Nat) : Bool :=
  previstoNelContratto && giorniComunicazione ≤ 30

/-- @fonte tu_iva 45 6
Taxpayers under art. 133 cannot purchase or import without tax under c. 1 d),
c. 2 and art. 44 c. 1 a) (from 1 January 1992; dates as yyyymmdd). -/
def plafondPrecluso (regimeArt133 : Bool) (data : Nat) : Bool :=
  regimeArt133 && data ≥ 19920101

theorem plafond_ex : entroPlafond ⟨1000, 300, 500, 100, true, false⟩ = true ∧
    entroPlafond ⟨1000, 300, 800, 100, true, false⟩ = false := by decide

end LeanLeggi.Codice.Iva
