import LeanLeggi.Codice.Iva.Art136_142
/-!
# TU IVA (D.Lgs. 10/2026), artt. 143–148: regime del margine (beni usati,
oggetti d'arte, antiquariato, collezione) e agenzie di vendita all'asta
-/
namespace LeanLeggi.Codice.Iva.ParteB
open LeanLeggi.Codice

/-! ## Art. 143 — Base imponibile (regime del margine) -/

/-- Origin of a good bought for resale. -/
inductive Provenienza
  | privato
  | soggettoSenzaDetrazione
  | franchigiaUE
  | soggettoInRegimeMargine
  | soggettoOrdinario
  deriving DecidableEq, Repr

/-- @fonte tu_iva 143 1
«Si considerano acquistati da privati anche» goods on which the supplier could
not deduct, goods from an EU small-business exemption, and goods supplied under
the margin scheme. -/
def acquistatoDaPrivato : Provenienza → Bool
  | .soggettoOrdinario => false
  | _ => true

/-- @fonte tu_iva 143 1
For used movables, art, antiques and collectors' items (Table D) bought from
private persons in Italy or the EU, the tax on resale is measured on the
difference between the resale price and the purchase price plus repair and
accessory costs. The margin is taken as VAT-inclusive (tax = margin × r /
(100 + r)). Returns (margin, tax). -/
def margine (prezzoVendita prezzoAcquisto spese : Euro) (aliquota : Int) : Euro × Euro :=
  let m := max 0 (prezzoVendita - (prezzoAcquisto + spese))
  (m, m * aliquota / (100 + aliquota))

/-- @fonte tu_iva 143 2
Option for the scheme also for imported art/antiques/collectibles and for art
bought from the author or heirs, provided no reduced rate applied on that
supply or import to the dealer. -/
def opzioneArt143c2Ammessa (importatoODaAutore aliquotaRidottaApplicata : Bool) : Bool :=
  importatoODaAutore && !aliquotaRidottaApplicata

/-- @fonte tu_iva 143 3
Dealers may apply ordinary rules sale by sale, reporting it in the annual
return (not with the global margin, c. 6). -/
def ordinarioPerCessione (margineGlobale scelta : Bool) : Bool := !margineGlobale && scelta

/-- @fonte tu_iva 143 4
No deduction of tax on purchase, intra-EU purchase or import of the goods, nor
on repairs and accessories; with the c. 3 choice deduction arises at the
ordinary-regime sale, after registering the purchase invoice (art. 88), in the
settlement where that sale is counted. -/
def detrazioneMargine (sceltaOrdinaria registratoArt88 : Bool) (impostaAcquisto : Euro) : Euro :=
  if sceltaOrdinaria && registratoArt88 then impostaAcquisto else 0

/-- Flat-margin cases, c. 5. -/
inductive CasoForfettario
  | a_artePrezzoIgnoto
  | b_ambulante (antiquariatoEditoriale : Bool)
  | c_editorialiNonAntiquariato
  | d_editorialiAntiquariatoFrancobolliRicambi
  deriving DecidableEq, Repr

/-- @fonte tu_iva 143 5
Flat margin: a) 60% of the price for art without relevant purchase price;
b) 50% for itinerant retailers (25% for antique publishing products);
c) 25% for non-antique publishing products; d) 50% for antique publishing,
stamps, and parts from scrapped vehicles or appliances. -/
def percentualeForfettaria : CasoForfettario → Int
  | .a_artePrezzoIgnoto => 60
  | .b_ambulante false => 50
  | .b_ambulante true => 25
  | .c_editorialiNonAntiquariato => 25
  | .d_editorialiAntiquariatoFrancobolliRicambi => 50

def margineForfettario (c : CasoForfettario) (prezzoVendita : Euro) : Euro :=
  pct prezzoVendita (percentualeForfettaria c) 100

/-- @fonte tu_iva 143 6
Global margin (unless opting for the analytic one under c. 8) per month or
quarter: total sales minus total purchases, for used vehicles, coins, other
collectibles, clothing, goods bought in bulk at a single price, and any good
costing less than 516.46 euro; exported goods' cost is excluded in the export
period; an excess of purchases carries to the next period; no c. 3 choice.
Returns (taxable margin, carry-forward). -/
def margineGlobale (vendite acquisti costoEsportati riportoPrecedente : Euro) : Euro × Euro :=
  let netto := vendite - (acquisti - costoEsportati) - riportoPrecedente
  if netto ≥ 0 then (netto, 0) else (0, -netto)

def soggettoMargineGlobale (veicoliMoneteCollezioneAbbigliamentoMasse : Bool) (costo : Euro) (opzioneAnalitico : Bool)
    (attivitaComma5bcd : Bool := false) : Bool :=
  -- only «per le attivita' di commercio diverse da quelle indicate nel comma 5, lettere b), c) e d)»
  !attivitaComma5bcd && !opzioneAnalitico && (veicoliMoneteCollezioneAbbigliamentoMasse || costo < 51646)

/-- @fonte tu_iva 143 7
Ministerial decrees may extend c. 5 b) and c. 6 to other sectors.
@parziale pure enabling power; extension list is external -/
def estensioneDecreto (settoreEsteso : Bool) : Bool := settoreEsteso

/-- @fonte tu_iva 143 8
The option is communicated in the return for the previous year (effect from 1
January) or in the start-of-activity declaration (effect from then); it lasts
until revoked and at least until the end of the two years after the year of
exercise; revocation, in the annual return, from the current year. -/
def opzioneMargineInVigore (annoEsercizio : Int) (annoRevoca : Option Int) (anno : Int) : Bool :=
  anno ≥ annoEsercizio &&
  match annoRevoca with
  | none => true
  | some r => anno < max r (annoEsercizio + 3)

/-- @fonte tu_iva 143 9
Supplies of these goods follow this article (not c. 6) even when made by
non-dealers. -/
def margineGlobaleAmmesso (commerciante : Bool) : Bool := commerciante

/-- @fonte tu_iva 143 9
Returns (art. 143 applies, global margin of c. 6 available) for a supplier of
c. 1 goods: the article applies whether or not the supplier deals in them; the
global margin only for dealers. -/
def regimeMargineCedente (commerciante : Bool) : Bool × Bool := (true, margineGlobaleAmmesso commerciante)

/-- @fonte tu_iva 143 10
In intra-EU trade between margin-scheme dealers, vehicles are used goods if so
under art. 8 c. 4; transfers of used vehicles to dealers are exempt from the
provincial registration tax (IPT) or registry tax; emoluments as for
annotations not following transfers. -/
def mezzoUsatoUE (nonNuovoArt8c4 : Bool) : Bool := nonNuovoArt8c4

def esenteIPTORegistro (cessionarioCommercianteVeicoli : Bool) : Bool := cessionarioCommercianteVeicoli

/-- @fonte tu_iva 143 11
The article applies also to assignments of finance leases bought from private
persons or from the c. 1 second-sentence subjects. -/
def applicaALeasing (cedenteProvenienza : Provenienza) : Bool := acquistatoDaPrivato cedenteProvenienza

/-! ## Art. 144 — Operazioni con l'estero e volume d'affari -/

/-- @fonte tu_iva 144 1
The margin is non-taxable on exports (artt. 45, 48) and on the supplies of
artt. 50, 51, 52. -/
def margineNonImponibile (esportazioneOAssimilata : Bool) : Bool := esportazioneOAssimilata

/-- @fonte tu_iva 144 2
Purchases of goods taxed under the margin scheme in the Member State of
origin are not intra-EU acquisitions; their supplies are outside artt. 6, 39
and 43 c. 1. -/
def acquistoIntraunionale (regimeMargineOrigine : Bool) : Bool := !regimeMargineOrigine

/-- @fonte tu_iva 144 3
For the 10% test of art. 46 c. 1 a), margins (net of art. 51 operations)
count; the volume d'affari includes the taxable amount of all art. 143
operations registered in the year. -/
def plafondMargine (margini operazioniArt51 : Euro) : Euro := margini - operazioniArt51

/-- @fonte tu_iva 144 4
Save c. 3, the volume d'affari of margin dealers is the consideration due by
the customers net of the tax on the margin. -/
def volumeAffariMargine (corrispettivi impostaMargine : Euro) : Euro := corrispettivi - impostaMargine

/-! ## Art. 145 — Fatturazione e registrazione -/

/-- @fonte tu_iva 145 1
Margin-scheme invoices may not show the tax separately; invoice and art. 86
registration are compulsory for c. 3 ordinary-regime sales (art. 81 aside). -/
def impostaSeparataAmmessa (regimeMargine : Bool) : Bool := !regimeMargine

/-- Margin register entry (c. 2). -/
structure AnnotazioneMargine where
  dataOperazione : Data
  naturaQualitaQuantita : String
  prezzoAcquistoLordo : Euro
  corrispettivoVendita : Euro
  differenza : Euro

/-- @fonte tu_iva 145 2
Analytic-margin dealers (not c. 9 subjects) keep a register of purchases and
sales with date, description, gross purchase price, tax-inclusive sale price
and difference; sales within the art. 87 terms, purchases within fifteen days
and no later than the resale entry; positive differences per rate go in the
art. 87 register for the settlement. -/
def annotazioneMargineCoerente (a : AnnotazioneMargine) : Bool :=
  a.differenza == a.corrispettivoVendita - a.prezzoAcquistoLordo

def termineAnnotazioneAcquisto (acquisto annotazioneRivendita : Data) : Data :=
  let q := acquisto.addGiorni 15
  if decide (annotazioneRivendita < q) then annotazioneRivendita else q

/-- @fonte tu_iva 145 3
Flat-margin (c. 5) dealers record takings in the art. 87 register and number
and keep purchase documents, without registering them. -/
def registrazioneAcquistiForfettari : Bool := false

/-- @fonte tu_iva 145 4
Global-margin dealers register purchases and sales (tax-inclusive, per rate);
with several rates, taxable amounts are split in proportion of the takings at
each rate. -/
def ripartizioneMargineGlobale (margine : Euro) (corrispettiviPerAliquota : List (Int × Euro)) : List (Int × Euro) :=
  let tot := (corrispettiviPerAliquota.map (·.2)).foldl (· + ·) 0
  corrispettiviPerAliquota.map fun (a, c) => (a, if tot = 0 then 0 else margine * c / tot)

/-! ## Art. 146 — Sanzioni -/

/-- @fonte tu_iva 146 1
Omissions or errors in the art. 145 cc. 2–4 registers are punished as the
corresponding violations of art. 31 cc. 1 and 3 TU sanzioni (amounts
computed in `Collegamenti.Iva.sanzioneRegistriMargineC`). -/
def sanzioneRegistriMargine (violazioneRegistro145 : Bool) : Option String :=
  if violazioneRegistro145 then some "art. 31, commi 1 e 3, TU sanzioni" else none

/-! ## Art. 147 — Disposizioni applicabili -/

/-- @fonte tu_iva 147 1
Ordinary IVA rules apply for what this chapter does not regulate otherwise. -/
def regolaApplicabile {α : Type} (specialeCapo : Option α) (ordinaria : α) : α := specialeCapo.getD ordinaria

/-! ## Art. 148 — Agenzie di vendita all'asta -/

/-- @fonte tu_iva 148 1
Auctioneers acting in their own name for private persons (or for subjects
a) without deduction, b) under EU small-business exemption, c) under art. 143):
tax on the difference between the buyer's price (incl. buyer's commission and
expenses) and the amount paid to the principal (hammer price net of the
seller's commission). Returns the margin. -/
def margineAsta (aggiudicazione commissioneAcquirente speseAcquirente commissioneCommittente : Euro) : Euro :=
  let prezzoCessionario := aggiudicazione + commissioneAcquirente + speseAcquirente
  let importoCommittente := aggiudicazione - commissioneCommittente
  prezzoCessionario - importoCommittente

def committentePrivatoAsta (p : Provenienza) : Bool := acquistatoDaPrivato p

/-- @fonte tu_iva 148 2
Tax on expenses accessory to the sale is not deductible. -/
def detraibileSpeseAsta (_impostaSpese : Euro) : Euro := 0

/-- @fonte tu_iva 148 3
The regime applies to goods received under commission in Italy or in another
Member State. -/
def regimeAstaApplicabile (commissioneInItaliaOUE : Bool) : Bool := commissioneInItaliaOUE

/-- @fonte tu_iva 148 4
Supplies to auctioneers take place when the commission agent sells the goods. -/
def momentoCessioneAllAgenzia (venditaDelCommissionario : Data) : Data := venditaDelCommissionario

theorem es143 : margine 12200 0 0 22 = (12200, 2200) := by decide
theorem es143c5 : margineForfettario (.b_ambulante true) 10000 = 2500 := by decide
theorem es148 : margineAsta 1000 200 0 100 = 300 := by decide

end LeanLeggi.Codice.Iva.ParteB
