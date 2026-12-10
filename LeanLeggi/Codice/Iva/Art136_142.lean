import LeanLeggi.Codice.Iva.Art126_135
/-!
# TU IVA (D.Lgs. 10/2026), artt. 136–142: raccoglitori, AGEA, settori
speciali (monofase, reverse charge rottami), liquidazioni concorsuali,
agenzie di viaggio, spettacoli
-/
namespace LeanLeggi.Codice.Iva.ParteB
open LeanLeggi.Codice

/-! ## Art. 136 — Raccoglitori occasionali -/

/-- @fonte tu_iva 136 1
Occasional gatherers of wild non-wood products (ATECO 02.30) and of wild
officinal plants (art. 3 D.Lgs. 75/2018) with previous-year volume d'affari
«non superiore a euro 7.000» are exempt from payment and all formal duties,
including the annual return. -/
def esoneroRaccoglitore (raccoglitoreOccasionale : Bool) (volumePrecedente : Euro) : Bool :=
  raccoglitoreOccasionale && volumePrecedente ≤ euro 7000

/-! ## Art. 137 — Prodotti selvatici non legnosi -/

/-- Duties of the purchaser from an occasional gatherer. -/
structure ObblighiCessionarioRaccolta where
  /-- yearly notice to the region: quantity and territorial origin -/
  comunicazioneAnnualeRegione : Bool
  /-- at sale: origin, harvest date, marketing date -/
  certificazioneProvenienza : Bool

/-- @fonte tu_iva 137 1
The occasional gatherer without VAT number has no accounting duty; buyers
notify yearly to their region quantity and origin, and certify at sale origin,
harvest and marketing dates. Returns (gatherer has duties, buyer compliant). -/
def raccoltaSelvatici (raccoglitoreSenzaPartitaIva : Bool) (o : ObblighiCessionarioRaccolta) : Bool × Bool :=
  (!raccoglitoreSenzaPartitaIva, o.comunicazioneAnnualeRegione && o.certificazioneProvenienza)

/-! ## Art. 138 — Interventi AGEA -/

/-- @fonte tu_iva 138 1
Aid, premiums, contributions, financial compensation paid by AGEA are
support to farm production «e pertanto non sono prestazioni imponibili». -/
def erogazioneImponibile (erogataDaAGEA : Bool) (altrimentiImponibile : Bool) : Bool :=
  !erogataDaAGEA && altrimentiImponibile

/-! ## Art. 139 — Particolari settori -/

/-- @fonte tu_iva 139 1 a
Processed tobacco sold through monopoly outlets: tax due on the retail price
(single-stage). Returns the taxable base. -/
def baseTabacchi (prezzoPubblico : Euro) (quantita : Int) : Euro := prezzoPubblico * quantita

/-- Publishing product kinds. -/
inductive Editoriale | libro | quotidianoOPeriodico
  deriving DecidableEq, Repr

/-- Facts of a publisher's supply. -/
structure FattiEditoria where
  tipo : Editoriale
  prezzoPubblico : Euro
  copieVendute : Int
  copieConsegnate : Int
  forfettizzazioneResa : Bool
  pornografico : Bool := false
  /-- sold with goods other than supporti integrativi -/
  conBeniDiversi : Bool := false
  /-- cost of those goods ≤ 50% of the package price, single package and price -/
  costoBeniEntro50 : Bool := false
  /-- option for L. 398/1991 -/
  opzioneL398 : Bool := false

/-- @fonte tu_iva 139 1 b
Publishers pay on the cover price by copies sold, or on copies delivered
reduced by the flat return allowance of 70% (books) or 80% (newspapers,
periodicals), excluding pornographic items and those sold with other goods;
with other goods the rule still applies if their cost is ≤ 50% of the package,
at each good's rate; L. 398/1991 subjects use copies sold.
Returns the taxable base (none = ordinary rules). -/
def baseEditoria (f : FattiEditoria) : Option Euro :=
  if f.conBeniDiversi && !f.costoBeniEntro50 then none else
  let resaAmmessa := f.forfettizzazioneResa && !f.pornografico && !f.conBeniDiversi && !f.opzioneL398
  if resaAmmessa then
    let resa : Int := if f.tipo == .libro then 70 else 80
    some (f.prezzoPubblico * (f.copieConsegnate * (100 - resa)) / 100)
  else some (f.prezzoPubblico * f.copieVendute)

/-- Supporti integrativi: sold with school/university books or books for the
visually impaired, single price, not separately marketable. -/
def supportoIntegrativo (libroScolasticoOUniversitarioODisabili prezzoIndistinto nonCommerciabileSeparatamente : Bool) : Bool :=
  libroScolasticoOUniversitarioODisabili && prezzoIndistinto && nonCommerciabileSeparatamente

/-- @fonte tu_iva 139 1 c
Public phones and means of access to telecom services (incl. access codes):
tax due from the concession holder on the user's price or, if not yet set,
the average retail price for the traffic; also non-residents selling through
PE, fiscal representative or direct identification, and intermediaries of
goods bought from non-residents. Sales to businesses carry a document naming
the subject who paid the tax (also on the physical carrier). -/
def baseTelefonia (corrispettivoUtente : Option Euro) (prezzoMedio : Euro) : Euro :=
  corrispettivoUtente.getD prezzoMedio

def documentoTelefoniaRichiesto (cessionarioImpresaArteProfessione : Bool) : Bool := cessionarioImpresaArteProfessione

/-- @fonte tu_iva 139 1 d
Urban public transport tickets and parking tickets: tax due from the operator
on the retail price; sales include intermediation with representation and all
resales by authorised (primary or secondary) resellers. -/
def baseTitoliViaggioSosta (prezzoPubblico : Euro) (quantita : Int) : Euro := prezzoPubblico * quantita

/-- @fonte tu_iva 139 2
Operations not taxed because of c. 1 (later stages) are treated for all
purposes as the operations of art. 5 c. 3. -/
def equiparataArt5c3 (faseSuccessivaMonofase : Bool) : Bool := faseSuccessivaMonofase

/-- @fonte tu_iva 139 4
Services with uniform, frequent, widespread billing over periods longer than a
month (and fuel stations, registered hauliers) may be authorised by decree to
settle quarterly; hauliers may issue one invoice per customer per quarter
(within art. 72 c. 4) and register it within the next calendar quarter.
Returns the hauliers' registration deadline. -/
def termineRegistrazioneAutotrasportatori (emissione : Data) : Data :=
  let t := trimestreDi emissione.mese
  (Mese.mk emissione.anno (ultimoMeseTrimestre t) |>.add 3).ultimoGiorno

def trimestraleAutorizzabile (fatturazioneUltramensile distributoreCarburante autotrasportatoreAlbo : Bool) : Bool :=
  fatturazioneUltramensile || distributoreCarburante || autotrasportatoreAlbo

/-- @fonte tu_iva 139 5
Subcontractors with payment terms after delivery may pay quarterly «senza
che si dia luogo all'applicazione di interessi». Returns (periodicity,
interest due). -/
def subfornitura (pagamentoDifferito : Bool) : Periodicita × Bool :=
  if pagamentoDifferito then (.trimestrale, false) else (.mensile, false)

/-- @fonte tu_iva 139 6
Entertainment of annex 2 TU tributi minori: same base as the entertainment
tax; deduction lump-sum at 50% of output tax, one third for TV/radio rights;
no invoicing except sponsorship, rights and advertising; no registration or
return save art. 88; option for ordinary rules binding five years.
Returns tax due. -/
def impostaIntrattenimenti (opzioneOrdinaria : Bool) (impostaAttivita impostaDiritti detraibileEffettivo : Euro) : Euro :=
  if opzioneOrdinaria then impostaAttivita + impostaDiritti - detraibileEffettivo
  else (impostaAttivita - pct impostaAttivita 50 100) + (impostaDiritti - impostaDiritti / 3)

def opzioneIntrattenimentiVincolante (annoOpzione anno : Int) : Bool := anno < annoOpzione + 5

def fatturaIntrattenimentiObbligatoria (sponsorizzazioneDirittiPubblicita : Bool) : Bool := sponsorizzazioneDirittiPubblicita

/-- Goods subject to domestic reverse charge (cc. 7–8). -/
inductive BeneRottame
  | rottamiFerrosi | cartaMacero | stracci | scartiOssaPelliVetriGommaPlastica | pallet
  | semilavoratoFerroso (voce : Nat)    -- 7201, 7202, 7203, 7205
  | rottamiNonFerrosi
  | semilavoratoNonFerroso (voce : Nat) -- 7403, 7502, 7601, 7801, 7901, 8001, 740811, 760511, 760521, 740721
  deriving DecidableEq, Repr

/-- @fonte tu_iva 139 7
Scrap, waste paper, rags, bones, hides, glass, rubber, plastic, recovered
pallets (also cleaned, sorted, cut, compacted), and ferrous semi-finished goods
of headings 7201, 7202, 7203, 7205: «al pagamento dell'imposta e' tenuto il
cessionario, se soggetto passivo»; the invoice without tax is integrated and
registered by the purchaser within the month of receipt or within fifteen days,
for that month, also in the art. 88 register; for art. 114 c. 2 they count as
taxable operations. -/
def reverseChargeRottami : BeneRottame → Bool
  | .semilavoratoFerroso v => [7201, 7202, 7203, 7205].contains v
  | .semilavoratoNonFerroso v => [7403, 7502, 7601, 7801, 7901, 8001, 740811, 760511, 760521, 740721].contains v
  | _ => true

def debitoreRottami (b : BeneRottame) (cessionarioSoggettoPassivo : Bool) : Parte :=
  if reverseChargeRottami b && cessionarioSoggettoPassivo then .cessionarioCommittente else .cedentePrestatore

def termineIntegrazioneRottami (ricevimento : Data) : Data :=
  let fineMese := ricevimento.meseDi.ultimoGiorno
  let quindici := ricevimento.addGiorni 15
  if decide (fineMese < quindici) then quindici else fineMese

/-- @fonte tu_iva 139 8
Same for non-ferrous scrap and the non-ferrous semi-finished goods a)–l)
(headings 7403, 7502, 7601, 7801, 7901, 8001, 7408 11, 7605 11, 7605 21,
7407 21), encoded in `reverseChargeRottami`. -/
def vociNonFerrose : List Nat := [7403, 7502, 7601, 7801, 7901, 8001, 740811, 760511, 760521, 740721]

/-- @fonte tu_iva 139 9
Intermediation with representation relating to c. 1 a), b), c) is not
included in the single-stage operations. -/
def intermediazioneInclusa (lettera : Char) : Bool := lettera == 'd'

/-- @fonte tu_iva 139 10
Sales of foreign publications to university libraries, and their imports by
them, are not subject to IVA. -/
def pubblicazioniEsterBiblioteche (bibliotecaUniversitaria pubblicazioneEstera : Bool) : Bool :=
  !(bibliotecaUniversitaria && pubblicazioneEstera)

/-! ## Art. 140 — Liquidazione giudiziale e LCA -/

/-- @fonte tu_iva 140 1
For operations before the opening, invoicing and registration still in term
are done by the receiver or liquidator «entro quattro mesi dalla nomina». -/
def termineAdempimentiAnteriori (nomina : Data) (terminiNonScaduti : Bool) : Option Data :=
  if terminiNonScaduti then some (nomina.addMesi 4) else none

/-- @fonte tu_iva 140 2
After the opening (even with provisional trading) the receiver does all IVA
duties; invoices within thirty days of the operation; periodic settlements only
if taxable operations were registered in the month or quarter. -/
def termineFatturaCuratore (effettuazione : Data) : Data := effettuazione.addGiorni 30

def liquidazioneCuratoreDovuta (operazioniImponibiliRegistrate : Nat) : Bool := operazioniImponibiliRegistrate > 0

/-- @fonte tu_iva 140 3
Art. 114 refunds not yet paid at the opening, and later ones, are paid without
guarantees up to 258,228.45 euro. Returns the part payable without guarantee. -/
def rimborsoSenzaGaranziaProcedura (rimborso : Euro) : Euro := min rimborso 25822845

/-! ## Art. 141 — Agenzie di viaggio e turismo -/

/-- @fonte tu_iva 141 1
Package travel (artt. 32–33 Tourism Code) for a global price is a single
service; also through agents; not for agencies acting in the name and on
behalf of customers. -/
def prestazioneUnica (pacchettoTuristico corrispettivoGlobale inNomeEPerContoCliente : Bool) : Bool :=
  pacchettoTuristico && corrispettivoGlobale && !inNomeEPerContoCliente

/-- @fonte tu_iva 141 2
Margin: the price due to the agency minus the costs of third-party supplies
for the direct benefit of travellers, gross of their tax. Margin is VAT-
inclusive: tax = margin × r / (100 + r). Returns (margin, tax). -/
def margineAgenzia (corrispettivo costiTerzi : Euro) (aliquota : Int) : Euro × Euro :=
  let m := max 0 (corrispettivo - costiTerzi)
  (m, m * aliquota / (100 + aliquota))

/-- @fonte tu_iva 141 3
Tax on the c. 2 costs is not deductible. -/
def detraibileCostiTerzi (_imposta : Euro) : Euro := 0

/-- @fonte tu_iva 141 4
If later cost changes raise the margin, the extra tax is borne by the
agency; if they lower it, travellers get no refund. Returns (extra tax borne
by agency, refund to traveller). -/
def variazioneMargine (impostaIniziale impostaFinale : Euro) : Euro × Euro :=
  (max 0 (impostaFinale - impostaIniziale), 0)

/-- @fonte tu_iva 141 5
For agencies reselling packages organised by others (in own name) and for
undisclosed agents, tax on the difference, net of tax, between the package
price and the agency's consideration, both tax-inclusive. -/
def impostaRivendita (prezzoPacchetto corrispettivoAgenzia : Euro) (aliquota : Int) : Euro :=
  let diff := prezzoPacchetto - corrispettivoAgenzia
  diff * aliquota / (100 + aliquota)

/-- @fonte tu_iva 141 6
Tourist services by others that are not packages, previously acquired by the
agency, are taxed (if due) as in c. 5. -/
def impostaServiziNonPacchetto (acquisitiDallAgenzia : Bool) (prezzo corrispettivo : Euro) (aliquota : Int) : Option Euro :=
  if acquisitiDallAgenzia then some (impostaRivendita prezzo corrispettivo aliquota) else none

/-- @fonte tu_iva 141 7
The part of the service performed outside the EU is non-taxable (art. 49).
Splits the margin pro rata of costs. -/
def margineImponibileUE (margine costiUE costiTotali : Euro) : Euro :=
  if costiTotali = 0 then margine else margine * costiUE / costiTotali

/-- @fonte tu_iva 141 8
Invoice without separate tax, the taxable event being full payment or start
of the trip if earlier; via intermediaries, by the next month. -/
def momentoImpositivoViaggio (pagamentoIntegrale inizioViaggio : Data) : Data :=
  if decide (inizioViaggio < pagamentoIntegrale) then inizioViaggio else pagamentoIntegrale

def termineFatturaViaggio (momento : Data) (tramiteIntermediari : Bool) : Data :=
  if tramiteIntermediari then (momento.meseDi.add 1).ultimoGiorno else momento

/-- @fonte tu_iva 141 9
Organisers issue a monthly summary invoice for commissions to each
intermediary, registered in artt. 86 and 88 registers by the next month and
sent to the agent, who registers it under art. 86 without tax. -/
def termineFatturaRiepilogativa (meseProvvigioni : Mese) : Data := (meseProvvigioni.add 1).ultimoGiorno

/-- @fonte tu_iva 141 10
For conferences and similar, agencies may apply the ordinary regime, deducting
tax on services bought for the client's direct benefit when the tax on their
service becomes chargeable; both regimes require separate records. -/
def detrazioneCongressi (regimeOrdinario aDirettoVantaggioCliente : Bool) (imposta : Euro) : Euro :=
  if regimeOrdinario && aDirettoVantaggioCliente then imposta else 0

/-! ## Art. 142 — Attività spettacolistiche -/

/-- @fonte tu_iva 142 1
Table C services and accessories are made when the event begins, save c. 5;
subscriptions when the price is paid. -/
def momentoSpettacolo (inizio pagamento : Data) (abbonamento : Bool) : Data :=
  if abbonamento then pagamento else inizio

/-- @fonte tu_iva 142 2
Takings certified by issuing an access ticket via fiscal meters or automated
ticket offices under art. 84. -/
def certificazioneSpettacolo (titoloDaMisuratoreOBiglietteria : Bool) : Bool := titoloDaMisuratoreOBiglietteria

/-- Access ticket content, c. 3. -/
structure TitoloAccesso where
  natura : Option String
  dataOra : Option (Data × Nat)
  tipologia : Option String
  prezzo : Option Euro
  altriIdentificativi : Bool

/-- @fonte tu_iva 142 3
The participant keeps the ticket while at the venue; it shows nature, date
and time, type, price and other identifying elements.
@parziale technical features by provvedimento -/
def titoloConforme (t : TitoloAccesso) : Bool :=
  t.natura.isSome && t.dataOra.isSome && t.tipologia.isSome && t.prezzo.isSome && t.altriIdentificativi

/-- @fonte tu_iva 142 4
Occasional Table C events must be notified beforehand to the competent
concessionaire (TU adempimenti art. 327). -/
def comunicazionePreventiva (saltuarioOccasionale : Bool) : Bool := saltuarioOccasionale

/-- @fonte tu_iva 142 5
Travelling shows and other Table C activities with previous-year volume
≤ 25,822.84 euro: base = 50% of takings, no deduction; excluding sports
associations, pro-loco and non-profits opting for L. 398/1991; option for
ordinary rules binding five years. Returns (base, deductible). -/
def regimeForfettarioSpettacoli (viaggiante : Bool) (volumePrecedente corrispettivi detraibile : Euro)
    (entL398 opzioneOrdinaria : Bool) : Euro × Euro :=
  if !entL398 && !opzioneOrdinaria && (viaggiante || volumePrecedente ≤ 2582284) then
    (pct corrispettivi 50 100, 0)
  else (corrispettivi, detraibile)

/-- @fonte tu_iva 142 6
The concessionaire cooperates with the Agenzia (art. 161 TU adempimenti) with
contextual controls of shows, L. 398/1991 activities and entertainment,
through qualified personnel in an exclusive relationship listed with the
Ministry, sending reports to the offices.
@parziale procedural; data exchange by decree -/
def personaleAbilitato (rapportoEsclusivo qualificato inElenco : Bool) : Bool :=
  rapportoEsclusivo && qualificato && inElenco

/-- @fonte tu_iva 142 7
Mandatory drinks in discos and dance halls are accessory to the entertainment
(same rate). -/
def aliquotaConsumazioneObbligatoria (aliquotaIntrattenimento : Int) : Int := aliquotaIntrattenimento

/-!
@nonnormativo tu_iva 139 3 delegation to ministerial decrees on modalities and terms of cc. 1-2
@nonnormativo tu_iva 141 11 delegation to a ministerial implementing regulation
-/

def esEditoria : FattiEditoria :=
  { tipo := .libro, prezzoPubblico := 1000, copieVendute := 0, copieConsegnate := 100, forfettizzazioneResa := true }
theorem es139 : baseEditoria esEditoria = some 30000 := by decide
theorem es140 : rimborsoSenzaGaranziaProcedura (euro 300000) = 25822845 := by decide
theorem es141 : margineAgenzia 12200 0 22 = (12200, 2200) := by decide

end LeanLeggi.Codice.Iva.ParteB
