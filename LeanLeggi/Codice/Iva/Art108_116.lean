import LeanLeggi.Codice.Iva.Art096_106
/-!
# TU IVA (D.Lgs. 10/2026), artt. 108–116: ambito CESOP, versamenti, acconto,
privilegi, conguaglio, restituzione e rimborsi
-/
namespace LeanLeggi.Codice.Iva.ParteB
open LeanLeggi.Codice

/-- Rounding of `a / b` to the nearest integer, halves away from zero
(«arrotondando … per difetto o per eccesso»). -/
def divArrotondato (a b : Int) : Int :=
  if b = 0 then 0 else
  let q := a / b; let r := a - q * b
  if 2 * r.natAbs ≥ b.natAbs then (if (a < 0) = (b < 0) then q + 1 else q - 1) else q

/-! ## Art. 108 — Ambito di applicazione (CESOP) -/

/-- @fonte tu_iva 108 1
Artt. 102–106 apply to cross-border payment services «prestati a decorrere dal
1° gennaio 2024». -/
def capoPagamentiApplicabile (dataServizio : Data) : Bool := decide (Data.mk 2024 1 1 ≤ dataServizio)

/-! ## Art. 109 — Versamenti periodici -/

/-- @fonte tu_iva 109 1
A credit balance of the settlement «e' computato in detrazione nel mese
successivo». Returns (amount to pay, credit carried to next month). -/
def esitoLiquidazione (debito detrazioni creditoPrecedente : Euro) : Euro × Euro :=
  let d := debito - detrazioni - creditoPrecedente
  if d ≥ 0 then (d, 0) else (0, -d)

/-- @fonte tu_iva 109 2
Retailers and art. 81 subjects: tax on tax-inclusive takings via the taxable
share obtained «dividendo i corrispettivi stessi per centoquattro … centocinque
… centodieci … centoventidue …, moltiplicando il quoziente per cento ed
arrotondando … al centesimo». Rate in percent (4, 5, 10, 22). Returns
(taxable share, tax). -/
def scorporo (corrispettivi : Euro) (aliquota : Int) : Option (Euro × Euro) :=
  if [4, 5, 10, 22].contains aliquota then
    let imponibile := divArrotondato (corrispettivi * 100) (100 + aliquota)
    some (imponibile, corrispettivi - imponibile)
  else none

/-! ## Art. 110 — Limiti per la liquidazione trimestrale -/

/-- @fonte tu_iva 110 1
Thresholds for quarterly settlement are those of simplified accounting under
TU adempimenti art. 23 (taken as input). -/
def ammessoTrimestrale (volumeAffari sogliaArt23Adempimenti : Euro) : Bool :=
  volumeAffari ≤ sogliaArt23Adempimenti

/-! ## Art. 111 — Acconto IVA -/

/-- @fonte tu_iva 111 1
By 27 December, 88% of the December payment of the previous year (made or
due) «o, se inferiore, di quello da effettuare per lo stesso mese dell'anno in
corso»; quarterly payers (art. 7 D.P.R. 542/1999) use the annual-return
payment; art. 139 c. 4 subjects use the fourth quarter. -/
def accontoStorico (basePrecedente basePrevisionale : Euro) : Euro :=
  pct (min basePrecedente basePrevisionale) 88 100

def termineAcconto (anno : Int) : Data := ⟨anno, 12, 27⟩

/-- Previous-year payment cadence for c. 2. -/
inductive CadenzaPrecedente
  | trimestraleDichiarazione (versatoInDichiarazione : Euro)
  | trimestraleArt139c4 (versatoUltimoTrimestre : Euro)
  | mensile (versamentiUltimiTreMesi : Euro)

/-- @fonte tu_iva 111 2
If the payment cadence changed with the volume of business, the previous-year
base is: one third of the annual-return payment or of the art. 139 c. 4 last-
quarter payment (if it was quarterly), or the last three monthly payments (if
it was monthly). -/
def baseAccontoCambioCadenza : CadenzaPrecedente → Euro
  | .trimestraleDichiarazione v => v / 3
  | .trimestraleArt139c4 v => v / 3
  | .mensile v => v

/-- @fonte tu_iva 111 3
Alternative («analitico») method: tax on operations registered (or due) from
1 to 20 December (1 October–20 December for quarterly payers) plus operations
from 1 November to 20 December not yet registered, minus deductible tax on
purchases registered in the same window and on intra-EU operations counted.
The window sums are inputs. -/
def accontoAnalitico (impostaOperazioniFinestra impostaNonAnnotate1Nov20Dic detraibileAcquistiFinestra detraibileUE : Euro) :
    Euro :=
  impostaOperazioniFinestra + impostaNonAnnotate1Nov20Dic - detraibileAcquistiFinestra - detraibileUE

def finestraAnalitico (anno : Int) (p : Periodicita) : Data × Data :=
  (if p == .trimestrale then ⟨anno, 10, 1⟩ else ⟨anno, 12, 1⟩, ⟨anno, 12, 20⟩)

/-- @fonte tu_iva 111 4
«L'acconto non deve essere versato se di ammontare inferiore a euro 103,29.» -/
def accontoDovuto (acconto : Euro) : Euro := if acconto < 10329 then 0 else acconto

/-- @fonte tu_iva 111 5
Non-payment of the acconto in whole or part is punished under art. 38 c. 1 TU
sanzioni. Returns the unpaid base on which that penalty is computed; the
penalty itself is computed in `Collegamenti.Iva.sanzioneAccontoIva`. -/
def accontoNonVersato (dovuto versato : Euro) : Euro := max 0 (dovuto - versato)

/-- @fonte tu_iva 111 6
Collection follows title I of TU versamenti e riscossione.
@parziale pure renvoi -/
def riscossioneAccontoTitoloI : Bool := true

/-- @fonte tu_iva 111 7
From 1 January 2005, for subjects of D.M. 370/2000 and 366/2000 who paid more
than 2 million euro of IVA in the previous year, the acconto «e' pari al 97
per cento di un importo corrispondente alla media dei versamenti trimestrali»
of the previous quarters of the current year. -/
def accontoGrandiContribuenti (soggettoDM370o366 : Bool) (versatoAnnoPrecedente : Euro)
    (versamentiTrimestrali : List Euro) (ordinario : Euro) : Euro :=
  if soggettoDM370o366 && versatoAnnoPrecedente > euro 2000000 && !versamentiTrimestrali.isEmpty then
    pct (versamentiTrimestrali.foldl (· + ·) 0 / versamentiTrimestrali.length) 97 100
  else ordinario

/-! ## Art. 112 — Acquisti degli enti non commerciali -/

/-- @fonte tu_iva 112 1
Subjects of art. 17 c. 2 b), c), for purchases in non-commercial activity
taxed under art. 64 c. 2, register, declare and pay under artt. 98 c. 3 and
100 (monthly return and payment). -/
def seguonoArt98e100 (soggettoArt17c2bc attivitaNonCommerciale applicatoArt64c2 : Bool) : Bool :=
  soggettoArt17c2bc && attivitaNonCommerciale && applicatoArt64c2

/-! ## Art. 113 — Riscossione coattiva e privilegi -/

/-- Ranking for distributing the proceeds of immovables when execution on
movables fails (c. 1). Lower = paid first. -/
inductive CreditoImmobili
  | retribuzioniETfrArt2751bis | contributiArt2753 | ivaESanzioni | chirografario
  deriving DecidableEq, Repr

def CreditoImmobili.rango : CreditoImmobili → Nat
  | .retribuzioniETfrArt2751bis => 0 | .contributiArt2753 => 1 | .ivaESanzioni => 2 | .chirografario => 3

/-- @fonte tu_iva 113 1
IVA and penalties have a general privilege on the debtor's movables with the
rank of art. 2778 n. 19 c.c.; if execution on movables fails, they are placed
on the proceeds of immovables before unsecured creditors but after wages/TFR
(art. 2751-bis n. 1) and pension contributions (art. 2753). -/
def gradoPrivilegioMobili : Nat := 19

def precedeSuImmobili (a b : CreditoImmobili) : Bool := a.rango < b.rango

/-- @fonte tu_iva 113 2
The same applies to sums unduly refunded and not paid back. -/
def privilegioSuRimborsoIndebito (rimborsoIndebitoNonRestituito : Bool) : Bool := rimborsoIndebitoNonRestituito

/-- @fonte tu_iva 113 3
Tax and penalties due from the purchaser: special privilege (artt. 2758,
2772 c.c.) on the goods sold or to which the service refers, with rank
art. 2778 n. 7 (movables) or art. 2780 n. 4 (immovables). -/
def gradoPrivilegioSpeciale (immobile : Bool) : String :=
  if immobile then "art. 2780, primo comma, n. 4 c.c." else "art. 2778, primo comma, n. 7 c.c."

/-! ## Art. 114 — Conguaglio e rimborso dell'eccedenza -/

/-- @fonte tu_iva 114 1
If deductible tax plus monthly payments exceed the tax on operations, the
excess is carried forward or refunded in the cases of cc. 2–3 «e comunque in
caso di cessazione di attivita'». Returns the excess. -/
def eccedenzaAnnuale (detraibile versamenti impostaOperazioni : Euro) : Euro :=
  max 0 (detraibile + versamenti - impostaOperazioni)

/-- Facts for the c. 2 refund cases. -/
structure FattiRimborso where
  /-- a): taxable operations at lower rates; average rates in basis points,
  excluding depreciable goods -/
  attivitaAliquoteInferiori : Bool
  aliquotaMediaAcquisti : Int
  aliquotaMediaOperazioni : Int
  /-- b) non-taxable operations of artt. 45, 48, 49 and total operations -/
  operazioniNonImponibili : Euro
  totaleOperazioni : Euro
  /-- c) tax on depreciable goods and research -/
  impostaBeniAmmortizzabili : Euro
  /-- d) mainly operations outside scope under artt. 2, 15, 17–20, 22 -/
  prevalentiFuoriCampo : Bool
  /-- e) conditions of art. 64 c. 3 -/
  condizioniArt64c3 : Bool

/-- @fonte tu_iva 114 2 a
Refund if the average rate on purchases exceeds the average rate on supplies
«maggiorata del 10 per cento» (read as +10% relative: × 1.1). -/
def casoA (f : FattiRimborso) : Bool :=
  f.attivitaAliquoteInferiori && f.aliquotaMediaAcquisti * 10 > f.aliquotaMediaOperazioni * 11

/-- @fonte tu_iva 114 2 b
Non-taxable operations of artt. 45, 48, 49 above 25% of all operations. -/
def casoB (f : FattiRimborso) : Bool := f.operazioniNonImponibili * 100 > f.totaleOperazioni * 25

/-- @fonte tu_iva 114 2 d
Mainly operations outside the scope of the tax. -/
def casoD (f : FattiRimborso) : Bool := f.prevalentiFuoriCampo

/-- @fonte tu_iva 114 2 e
Conditions of art. 64 c. 3. -/
def casoE (f : FattiRimborso) : Bool := f.condizioniArt64c3

/-- @fonte tu_iva 114 2 c
c) only the tax on depreciable goods and research; above 2,582.28 euro.
Returns the refundable amount under c. 2. -/
def rimborsoArt114c2 (f : FattiRimborso) (eccedenza : Euro) : Euro :=
  if eccedenza ≤ 258228 then 0
  else if casoA f || casoB f || casoD f || casoE f then eccedenza
  else min eccedenza f.impostaBeniAmmortizzabili

/-- @fonte tu_iva 114 3
Outside c. 2, refund if the two previous returns show excesses, «per un
ammontare comunque non superiore al minore degli importi». -/
def rimborsoTriennale (eccedenza eccedenzaAnno1 eccedenzaAnno2 : Euro) : Euro :=
  if eccedenzaAnno1 > 0 && eccedenzaAnno2 > 0 then min eccedenza (min eccedenzaAnno1 eccedenzaAnno2) else 0

/-- @fonte tu_iva 114 1
Overall refundable amount (cc. 1–3); on cessation the whole excess. -/
def rimborsabile (f : FattiRimborso) (eccedenza e1 e2 : Euro) (cessazione : Bool) : Euro :=
  if cessazione then eccedenza else max (rimborsoArt114c2 f eccedenza) (rimborsoTriennale eccedenza e1 e2)

/-- @fonte tu_iva 114 5
For the art. 91 c. 3 group procedure, cc. 1–3 apply to refunds requested by
the controlling company. -/
def richiedenteRimborsoGruppo (procedurArt91c3 : Bool) : String :=
  if procedurArt91c3 then "controllante" else "contribuente"

/-! ## Art. 115 — Restituzione dell'imposta non dovuta -/

/-- @fonte tu_iva 115 1
Claim «a pena di decadenza, entro il termine di due anni dalla data del
versamento … ovvero, se successivo, dal giorno in cui si e' verificato il
presupposto per la restituzione». -/
def termineRestituzione (versamento presupposto : Data) : Data :=
  (if decide (versamento ≤ presupposto) then presupposto else versamento).addAnni 2

/-- @fonte tu_iva 115 2
Tax charged but not due, finally established by the administration: the
supplier may claim within two years of returning the rivalsa to the customer. -/
def termineRestituzioneCedente (restituzioneRivalsa : Data) : Data := restituzioneRivalsa.addAnni 2

/-- @fonte tu_iva 115 3
No refund «qualora il versamento sia avvenuto in un contesto di frode
fiscale». -/
def restituzioneSpettante (domanda termine : Data) (frode : Bool) : Bool :=
  decide (domanda ≤ termine) && !frode

/-! ## Art. 116 — Esecuzione dei rimborsi -/

/-- @fonte tu_iva 116 1
Refunds within three months of the return; interest at 2% a year from the
90th day after filing, not counting the time between a request for documents
and their delivery when it exceeds 15 days. Returns (payment deadline,
interest). -/
def interessiRimborso (importo : Euro) (presentazione pagamento : Data)
    (sospensioniDocumenti : List Int) : Data × Euro :=
  let giorni := pagamento.toGiorno - (presentazione.toGiorno + 90)
  let sosp := (sospensioniDocumenti.filter (· > 15)).foldl (· + ·) 0
  let g := max 0 (giorni - sosp)
  (presentazione.addMesi 3, importo * 2 * g / (100 * 365))

/-- Facts for sub-annual refunds. -/
structure FattiInfrannuale where
  acquistiAmmortizzabili : Euro
  acquistiImponibiliTotali : Euro
  /-- processing, transport, ancillary and art. 56 c. 3 b) services to
  non-established taxable persons -/
  serviziNonStabiliti : Euro
  totaleOperazioni : Euro

/-- @fonte tu_iva 116 2
Sub-annual refunds in cases a), b), e) of art. 114 c. 2; c) when depreciable
purchases exceed two thirds of taxable purchases; d) when the listed services
to non-established persons exceed 50% of all operations. -/
def infrannualeAmmesso (f : FattiRimborso) (g : FattiInfrannuale) : Bool :=
  casoA f || casoB f || casoE f ||
  g.acquistiAmmortizzabili * 3 > g.acquistiImponibiliTotali * 2 ||
  (casoD f && g.serviziNonStabiliti * 100 > g.totaleOperazioni * 50)

/-- Declarations in the substitute affidavit (c. 3 a)–c)). -/
structure Autocertificazione where
  patrimonioNettoPrecedente : Euro
  patrimonioNettoAttuale : Euro
  immobiliPrecedenti : Euro
  immobiliAttuali : Euro
  /-- reduction of immovables due to sales outside normal business -/
  riduzioneFuoriGestioneNormale : Bool
  cessataORidottaPerCessioneAzienda : Bool
  societaCapitaliNonQuotata : Bool
  /-- shares sold in the previous year, as % of capital ×1 -/
  quoteCedutePct : Int
  contributiVersati : Bool

/-- @fonte tu_iva 116 3
Refunds above 30,000 euro need the return with the visto di conformità (or
alternative signature) and an affidavit attesting a) net worth not down by
over 40%, immovables not down by over 40% for non-ordinary sales, no cessation
or reduction by sale of business; b) for unlisted companies, no sale of over
50% of the capital in the previous year; c) contributions paid. -/
def condizioniAutocertificazione (a : Autocertificazione) : Bool :=
  (a.patrimonioNettoAttuale * 100 ≥ a.patrimonioNettoPrecedente * 60) &&
  (!a.riduzioneFuoriGestioneNormale || a.immobiliAttuali * 100 ≥ a.immobiliPrecedenti * 60) &&
  !a.cessataORidottaPerCessioneAzienda &&
  (!a.societaCapitaliNonQuotata || a.quoteCedutePct ≤ 50) &&
  a.contributiVersati

/-- @fonte tu_iva 116 4 b
Assessments in the two prior years with, for each year, a difference above
1) 10% if declared ≤ 150,000; 2) 5% if ≤ 1,500,000; 3) 1% «o comunque a
150.000 euro» above that. -/
def scostamentoRilevante (dichiarato differenza : Euro) : Bool :=
  if dichiarato ≤ euro 150000 then differenza * 100 > dichiarato * 10
  else if dichiarato ≤ euro 1500000 then differenza * 100 > dichiarato * 5
  else differenza * 100 > dichiarato || differenza > euro 150000

/-- Facts for c. 4. -/
structure FattiGaranzia where
  importo : Euro
  anniAttivita : Nat
  startupInnovativa : Bool
  /-- (declared, difference) for each of the two prior years with notices -/
  accertamenti : List (Euro × Euro)
  vistoConformita : Bool
  autocertificazione : Bool
  cessazione : Bool

/-- @fonte tu_iva 116 4
Refunds above 30,000 euro need a guarantee when requested a) by businesses
active for under two years (except innovative start-ups), b) after relevant
assessments, c) without visto/affidavit in the c. 3 case, d) on cessation. -/
def garanziaRichiesta (g : FattiGaranzia) : Bool :=
  g.importo > euro 30000 &&
  ((g.anniAttivita < 2 && !g.startupInnovativa) ||
   (!g.accertamenti.isEmpty && g.accertamenti.all fun (d, x) => scostamentoRilevante d x) ||
   !g.vistoConformita || !g.autocertificazione ||
   g.cessazione)

/-- @fonte tu_iva 116 3
Without a guarantee, refunds above 30,000 euro need visto and affidavit
(c. 6: not needed when the guarantee is given). -/
def rimborsoEseguibile (g : FattiGaranzia) (a : Autocertificazione) (garanziaPrestata : Bool) : Bool :=
  if g.importo ≤ euro 30000 then true
  else if garanziaRichiesta g then garanziaPrestata
  else g.vistoConformita && g.autocertificazione && condizioniAutocertificazione a

/-- Forms of guarantee. -/
inductive FormaGaranzia
  | cauzioneTitoliStato | fideiussioneBancaOImpresa | polizzaAssicurativa
  | confidi (pmi : Bool) | capogruppo (patrimonioConsolidato : Euro)

/-- @fonte tu_iva 116 5
Guarantee for three years from the refund or, if shorter, until the end of
the assessment period; forms: state bonds, bank/approved guarantee, insurance
policy; for SMEs also confidi; for groups with consolidated equity above
250 million euro, an undertaking by the parent. -/
def durataGaranzia (esecuzione termineDecadenzaAccertamento : Data) : Data :=
  let tre := esecuzione.addAnni 3
  if decide (termineDecadenzaAccertamento < tre) then termineDecadenzaAccertamento else tre

def formaAmmessa : FormaGaranzia → Bool
  | .confidi pmi => pmi
  | .capogruppo p => p > euro 250000000
  | _ => true

/-- @fonte tu_iva 116 6
No visto needed when the c. 5 guarantee is given. -/
def vistoNecessario (importo : Euro) (garanziaPrestata : Bool) : Bool :=
  importo > euro 30000 && !garanziaPrestata

/-- @fonte tu_iva 116 7
Refunds and interest are paid by the competent office of the Agenzia delle
entrate, out of budget appropriations. -/
def ufficioRimborsi : Ufficio := .agenziaEntrate

/-- @fonte tu_iva 116 8
If an offence of artt. 74 or 79 TU sanzioni (false invoices) is found for the
period, refunds are suspended up to the tax on the illicit invoices until the
criminal case ends. Returns the refund payable now. -/
def rimborsoNonSospeso (rimborso impostaFattureIllecite : Euro) (procedimentoDefinito : Bool) : Euro :=
  if procedimentoDefinito then rimborso else max 0 (rimborso - impostaFattureIllecite)

/-- @fonte tu_iva 116 9
After a notice following the refund or offset, the taxpayer pays back within
sixty days the undue sums with 2% yearly interest from the refund date, unless
it gives the c. 5 guarantee until the assessment is final. Returns (deadline,
amount). -/
def restituzioneRimborsoIndebito (indebito : Euro) (rimborso notifica : Data) (garanzia : Bool) :
    Option (Data × Euro) :=
  if garanzia then none
  else
    let g := (notifica.addGiorni 60).toGiorno - rimborso.toGiorno
    some (notifica.addGiorni 60, indebito + indebito * 2 * g / (100 * 365))

/-- @fonte tu_iva 116 12
Lump-sum compensation for guarantee costs: «0,15 per cento dell'importo
garantito per ogni anno di durata della garanzia», paid when the assessment
term expires or the refund is finally established as due. -/
def ristoroGaranzia (importoGarantito : Euro) (anni : Nat) : Euro := importoGarantito * 15 * anni / 10000

/-- @fonte tu_iva 116 13
c. 12 applies from refunds claimed in the 2017 annual return and from sub-
annual claims for Q1 2018. -/
def ristoroApplicabile (annualeAnno : Option Int) (infrannuale : Option (Int × Nat)) : Bool :=
  (annualeAnno.map fun a => decide (a ≥ 2017)).getD false ||
  (infrannuale.map fun (a, t) => decide (a > 2018) || (a == 2018 && decide (t ≥ 1))).getD false

/-- @fonte tu_iva 116 14
If the credit was assigned, the office may recover refunded sums also from
the assignee, unless it gives the c. 5 guarantee until the assessment is
final; controls and penalties on the assignor stay. -/
def ripetibileDalCessionario (garanziaCessionario : Bool) : Bool := !garanziaCessionario

/-- @fonte tu_iva 116 15
Interest of c. 1 is due also on sub-annual refunds, from the payment
deadline, with ten-year prescription (art. 2946 c.c.). -/
def interessiInfrannuale (importo : Euro) (scadenza pagamento : Data) : Euro :=
  importo * 2 * max 0 (pagamento.toGiorno - scadenza.toGiorno) / (100 * 365)

def prescrizioneInteressiAnni : Nat := 10

/-- @fonte tu_iva 116 16
At most one detailed request for further documents per refund file; payment
is suspended until the fifth day after the documents are supplied. -/
def richiestaAmmessa (richiestePrecedenti : Nat) : Bool := richiestePrecedenti == 0

def fineSospensione (consegnaDocumenti : Data) : Data := consegnaDocumenti.addGiorni 5

/-!
@nonnormativo tu_iva 114 4 delegation to a ministerial decree on the data to show in the return
@nonnormativo tu_iva 116 10 delegation to ministerial decrees identifying priority-refund categories
@nonnormativo tu_iva 116 11 delegation to a provvedimento of the Agenzia on further modalities and terms
-/

theorem es109 : scorporo 12200 22 = some (10000, 2200) := by decide
theorem es111 : accontoDovuto 10000 = 0 := by decide
theorem es116 : scostamentoRilevante (euro 100000) (euro 11000) = true := by decide

end LeanLeggi.Codice.Iva.ParteB
