import LeanLeggi.Codice.ImposteRedditi.VocabolarioC
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 201–215

Beekeepers, wild-produce pickers, cedolare secca and short lets, PIR
long-term savings plans, carried interest, pension annuities, police and
armed-forces tax cut, exempt collaborations.

Non-normative commi of this file:

@nonnormativo tu_imposte_redditi 208 5 only delegates implementing rules of cc. 1-3 to a provvedimento of the Agenzia
@nonnormativo tu_imposte_redditi 210 5 only delegates modalities and criteria to a ministerial decree
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteC
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.VocC

/-! ## Art. 201 — Apicoltori nei comuni montani -/
namespace A201

/-- @fonte tu_imposte_redditi 201 1
«i proventi dell'apicoltura condotta da apicoltori con meno di 20 alveari e
ricadenti nei comuni classificati montani non concorrono alla formazione
della base imponibile» IRPEF. Returns the amount that enters the base. -/
def proventoImponibile (alveari : Nat) (comuneMontano : Bool) (provento : Euro) : Euro :=
  if alveari < 20 && comuneMontano then 0 else provento

theorem diciannove : proventoImponibile 19 true 5000 = 0 := by decide
theorem venti : proventoImponibile 20 true 5000 = 5000 := by decide

end A201

/-! ## Art. 202 — Raccoglitori occasionali di prodotti selvatici -/
namespace A202

/-- @fonte tu_imposte_redditi 202 1
Income of natural persons from occasional picking of non-wood wild products
(ATECO 02.30) and wild medicinal plants (art. 3 D.Lgs. 75/2018) is subject to
a substitute tax replacing IRPEF and surcharges. -/
def regimeSostitutivo (personaFisica ateco0230OOfficinali occasionale : Bool) : Bool :=
  personaFisica && ateco0230OOfficinali && occasionale

/-- @fonte tu_imposte_redditi 202 2
«L'imposta sostitutiva … e' fissata in euro 100 ed e' versata entro il 16
febbraio dell'anno di riferimento» by holders of a picking permit; those who
pick «esclusivamente per autoconsumo» do not pay. Amount in cents; the
deadline as (day, month). -/
def impostaDovuta (titoloRaccolta soloAutoconsumo : Bool) : Euro :=
  if titoloRaccolta && !soloAutoconsumo then 10000 else 0

def scadenza : Nat × Nat := (16, 2)

/-- @fonte tu_imposte_redditi 202 3
Picking is occasional «se i corrispettivi percepiti dalla vendita del
prodotto non superano il limite annuo di euro 7.000», which do not add up with
the person's other income. -/
def occasionale (corrispettiviAnnui : Euro) : Bool := corrispettiviAnnui ≤ 700000

/-- @fonte tu_imposte_redditi 202 4
The withholding of art. 42 TU versamenti «non si applica» to those who paid
the substitute tax for the year of the sale. -/
def ritenutaArt42Applicabile (versataSostitutivaAnnoCessione : Bool) : Bool :=
  !versataSostitutivaAnnoCessione

end A202

/-! ## Art. 203 — Cedolare secca sulle locazioni abitative -/
namespace A203

/-- @fonte tu_imposte_redditi 203 1
The owner or holder of a real right of enjoyment of residential units let
for residential use «puo' optare» for the regime, as an alternative to the
ordinary taxation of land income. -/
def puoOptare (proprietarioOTitolareDirittoReale abitativa locataUsoAbitativo : Bool) : Bool :=
  proprietarioOTitolareDirittoReale && abitativa && locataUsoAbitativo

/-- Facts on a lease under the cedolare secca. -/
structure Contratto where
  canoneAnnuo : Euro
  /-- canone concordato (art. 2 c. 3 L. 431/1998, art. 39 cc. 7-9) -/
  canoneConcordato : Bool
  /-- in a municipality of art. 1 c. 1 a), b) DL 551/1988 or another
  high-tension municipality listed by CIPE -/
  comuneAltaTensione : Bool
  /-- one of the extensions of art. 205 cc. 2-3 applies -/
  estensioneArt205 : Bool := false

/-- @fonte tu_imposte_redditi 203 2
The cedolare secca replaces IRPEF and surcharges and the registration and
stamp duties on the lease, its termination and extensions, and on the
tenant's guarantee; rate 21 % on the annual rent agreed, reduced to 10 % for
agreed-rent leases in high-tension municipalities. Also for leases not
subject to registration. -/
def aliquota (c : Contratto) : Int :=
  if c.canoneConcordato && (c.comuneAltaTensione || c.estensioneArt205) then 10 else 21

def cedolare (c : Contratto) : Euro := pct c.canoneAnnuo (aliquota c) 100

/-- Taxes replaced by the cedolare secca. -/
inductive Sostituita | irpef | addizionali | registroContratto | bolloContratto
  | registroBolloRisoluzioneProroghe | registroBolloFideiussione
def sostituisce (_ : Sostituita) : Bool := true

theorem cedolare_21 : cedolare ⟨1200000, false, false, false⟩ = 252000 := by decide
theorem cedolare_10 : cedolare ⟨1200000, true, true, false⟩ = 120000 := by decide

/-- @fonte tu_imposte_redditi 203 3
Failure to register the lease: art. 41 TU sanzioni applies. Missing notice of
an extension does not revoke the option «qualora il contribuente abbia
mantenuto un comportamento coerente» (paid and declared the cedolare). -/
def opzioneMantenuta (comunicazioneProrogaPresentata versamentiEffettuati redditiDichiarati : Bool) : Bool :=
  comunicazioneProrogaPresentata || (versamentiEffettuati && redditiDichiarati)

def sanzioneArt41TUSanzioni (omessaRegistrazione : Bool) : Bool := omessaRegistrazione

/-- @fonte tu_imposte_redditi 203 4
Paid by the IRPEF deadline; no refund of stamp and registration duties
already paid; IRPEF rules for assessment, collection, refunds, penalties and
litigation; advance payment 85 % (2011), 95 % (2012-2020), 100 % from 2021.
@parziale the modalities of option and payment are left to a provvedimento -/
def percentualeAcconto (anno : Anno) : Int :=
  if anno = 2011 then 85 else if anno ≤ 2020 then 95 else 100

def accontoDovuto (anno : Anno) (cedolareAnnoPrecedente : Euro) : Euro :=
  pct cedolareAnnoPrecedente (percentualeAcconto anno) 100

def rimborsoBolloRegistroGiaPagati : Euro := 0

end A203

/-! ## Art. 204 — Esclusioni -/
namespace A204

/-- @fonte tu_imposte_redditi 204 1
Art. 203 cc. 1, 2, 4 «non si applicano alle locazioni … effettuate
nell'esercizio di una attivita' d'impresa, o di arti e professioni»; the
income of these contracts «non puo' essere, comunque, inferiore al reddito
determinato ai sensi dell'articolo 39, comma 1». -/
def cedolareApplicabile (nellEsercizioDiImpresaOProfessione : Bool) : Bool :=
  !nellEsercizioDiImpresaOProfessione

def redditoMinimo (redditoContratto redditoArt39c1 : Euro) : Euro := max redditoContratto redditoArt39c1

end A204

/-! ## Art. 205 — Cedolare per contratti a canone concordato -/
namespace A205

/-- @fonte tu_imposte_redditi 205 1
The option is also available for units let to housing cooperatives or
non-profit entities (book I, title II c.c.) «purche' sublocate a studenti
universitari e date a disposizione dei comuni con rinuncia all'aggiornamento
del canone». -/
def opzioneEstesa (conduttoreCoopOEnteNonProfit sublocataStudenti aDisposizioneComuni
    rinunciaAggiornamento : Bool) : Bool :=
  conduttoreCoopOEnteNonProfit && sublocataStudenti && aDisposizioneComuni && rinunciaAggiornamento

/-- @fonte tu_imposte_redditi 205 2
The 10 % rate also applies in municipalities where a state of emergency was
declared in the five years before 28 May 2014 (art. 2 c. 1 c) L. 225/1992).
`dataDelibera` = (year, month, day) of the resolution. -/
def emergenzaNeiCinqueAnni (dataDelibera : Nat × Nat × Nat) : Bool :=
  let (a, m, g) := dataDelibera
  let k := a * 10000 + m * 100 + g
  k ≥ 20090528 && k < 20140528

/-- @fonte tu_imposte_redditi 205 3
The 10 % rate also applies in the municipalities of art. 1 c. 1 DL 189/2016
(2016 earthquake) where a mayor's order identified a «zona rossa». -/
def zonaRossa (comuneSisma2016 ordinanzaZonaRossa : Bool) : Bool := comuneSisma2016 && ordinanzaZonaRossa

end A205

/-! ## Art. 206 — Disposizioni varie -/
namespace A206

/-- @fonte tu_imposte_redditi 206 1
For any income-based requirement for deductions, credits or benefits (also
non-tax), and for ISEE, «si tiene comunque conto anche del reddito
assoggettato alla cedolare secca». -/
def redditoRilevante (redditoComplessivo redditoCedolare : Euro) : Euro :=
  redditoComplessivo + redditoCedolare

/-- @fonte tu_imposte_redditi 206 2
Municipalities are given monitoring functions on residential leases, also
using the condominium register (art. 1130 n. 6 c.c.). -/
inductive Ente | comune | agenziaEntrate
  deriving DecidableEq
def titolareMonitoraggioLocazioni : Ente := .comune

/-- @fonte tu_imposte_redditi 206 3
While the option lasts, the right to ask for rent updates (including ISTAT
indexation) is suspended; the option «non ha effetto» unless the landlord
gave the tenant prior notice by registered letter renouncing updates. The
rule is mandatory. -/
def opzioneEfficace (raccomandataPreventivaConRinuncia : Bool) : Bool :=
  raccomandataPreventivaConRinuncia

def aggiornamentoCanoneEsigibile (opzioneInCorso : Bool) (_clausolaContrattuale : Bool) : Bool :=
  !opzioneInCorso

end A206

/-! ## Art. 207 — Locazioni brevi -/
namespace A207

/-- @fonte tu_imposte_redditi 207 1
«locazioni brevi»: residential leases «di durata non superiore a 30 giorni»,
including linen and cleaning, by natural persons outside a business,
directly or through agents or online platforms. -/
def locazioneBreve (giorni : Nat) (personaFisica fuoriImpresa usoAbitativo : Bool) : Bool :=
  giorni ≤ 30 && personaFisica && fuoriImpresa && usoAbitativo

/-- @fonte tu_imposte_redditi 207 2
Artt. 203, 204, 205 c. 1 and 206 apply, with cedolare rate 26 %, reduced to
21 % for the one unit chosen by the taxpayer in the return. -/
def aliquota (unitaIndividuataInDichiarazione : Bool) : Int :=
  if unitaIndividuataInDichiarazione then 21 else 26

def cedolare (corrispettivo : Euro) (unitaIndividuata : Bool) : Euro :=
  pct corrispettivo (aliquota unitaIndividuata) 100

/-- @fonte tu_imposte_redditi 207 3
C. 2 applies also to gross receipts of sub-leases and of onerous contracts by
a borrower for use (comodatario) letting third parties enjoy the property. -/
def ambitoEsteso (sublocazioneOComodatario stesseCondizioniComma1 : Bool) : Bool :=
  sublocazioneOComodatario && stesseCondizioniComma1

/-- @fonte tu_imposte_redditi 207 4
From tax year 2026 the regime applies only if «non piu' di due
appartamenti» per tax period are let short; otherwise the activity «si
presume svolta in forma imprenditoriale» (art. 2082 c.c.), also when through
agents or platforms. Returns (regime available, presumed business). -/
def limiteAppartamenti (anno : Anno) (appartamenti : Nat) : Bool × Bool :=
  if anno ≥ 2026 && appartamenti > 2 then (false, true) else (true, false)

theorem tre_appartamenti : limiteAppartamenti 2026 3 = (false, true) := by decide

end A207

/-! ## Art. 208 — Intermediari immobiliari e portali -/
namespace A208

/-- @fonte tu_imposte_redditi 208 1
Agents and platforms transmit the data of short-let contracts concluded
through them «entro il 30 giugno dell'anno successivo». Deadline as
(year, month, day). -/
def termineTrasmissione (annoDati : Nat) : Nat × Nat × Nat := (annoDati + 1, 6, 30)

/-- @fonte tu_imposte_redditi 208 2
Resident agents and platforms that collect or intervene in the payment
withhold, as withholding agents, «una ritenuta a titolo di acconto del 21
per cento» on rents and fees when paying the beneficiary, pay it over
(art. 3 TU versamenti) and certify it. -/
def ritenuta (residente incassaOIntervieneNelPagamento : Bool) (canone : Euro) : Euro :=
  if residente && incassaOIntervieneNelPagamento then pct canone 21 100 else 0

/-- Position of a non-resident intermediary (c. 3). -/
inductive PosizioneNonResidente
  | conSOItaliana
  | extraUEConSOinUE
  | extraUESenzaSOinUE (rappresentanteNominato : Bool)
  | ueSenzaSOItaliana (sceltaDiretta : Bool)

/-- Who fulfils the obligations of the article. -/
inductive Adempiente | soItaliana | soUE | rappresentanteFiscale | direttamente
  | gruppoResidenteSolidale
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 208 3
Non-residents with an Italian PE act through it; non-EU residents with a PE
in the EU act through that PE, otherwise appoint a fiscal representative
(art. 33 TU versamenti), failing which resident group companies are jointly
liable for the withholding; EU residents without an Italian PE may act
directly or through a representative. -/
def chiAdempie : PosizioneNonResidente → Adempiente
  | .conSOItaliana => .soItaliana
  | .extraUEConSOinUE => .soUE
  | .extraUESenzaSOinUE true => .rappresentanteFiscale
  | .extraUESenzaSOinUE false => .gruppoResidenteSolidale
  | .ueSenzaSOItaliana true => .direttamente
  | .ueSenzaSOItaliana false => .rappresentanteFiscale

/-- @fonte tu_imposte_redditi 208 4
Whoever collects or intervenes in the payment is liable for the tourist tax
(art. 4 D.Lgs. 23/2011) and the stay contribution, with recourse on the
taxpayers, and files the return cumulatively and online «entro il 30 giugno
dell'anno successivo» to the taxable event. -/
def responsabileImpostaSoggiorno (incassaOIntervieneNelPagamento : Bool) : Bool :=
  incassaOIntervieneNelPagamento

def termineDichiarazioneSoggiorno (annoPresupposto : Nat) : Nat × Nat × Nat := (annoPresupposto + 1, 6, 30)

/-- @fonte tu_imposte_redditi 208 6
From 2017 the entities that may levy the tourist tax or stay contribution
«possono … istituire o rimodulare» them, notwithstanding the freezes of
L. 208/2015 c. 26 and L. 296/2006 c. 169. -/
def puoIstituireORimodulare (anno : Nat) (enteAbilitato : Bool) : Bool := anno ≥ 2017 && enteAbilitato

end A208

/-! ## Art. 209 — Piani di risparmio a lungo termine (PIR) -/
namespace A209

/-- @fonte tu_imposte_redditi 209 1
Capital income (art. 46) other than from qualified holdings, and redditi
diversi of art. 76 c. 1 e)–h), earned outside a business by resident
individuals from PIR investments «non sono soggetti a imposizione», except
those entering taxable income. Qualified holdings per art. 76 c. 1 d),
counting family members (art. 5 c. 5) and companies they control. -/
def esente (personaFisicaResidente fuoriImpresa daPIR redditoCapitaleOArt76eh
    partecipazioneQualificata concorreAlComplessivo : Bool) : Bool :=
  personaFisicaResidente && fuoriImpresa && daPIR && redditoCapitaleOArt76eh &&
  !partecipazioneQualificata && !concorreAlComplessivo

/-- Kinds of PIR for the contribution caps. -/
inductive TipoPIR | ordinario | alternativo211c3 | enteArt286
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 209 2
A PIR is set up by investing no more than 40,000 euro per calendar year and
200,000 in total (300,000 and 1,500,000 for the art. 211 c. 3 plans; no caps
for art. 286 cc. 1, 5 entities), through a qualifying intermediary or insurer
(or a non-resident with PE or fiscal representative); a contribution of
securities counts as an onerous sale taxed under art. 306.
Returns whether a new contribution respects the caps. -/
def limiti : TipoPIR → Option (Euro × Euro)
  | .ordinario => some (4000000, 20000000)
  | .alternativo211c3 => some (30000000, 150000000)
  | .enteArt286 => none

def versamentoAmmesso (t : TipoPIR) (versatoAnno versatoTotale nuovo : Euro) : Bool :=
  match limiti t with
  | none => true
  | some (annuo, totale) => versatoAnno + nuovo ≤ annuo && versatoTotale + nuovo ≤ totale

theorem pir_limite : versamentoAmmesso .ordinario 3000000 3000000 1000000 = true := by decide
theorem pir_oltre : versamentoAmmesso .ordinario 3000000 3000000 1000001 = false := by decide

/-- Composition of a PIR during a calendar year. -/
structure Composizione where
  totale : Euro
  /-- issued by Italian-resident companies, or EU/EEA companies with an Italian PE -/
  imprese : Euro
  /-- of which: companies not in FTSE MIB or equivalent -/
  nonFtseMib : Euro
  /-- of which: companies not in FTSE MIB nor FTSE Mid Cap -/
  nonFtseMibNeMidCap : Euro := 0
  /-- of which: traded on MTFs, issued by SMEs -/
  mtfPMI : Euro := 0
  /-- venture-capital funds -/
  venture : Euro := 0
  /-- days of the year in which the composition is respected, and days of the year -/
  giorniConformi : Nat
  giorniAnno : Nat

/-- @fonte tu_imposte_redditi 209 3
For at least two thirds of each year, at least 70 % in instruments of
Italian-resident (or EU/EEA with Italian PE) companies, and that 70 % must be
at least 30 % of the total in companies outside the FTSE MIB. -/
def vincolo70_30 (c : Composizione) : Bool :=
  3 * c.giorniConformi ≥ 2 * c.giorniAnno &&
  100 * c.imprese ≥ 70 * c.totale && 100 * c.nonFtseMib ≥ 30 * c.totale

/-- @fonte tu_imposte_redditi 209 4
No more than 10 % of the total in instruments of one issuer or counterparty
(or its group), or in deposits and current accounts. The cap is a parameter
because art. 211 c. 3 raises it to 20 %. -/
def vincoloConcentrazione (limitePct : Int) (totale maxStessoEmittenteOGruppoODepositi : Euro) : Bool :=
  100 * maxStessoEmittenteOGruppoODepositi ≤ limitePct * totale

/-- @fonte tu_imposte_redditi 209 5
Units of Italian or EU/EEA funds investing at least 70 % of assets in c. 3
instruments, respecting c. 4, are qualifying investments too. -/
def oicrQualificato (residenteUESEE : Bool) (attivo inStrumentiComma3 : Euro) (rispettaComma4 : Bool) : Bool :=
  residenteUESEE && 100 * inStrumentiComma3 ≥ 70 * attivo && rispettaComma4

/-- @fonte tu_imposte_redditi 209 6
No investment in instruments of issuers resident in States not allowing an
adequate exchange of information. -/
def emittenteAmmesso (statoEmittente : StatoEstero) (residenteItalia : Bool) : Bool :=
  residenteItalia || statoEmittente.listaScambioInfo

/-- @fonte tu_imposte_redditi 209 7
Instruments must be held «per almeno cinque anni»; if sold earlier, income
realised and received during the minimum period is taxed ordinarily with
interest, without penalties, paid by the intermediary «entro il giorno 16
del secondo mese successivo alla cessione»; redemptions before five years
must be reinvested «entro novanta giorni dal rimborso».
Returns whether the exemption is lost for the instrument. -/
def detenzioneMinimaAnni : Nat := 5

def perdeEsenzione (anniDetenzione : Nat) (ceduto rimborsato : Bool) (giorniAlReinvestimento : Option Nat) : Bool :=
  if anniDetenzione ≥ 5 then false
  else if ceduto then true
  else if rimborsato then
    match giorniAlReinvestimento with
    | some g => g > 90
    | none => true
  else false

/-- Payment deadline after an early sale: (month offset, day). -/
def termineVersamento (meseCessione : Nat) : Nat × Nat := (meseCessione + 2, 16)

/-- @fonte tu_imposte_redditi 209 8
Breach of cc. 3, 4, 5 forfeits the benefit on the instruments other than
those held in compliance for the c. 7 period, with tax and interest due,
no penalties, as under c. 7. -/
def decadenzaPerVincoli (vincoliRispettati detenutoConformePer5Anni : Bool) : Bool :=
  !vincoliRispettati && !detenutoConformePer5Anni

/-- @fonte tu_imposte_redditi 209 9
Withholdings and substitute taxes applied but not due give the holder a
right to an equal sum, paid by the intermediary and set off against its own
payments, without the caps of art. 63 TU adempimenti and art. 3 c. 10 TU
versamenti. -/
def sommaSpettante (ritenuteApplicate ritenuteDovute : Euro) : Euro :=
  max 0 (ritenuteApplicate - ritenuteDovute)

/-- @fonte tu_imposte_redditi 209 10
Losses on PIR instruments offset gains taxed under cc. 7, 8 in the same plan
«nello stesso periodo d'imposta e nei successivi ma non oltre il quarto»; on
closure, they can be carried to another administered account of the holder
or deducted under art. 77 c. 6, within the fourth period after realisation. -/
def perditaUtilizzabile (annoRealizzo annoUtilizzo : Nat) : Bool :=
  annoUtilizzo ≥ annoRealizzo && annoUtilizzo ≤ annoRealizzo + 4

/-- @fonte tu_imposte_redditi 209 11
For instruments of the same homogeneous class «si considerano ceduti per
primi i titoli acquistati per primi» (FIFO) at the weighted average cost of
the year of purchase. Given lots (year, quantity, total cost), the cost of
selling `q` units. -/
def costoFIFO : List (Nat × Nat × Euro) → Nat → Euro
  | [], _ => 0
  | _, 0 => 0
  | (_, n, c) :: rest, q =>
    if q ≤ n then (if n = 0 then 0 else c * q / n) else c + costoFIFO rest (q - n)

/-- @fonte tu_imposte_redditi 209 12
Moving the plan to another intermediary «non rileva ai fini del computo dei
cinque anni». -/
def anniDetenzioneDopoTrasferimento (anniPresso1 anniPresso2 : Nat) : Nat := anniPresso1 + anniPresso2

/-- @fonte tu_imposte_redditi 209 13
One ordinary PIR per person (several only at the same intermediary or
insurer), any number of art. 211 c. 3 plans, caps of c. 2 always applying;
each plan has a single holder; the intermediary obtains a self-declaration
that no other ordinary PIR exists elsewhere. -/
def titolaritaAmmessa (pianiOrdinariPressoAltriIntermediari : Nat) (titolariDelPiano : Nat)
    (autocertificazione : Bool) : Bool :=
  pianiOrdinariPressoAltriIntermediari = 0 && titolariDelPiano = 1 && autocertificazione

/-- @fonte tu_imposte_redditi 209 14
The intermediary «tiene separata evidenza» of the sums invested in different
years and of the qualifying investments. -/
def obbligoSeparataEvidenza (intermediarioDelPiano : Bool) : Bool := intermediarioDelPiano

/-- @fonte tu_imposte_redditi 209 15
Transfer on death of instruments held in the plan «non e' soggetto
all'imposta sulle successioni e donazioni». -/
def impostaSuccessione (inPIR : Bool) (impostaOrdinaria : Euro) : Euro := if inPIR then 0 else impostaOrdinaria

end A209

/-! ## Art. 210 — PIR costituiti nel 2019 -/
namespace A210

/-- @fonte tu_imposte_redditi 210 1
The following commi apply to PIR «costituiti a decorrere dal 1° gennaio
2019» (the heading limits them to 2019; see the report). -/
def applicabile (annoCostituzione : Nat) : Bool := annoCostituzione ≥ 2019

/-- @fonte tu_imposte_redditi 210 2
70 % in qualifying companies for two thirds of the year; of the total at
least 5 % in SME instruments traded on MTFs, 30 % outside the FTSE MIB and
5 % in venture-capital funds (c. 3). -/
def vincoli (c : A209.Composizione) : Bool :=
  3 * c.giorniConformi ≥ 2 * c.giorniAnno &&
  100 * c.imprese ≥ 70 * c.totale && 100 * c.mtfPMI ≥ 5 * c.totale &&
  100 * c.nonFtseMib ≥ 30 * c.totale && 100 * c.venture ≥ 5 * c.totale

/-- @fonte tu_imposte_redditi 210 3
Venture-capital funds: funds investing at least 70 % of capital raised in
unlisted SMEs (rec. 2003/361/CE) resident in Italy or EU/EEA with an Italian
PE, each SME meeting one of the alternative requirements of art. 21 par. 3
a)–c) reg. (UE) 651/2014. -/
def fondoVentureCapital (raccolto inPMINonQuotate : Euro) (ogniPMIRequisitiArt21 : Bool) : Bool :=
  100 * inPMINonQuotate ≥ 70 * raccolto && ogniPMIRequisitiArt21

/-- @fonte tu_imposte_redditi 210 4
Cc. 1-3 apply within reg. (UE) 651/2014 (artt. 21, 23), «si applicano agli
investimenti effettuati fino al 31 dicembre 2020»; the Minister of
enterprises handles EU and State-aid register obligations.
@parziale the State-aid limits of reg. 651/2014 are external -/
def investimentoCoperto (annoInvestimento : Nat) (rispettaReg651 : Bool) : Bool :=
  annoInvestimento ≤ 2020 && rispettaReg651

end A210

/-! ## Art. 211 — PIR costituiti dal 2020 -/
namespace A211

/-- @fonte tu_imposte_redditi 211 1
Cc. 2-5 apply to PIR set up from 1 January 2020. -/
def applicabile (annoCostituzione : Nat) : Bool := annoCostituzione ≥ 2020

/-- @fonte tu_imposte_redditi 211 2
70 % (directly or indirectly) in qualifying companies for two thirds of the
year; of the total at least 25 % outside FTSE MIB and a further 5 % outside
FTSE MIB and FTSE Mid Cap. -/
def vincoli (c : A209.Composizione) : Bool :=
  3 * c.giorniConformi ≥ 2 * c.giorniAnno &&
  100 * c.imprese ≥ 70 * c.totale && 100 * c.nonFtseMib ≥ 25 * c.totale &&
  100 * c.nonFtseMibNeMidCap ≥ 5 * c.totale

/-- @fonte tu_imposte_redditi 211 3
«PIR alternativi»: if for two thirds of the year at least 70 % is in
instruments, loans or receivables of qualifying companies outside FTSE MIB
and Mid Cap, the concentration cap of art. 209 c. 4 «e' elevato al 20 per
cento». -/
def pirAlternativo (c : A209.Composizione) : Bool :=
  3 * c.giorniConformi ≥ 2 * c.giorniAnno && 100 * c.nonFtseMibNeMidCap ≥ 70 * c.totale

def limiteConcentrazione (alternativo : Bool) : Int := if alternativo then 20 else 10

/-- Phase of a fund for c. 4. -/
inductive FaseOICR
  | primaDellaDataRegolamento | regime | dismissione | raccoltaORiduzione (mesiSospensione : Nat)

/-- @fonte tu_imposte_redditi 211 4
For qualifying funds (art. 209 c. 5) the constraints a) must be met by the
date in the fund rules; b) cease when the fund starts selling to repay
investors; c) are suspended while raising or reducing capital, «purche'
tale sospensione non sia superiore a 12 mesi». Returns whether constraints
must hold now. -/
def vincoliApplicati : FaseOICR → Bool
  | .primaDellaDataRegolamento => false
  | .regime => true
  | .dismissione => false
  | .raccoltaORiduzione m => m > 12

/-- @fonte tu_imposte_redditi 211 5
For what cc. 1 and 2 do not provide, artt. 209 and 210 apply «in quanto
compatibili». -/
def rinvio : List String := ["209", "210"]

/-- @fonte tu_imposte_redditi 211 6
Plans set up between 1 January and 31 December 2019 follow artt. 209 and 210. -/
def regime2019 (annoCostituzione : Nat) : Bool := annoCostituzione = 2019

end A211

/-! ## Art. 212 — Carried interest -/
namespace A212

/-- Facts on enhanced-rights instruments held by managers. -/
structure Carried where
  /-- total actual outlay of all employees and directors (c. 2 and c. 3 included) -/
  esborsoEffettivo : Euro
  /-- total fund investment, or net equity for companies -/
  investimentoOPatrimonio : Euro
  /-- b) returns accrue only after all investors recover capital and the hurdle,
  or on change of control at a price at least equal -/
  hurdleRispettato : Bool
  /-- c) held for at least 5 years, or until earlier change of control or of manager -/
  anniDetenzione : Nat
  cambioControlloOGestore : Bool

/-- @fonte tu_imposte_redditi 212 1
Proceeds of enhanced-rights shares held by employees and directors «si
considerano in ogni caso redditi di capitale o redditi diversi se» a) the
outlay is at least 1 % of the total investment or net equity; b) hurdle;
c) five-year holding or earlier change of control / manager. -/
def redditoFinanziario (c : Carried) : Bool :=
  100 * c.esborsoEffettivo ≥ c.investimentoOPatrimonio && c.hurdleRispettato &&
  (c.anniDetenzione ≥ 5 || c.cambioControlloOGestore)

/-- @fonte tu_imposte_redditi 212 2
The outlay includes the amount taxed as employment or self-employment income
in kind on grant (or what would have been taxed if resident). -/
def esborsoConTassatoInNatura (versato tassatoInNatura : Euro) : Euro := versato + tassatoInNatura

/-- @fonte tu_imposte_redditi 212 3
The outlay also counts amounts subscribed in instruments without enhanced
rights. -/
def esborsoComplessivo (rafforzati ordinari tassatoInNatura : Euro) : Euro :=
  rafforzati + ordinari + tassatoInNatura

/-- @fonte tu_imposte_redditi 212 4
Applies to Italian entities and those in States allowing an adequate
exchange of information. -/
def entitaAmmessa (residenteItalia : Bool) (s : StatoEstero) : Bool := residenteItalia || s.listaScambioInfo

/-- @fonte tu_imposte_redditi 212 5
Applies to proceeds «percepiti a decorrere dal 24 aprile 2017». Dates as
yyyymmdd. -/
def ratione (dataPercezione : Nat) : Bool := dataPercezione ≥ 20170424

end A212

/-! ## Art. 213 — Rendite vitalizie previdenziali in costituzione -/
namespace A213

/-- @fonte tu_imposte_redditi 213 1
Insurers apply the substitute tax at the art. 307 rate on the net result
accrued each period (art. 257 cc. 5, 8 apply); for contracts with insurers
in free provision of services, the taxpayer applies it in the period the
right to the benefit accrues, under art. 46 c. 1 m), paying it with the
balance of income taxes. Returns who applies it and the tax. -/
def imposta (aliquotaArt307 : Frazione) (risultatoNetto : Euro) : Euro := quota risultatoNetto aliquotaArt307

def chiApplica (liberaPrestazioneServizi : Bool) : Applicante :=
  if liberaPrestazioneServizi then .contribuente else .impresaAssicurazione

end A213

/-! ## Art. 214 — Forze di polizia e forze armate -/
namespace A214

/-- @fonte tu_imposte_redditi 214 1
Within the spending cap (53.1 M euro 2018, 47.2 M 2019-2021, 35.4 M 2022,
34.4 M 2023, 29.5 M 2024, 23.6 M 2025, 19 M from 2026, plus the increases
a)–e) from 2019), police and armed-forces personnel with employment income
«non superiore, in ciascun anno precedente, a euro 28.000» get an IRPEF and
surcharges reduction on their accessory pay; the amount and the possible
raise of the 28,000 threshold are set yearly by DPCM.
@parziale the reduction amount is fixed by DPCM, taken as input -/
def limiteBase (anno : Nat) : Euro :=
  if anno = 2018 then 5310000000
  else if anno ≤ 2021 then 4720000000
  else if anno = 2022 then 3540000000
  else if anno = 2023 then 3440000000
  else if anno = 2024 then 2950000000
  else if anno = 2025 then 2360000000
  else 1900000000

def incremento (anno : Nat) : Euro :=
  if anno = 2019 then 4805000
  else if anno = 2020 then 700868000
  else if anno = 2021 then 1021599800
  else if anno = 2022 then 547617200
  else if anno ≥ 2023 then 1725000000
  else 0

def limiteSpesa (anno : Nat) : Euro := limiteBase anno + incremento anno

def beneficiario (forzePoliziaOArmate : Bool) (redditoLavoroAnnoPrecedente sogliaDPCM : Euro) : Bool :=
  forzePoliziaOArmate && redditoLavoroAnnoPrecedente ≤ max 2800000 sogliaDPCM

def riduzione (beneficiario : Bool) (riduzioneDPCM : Euro) : Euro := if beneficiario then riduzioneDPCM else 0

theorem limite2026 : limiteSpesa 2026 = 1900000000 + 1725000000 := by decide

end A214

/-! ## Art. 215 — Collaborazioni esenti -/
namespace A215

/-- @fonte tu_imposte_redditi 215 1
The allowances of art. 1 c. 1 a), b) DL 105/2003 (tutoring grants) follow
art. 10-bis D.Lgs. 446/1997 (IRAP), art. 222 c. 1 (exemption of study
grants) and, for social security, art. 2 cc. 26 ff. L. 335/1995. -/
def esenteComeBorsaArt222 (assegnoDL105ab : Bool) : Bool := assegnoDL105ab

/-- The three regimes c. 1 attaches to the allowances. -/
structure Trattamento where
  /-- IRPEF exemption of art. 222 c. 1 -/
  esenteIRPEFArt222c1 : Bool
  /-- IRAP treatment of art. 10-bis D.Lgs. 446/1997 -/
  irapArt10bis : Bool
  /-- social-security rules of art. 2 cc. 26 ff. L. 335/1995 -/
  previdenzaL335art2c26 : Bool
  deriving DecidableEq, Repr

def trattamento (assegnoDL105ab : Bool) : Trattamento :=
  ⟨assegnoDL105ab, assegnoDL105ab, assegnoDL105ab⟩

/-- @fonte tu_imposte_redditi 215 2
Student part-time collaborations (art. 11 c. 1 D.Lgs. 68/2012) carry a fee
«esente da imposte, entro il limite di euro 3.500 annui»; not employment and
not relevant for public competitions; the hourly rate is set by the
university, which insures against accidents. Returns the taxable excess. -/
def eccedenzaImponibile (corrispettivo : Euro) : Euro := max 0 (corrispettivo - 350000)

def lavoroSubordinato : Bool := false

end A215

end LeanLeggi.Codice.ImposteRedditi.ParteC
