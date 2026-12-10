import LeanLeggi.Codice.ImposteRedditi.VocabolarioD
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 281–289
Banks under resolution, IFRS 9, pension-fund qualified investments,
agricultural companies, energy from farms, young farmers.

@nonnormativo tu_imposte_redditi 287 2 pure delegation to a ministerial decree («sono dettate le modalita' applicative del comma 1»)
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteD
open LeanLeggi.Codice

/-! ## Art. 281 — BCC: limits of art. 93 c. 1 not applicable -/

/-- @fonte tu_imposte_redditi 281 1
«non si applicano i limiti di cui all'articolo 93, comma 1, secondo periodo,
alla quota di perdita derivante dalla deduzione dei componenti negativi di
reddito di cui all'articolo 278, comma 1; … la perdita si presume
prioritariamente derivante dalla deduzione di detti componenti negativi.»
For a BCC (art. 33 TUB) in a period where art. 362 c. 2 applies, returns the
part of the loss exempt from the art. 93 limit: the loss is imputed first to
the art. 278 components. -/
def perditaSenzaLimite93 (bcc periodoArt362c2 : Bool) (perdita componentiArt278c1 : Euro) : Euro :=
  if bcc && periodoArt362c2 then max 0 (min perdita componentiArt278c1) else 0

/-! ## Art. 282 — DTA conversion for an entity under resolution -/

/-- Facts on the resolution of an entity (D.Lgs. 180/2015). -/
structure FattiRisoluzione where
  /-- azioni di risoluzione adopted (art. 1 c. 1 f) D.Lgs. 180/2015) -/
  azioniRisoluzione : Bool
  /-- date of start of the resolution -/
  avvio : Data
  /-- DTAs on art. 278 c. 1 components in the reference accounting position -/
  dtaSituazioneRiferimento : Euro

/-- @fonte tu_imposte_redditi 282 1
«la trasformazione in credito d'imposta delle attivita' per imposte
anticipate … decorre dalla data di avvio della risoluzione e opera sulla base
dei dati della medesima situazione contabile.» Returns the DTAs converted and
the date from which the conversion runs. -/
def trasformazioneRisoluzione (f : FattiRisoluzione) : Option (Euro × Data) :=
  if f.azioniRisoluzione then some (f.dtaSituazioneRiferimento, f.avvio) else none

/-- @fonte tu_imposte_redditi 282 1
Second period: «Con decorrenza dal periodo d'imposta in corso alla data di
avvio della risoluzione non sono deducibili i componenti negativi
corrispondenti alle attivita' per imposte anticipate trasformate». -/
def componenteDeducibile282 (periodoDaAvvio corrispondeADtaTrasformata : Bool) : Bool :=
  !(periodoDaAvvio && corrispondeADtaTrasformata)

/-- @fonte tu_imposte_redditi 282 2
«Il comma 1 si applica a decorrere dal 16 novembre 2015.» -/
def art282c1Applicabile (d : Data) : Bool := Data.le ⟨2015, 11, 16⟩ d

/-- @fonte tu_imposte_redditi 282 3
«I versamenti effettuati dal Fondo di risoluzione nazionale all'ente-ponte non
si considerano sopravvenienze attive.» -/
def sopravvenienzaAttiva282 (versamentoFondoAEntePonte : Bool) (altrimentiSopravvenienza : Bool) : Bool :=
  altrimentiSopravvenienza && !versamentoFondoAEntePonte

/-! ## Art. 283 — Transfer to an ente-ponte -/

/-- @fonte tu_imposte_redditi 283 1
«non costituisce realizzo di plusvalenze o minusvalenze ai fini dell'imposta
sul reddito delle societa' e dell'imposta regionale … I beni ricevuti
dall'ente-ponte sono valutati fiscalmente in base agli ultimi valori fiscali
riconosciuti in capo all'ente cedente.» Returns (gain realized, tax value at
the bridge entity). -/
def cessioneEntePonte (ultimoValoreFiscaleCedente : Euro) : Euro × Euro :=
  (0, ultimoValoreFiscaleCedente)

/-- Tax position of the transferor entity relevant to art. 283 c. 2. -/
structure PosizioneCedente where
  componentiNonAncoraDedotti : Euro
  componentiNonAncoraTassati : Euro
  deduzioniRiallineamento : Euro
  perditeArt93 : Euro

/-- @fonte tu_imposte_redditi 283 2
«l'ente-ponte subentra nella posizione dell'ente sottoposto a risoluzione …
Le perdite di cui all'articolo 93 dell'ente sottoposto a risoluzione sono
portate in diminuzione del reddito dell'ente-ponte.» The bridge entity
inherits the whole position from the date the transfer takes effect. -/
def subentroEntePonte (p : PosizioneCedente) (dataEffetto oggi : Data) : PosizioneCedente :=
  if Data.le dataEffetto oggi then p else ⟨0, 0, 0, 0⟩

/-! ## Art. 284 — Entity under resolution -/

/-- @fonte tu_imposte_redditi 284 1
Higher or lower values from the reduction or conversion of capital
instruments (D.Lgs. 180/2015 tit. IV capo II; art. 52 c. 1 a) ii)–iii))
«non concorrono alla formazione del reddito complessivo … e alla
determinazione del valore della produzione netta» of the issuer. -/
def concorreRiduzioneStrumenti (derivaDaRiduzioneOConversione : Bool) : Bool :=
  !derivaDaRiduzioneOConversione

/-- @fonte tu_imposte_redditi 284 2
Values from a resolution measure (art. 39 c. 1 d)), contributions of the
resolution fund and DGS payments «non concorrono … per la parte che eccede
le perdite fiscali pregresse e di periodo, di cui all'articolo 93»; the 80 %
limit is ignored and losses transferred to the national consolidation
(art. 126) and not yet used also count. Returns the part that does concur. -/
def concorreMisuraRisoluzione (valori perditePregresseEDiPeriodo perditeConsolidatoNonUtilizzate : Euro) : Euro :=
  max 0 (min valori (perditePregresseEDiPeriodo + perditeConsolidatoNonUtilizzate))

/-! ## Art. 285 — IFRS 9 expected credit losses -/

/-- Tax to which the deduction applies. -/
inductive ImpostaIfrs9 | ires | irap
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 285 1
«deducibili … per il 10 per cento del loro ammontare nel periodo d'imposta di
prima adozione dell'IFRS 9 e per il restante 90 per cento in quote costanti
nei nove periodi d'imposta successivi.» Base schedule: 10 % in each of the
ten periods starting from first adoption. `y` = year of the period. -/
def quotaBaseIfrs9 (ammontare : Euro) (annoPrimaAdozione y : Nat) : Euro :=
  if annoPrimaAdozione ≤ y && y ≤ annoPrimaAdozione + 9 then pct ammontare 10 100 else 0

/-- @fonte tu_imposte_redditi 285 2
The same schedule applies for IRAP to subjects of artt. 6 and 7 D.Lgs.
446/1997, limited to credits towards customers. -/
def ambitoIfrs9 (t : ImpostaIfrs9) (soggettoArt115c3 soggettoArt6o7Irap versoClientela : Bool) : Bool :=
  versoClientela && match t with
    | .ires => soggettoArt115c3
    | .irap => soggettoArt6o7Irap

/-- @fonte tu_imposte_redditi 285 3
«In deroga all'articolo 3 della legge 27 luglio 2000, n. 212, … si applicano
in sede di prima adozione dell'IFRS 9 anche se effettuata in periodi
d'imposta precedenti a quello in corso al 1° gennaio 2019.» No lower bound
on the year of first adoption: only first adoption matters. -/
def applicabileIfrs9 (inSedePrimaAdozione : Bool) (_annoPrimaAdozione : Nat) : Bool :=
  inSedePrimaAdozione

/-- @fonte tu_imposte_redditi 285 4
The 10 % share for the period in progress at 31.12.2019 «e' differita al
periodo d'imposta in corso al 31 dicembre 2028».
@fonte tu_imposte_redditi 285 5
The shares for 2025 and 2026 are deferred «in quote costanti» to 2026 and
the three following (4 shares) and to 2027 and the two following (3 shares).
Deduction actually due in year `y` after the deferrals. -/
def deduzioneIfrs9 (ammontare : Euro) (p0 y : Nat) : Euro :=
  let q := quotaBaseIfrs9 ammontare p0
  (if y == 2019 || y == 2025 || y == 2026 then 0 else q y)
  + (if y == 2028 then q 2019 else 0)
  + (if 2026 ≤ y && y ≤ 2029 then q 2025 / 4 else 0)
  + (if 2027 ≤ y && y ≤ 2029 then q 2026 / 3 else 0)

/-- With first adoption in 2018, the whole amount is still deducted overall. -/
theorem ifrs9_totale :
    ((List.range 15).map (fun i => deduzioneIfrs9 1200 2018 (2018 + i))).foldl (· + ·) 0 = 1200 := by
  decide

/-! ## Art. 286 — Qualified investments of pension entities -/

/-- Kinds of qualified investment, c. 2 (a)–(d). -/
inductive InvestimentoQualificato
  /-- a) shares of enterprises resident in Italy (art. 82) or in EU/EEA with a PE in Italy -/
  | azioniImprese
  /-- b) units of OICR resident in Italy/EU/EEA investing mainly in a) -/
  | quoteOicr
  /-- c) loans via lending platforms run by art. 106 / art. 114 TUB or EU-authorized supervised entities -/
  | prestitiPiattaforme
  /-- d) units of Venture Capital Funds resident in Italy/EU/EEA -/
  | fondiVentureCapital
  deriving DecidableEq, Repr

/-- Facts about a candidate investment for c. 2. -/
structure FattiInvestimento where
  tipo : InvestimentoQualificato
  /-- a), b), d): issuer/fund resident in Italy (art. 82) or EU/EEA -/
  residenzaItaliaUeSee : Bool
  /-- a): if resident in EU/EEA, has a stabile organizzazione in Italy -/
  stabileOrganizzazioneSeEstera : Bool
  /-- b): the OICR invests mainly in instruments of a) -/
  prevalentementeInA : Bool
  /-- c): platform run by an entity of art. 106 or 114 TUB, or supervised EU-authorized operator -/
  gestorePiattaformaAmmesso : Bool
  /-- d): each PMI meets one of the alternative requirements of art. 21 par. 3 a)–c) Reg. (UE) 651/2014 -/
  pmiRequisitiArt21 : Bool

/-- @fonte tu_imposte_redditi 286 2
«Le somme indicate al comma 1 devono essere investite in» a)–d).
@parziale in d) the sentence «L'importo totale delle risorse e' investito … in ciascuna PMI, entro la durata del FVC» states no amount; only the PMI requirement is encoded -/
def investimentoQualificato (f : FattiInvestimento) : Bool :=
  match f.tipo with
  | .azioniImprese => f.residenzaItaliaUeSee && f.stabileOrganizzazioneSeEstera
  | .quoteOicr => f.residenzaItaliaUeSee && f.prevalentementeInA
  | .prestitiPiattaforme => f.gestorePiattaformaAmmesso
  | .fondiVentureCapital => f.residenzaItaliaUeSee && f.pmiRequisitiArt21

/-- @fonte tu_imposte_redditi 286 1
Enti di previdenza obbligatoria (D.Lgs. 509/1994, 103/1996) «possono
destinare somme, fino al 10 per cento dell'attivo patrimoniale risultante dal
rendiconto dell'esercizio precedente» to qualified investments and PIR
(art. 209 c. 1); art. 209 c. 13 first period does not apply to them. -/
def destinazioneAmmessa (sommeDestinate attivoEsercizioPrecedente : Euro) : Bool :=
  sommeDestinate ≤ pct attivoEsercizioPrecedente 10 100

/-- @fonte tu_imposte_redditi 286 5
Same 10 % ceiling for forme di previdenza complementare (D.Lgs. 252/2005);
art. 209 c. 13 first period does not apply. -/
def destinazioneAmmessaPrevidenzaComplementare (sommeDestinate attivoEsercizioPrecedente : Euro) : Bool :=
  destinazioneAmmessa sommeDestinate attivoEsercizioPrecedente

/-- Minimum VC share of the qualified basket for year `y`, in percent:
3 % from 1.1.2025, 5 % for 2026, 10 % from 2027. -/
def sogliaVentureCapital (y : Nat) : Option Int :=
  if y ≥ 2027 then some 10 else if y == 2026 then some 5 else if y == 2025 then some 3 else none

/-- @fonte tu_imposte_redditi 286 3
Income (other than from partecipazioni qualificate, art. 76 c. 1 d)) from
qualified investments «sono esenti … purche' gli investimenti qualificati in
quote o azioni di Fondi per il Venture Capital … siano almeno pari al 3 per
cento … per l'anno 2026 … 5 per cento … a partire dall'anno 2027, … 10 per
cento del paniere … risultanti dal rendiconto dell'esercizio precedente».
Before 2025 no VC condition applies. -/
def redditoEsente286 (y : Nat) (daPartecipazioneQualificata : Bool) (vcEsPrec panieraEsPrec : Euro) : Bool :=
  !daPartecipazioneQualificata &&
    match sogliaVentureCapital y with
    | none => true
    | some s => vcEsPrec * 100 ≥ s * panieraEsPrec

/-- Consequence of an early disposal (c. 4, c. 7). -/
structure EffettoCessioneAnticipata where
  /-- substitute tax due on the income of the sale and of the holding period -/
  impostaSostitutiva : Euro
  interessi : Euro
  sanzioni : Euro
  scadenzaVersamento : Data

/-- @fonte tu_imposte_redditi 286 4
Hold for at least five years; on an earlier sale the income realized and
received «sono soggetti a imposta sostitutiva in misura corrispondente a
quella prevista dalle norme ordinarie, unitamente agli interessi, senza
applicazione di sanzioni», paid «entro il giorno 16 del secondo mese
successivo alla cessione». `mesiDetenzione` counts months held. -/
def cessioneAnticipata286 (mesiDetenzione : Nat) (redditi aliquotaOrdinariaPct interessi : Int) (dataCessione : Data) :
    Option EffettoCessioneAnticipata :=
  if mesiDetenzione < 60 then
    some ⟨pct redditi aliquotaOrdinariaPct 100, interessi, 0, giorno16MeseSuccessivo dataCessione 2⟩
  else none

/-- @fonte tu_imposte_redditi 286 4
Third period: on redemption or maturity before five years «le somme
conseguite devono essere reinvestite … entro novanta giorni». -/
def reinvestimentoTempestivo (giorniDalRimborso : Nat) (reinvestitoInStrumentiC2 : Bool) : Bool :=
  reinvestitoInStrumentiC2 && giorniDalRimborso ≤ 90

/-- @fonte tu_imposte_redditi 286 6
«Gli strumenti finanziari oggetto di investimento qualificato ai sensi del
comma 5 devono essere detenuti per almeno cinque anni.» -/
def detenzioneMinima286 (mesiDetenzione : Nat) : Bool := mesiDetenzione ≥ 60

/-- @fonte tu_imposte_redditi 286 7
Pension funds: income from c. 5 investments is exempt and does not enter the
base of the art. 257 tax, under the same VC thresholds as c. 3; for the
pension benefits it increases the part already taxed; on a sale before five
years the income is taxed at the art. 257 rate, without sanctions, with
interest, by the 16th of the second month; on early redemption reinvest
within 90 days (see `reinvestimentoTempestivo`).
Returns: (exempt?, part added to «redditi gia' assoggettati ad imposta»). -/
def esenzionePrevidenzaComplementare (y : Nat) (vcEsPrec panieraEsPrec reddito : Euro) : Bool × Euro :=
  let es := redditoEsente286 y false vcEsPrec panieraEsPrec
  (es, if es then reddito else 0)

/-- @fonte tu_imposte_redditi 286 7
Early sale by a pension fund: substitute tax at the art. 257 rate (cc. 1–9)
on income realized and income that escaped the base during the holding
period. -/
def cessioneAnticipataPrevidenza (mesiDetenzione : Nat) (redditiNonTassati aliquotaArt257Pct interessi : Int)
    (dataCessione : Data) : Option EffettoCessioneAnticipata :=
  cessioneAnticipata286 mesiDetenzione redditiNonTassati aliquotaArt257Pct interessi dataCessione

/-- @fonte tu_imposte_redditi 286 8
cc. 5–7 and 10–12 apply to Italian sub-accounts of PEPP (Reg. (UE)
2019/1238). -/
def regimePrevidenzaApplicabile (formaPrevidenzaComplementare sottocontoItalianoPepp : Bool) : Bool :=
  formaPrevidenzaComplementare || sottocontoItalianoPepp

/-- Non-resident recipient documentation for c. 9. -/
structure DocumentiNonResidente where
  dichiarazioneCondizioniEImpegno : Bool
  prospettiContabili : Bool

/-- @fonte tu_imposte_redditi 286 9
The withholding of art. 55 and the substitute tax of art. 57 TU versamenti
do not apply to dividends paid to the non-residents of art. 55 c. 4 second
period from qualified investments up to 10 % of the prior-year assets,
«nel rispetto della condizione di cui al comma 6», provided the beneficial
owner files the declaration and the accounts. Returns whether the exemption
applies. (The paying agents' annual reporting duty is `obbligoComunicazione286`.) -/
def esenzioneRitenutaNonResidenti (soggettoArt55c4 : Bool) (investimenti attivoEsPrec : Euro)
    (detenzioneC6 : Bool) (d : DocumentiNonResidente) : Bool :=
  soggettoArt55c4 && destinazioneAmmessa investimenti attivoEsPrec && detenzioneC6
    && d.dichiarazioneCondizioniEImpegno && d.prospettiContabili

/-- @fonte tu_imposte_redditi 286 9
Fourth period: payers «sono obbligati a comunicare annualmente all'Agenzia
delle entrate i dati relativi alle operazioni compiute nell'anno
precedente». -/
def obbligoComunicazione286 (corrispondeUtiliANonResidentiArt55c4 : Bool) : Bool :=
  corrispondeUtiliANonResidentiArt55c4

/-- @fonte tu_imposte_redditi 286 10
The recipient must declare the conditions of cc. 1 and 5, the commitment to
hold «per almeno 5 anni», and that the income is not from partecipazioni
qualificate. -/
def dichiarazionePercettoreValida (condizioniC1oC5 impegno5Anni nonPartecipazioniQualificate : Bool) : Bool :=
  condizioniC1oC5 && impegno5Anni && nonPartecipazioniQualificate

/-- @fonte tu_imposte_redditi 286 11
«devono tenere separata evidenza delle somme destinate agli investimenti
qualificati». -/
def obbligoSeparataEvidenza (soggettoC1C5oC9 : Bool) : Bool := soggettoC1C5oC9

/-- @fonte tu_imposte_redditi 286 12
Losses on qualified instruments «sono deducibili dalle plusvalenze o proventi
realizzati nelle successive operazioni nello stesso periodo di imposta e nei
successivi ma non oltre il quarto» (or under art. 77 c. 6); for pension funds
they enter the art. 257 base instead. Returns whether a loss of period `p0`
can offset a gain of period `p`. -/
def minusvalenzaCompensabile (previdenzaComplementare : Bool) (p0 p : Nat) : Bool :=
  !previdenzaComplementare && p0 ≤ p && p ≤ p0 + 4

/-! ## Art. 287 — Agricultural companies -/

/-- @fonte tu_imposte_redditi 287 1
Società di persone, s.r.l. and cooperatives qualifying as società agricola
(art. 2 D.Lgs. 99/2004) «possono optare per l'imposizione dei redditi ai
sensi dell'articolo 34». -/
def opzioneArt34Ammessa (t : TipoSoggetto) (srlOCooperativa societaAgricola : Bool) : Bool :=
  societaAgricola && (t == .societaSemplice || t == .snc || t == .sas || srlOCooperativa)

/-! ## Art. 288 — Energy produced by farmers -/

/-- Source of energy for c. 1. -/
inductive FonteEnergia | agroforestale | fotovoltaica
  deriving DecidableEq, Repr

/-- Agrarian ceiling in kWh/year. -/
def limiteAgrarieta : FonteEnergia → Nat
  | .agroforestale => 2400000
  | .fotovoltaica => 260000

/-- @fonte tu_imposte_redditi 288 1
Up to 2,400,000 kWh/year (agroforestry) and 260,000 kWh/year (photovoltaic)
the production is an attività connessa (art. 2135 c.c.) yielding reddito
agrario; above, income = 25 % of the VAT-registered consideration for the
energy sold (excluding the incentive), unless the ordinary method is
opted for. Returns `none` for reddito agrario, else the business income. -/
def redditoEnergia (fonte : FonteEnergia) (kWh : Nat) (corrispettiviEnergiaSenzaIncentivo : Euro)
    (opzioneOrdinaria : Bool) (redditoOrdinario : Euro) : Option Euro :=
  if kWh ≤ limiteAgrarieta fonte then none
  else if opzioneOrdinaria then some redditoOrdinario
  else some (pct corrispettiviEnergiaSenzaIncentivo 25 100)

/-- What a farmer produces and sells under c. 1. -/
inductive ProdottoAgroforestale
  | energia (fonte : FonteEnergia) (kWh : Nat)
  /-- carburanti e prodotti chimici di origine agroforestale -/
  | carburantiOChimici (provenientiPrevalentementeDalFondo : Bool)
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 288 1
First period: production and sale by an imprenditore agricolo of renewable
energy within the ceilings, and of agroforestry fuels and chemicals
«provenienti prevalentemente dal fondo», «costituiscono attivita' connesse ai
sensi dell'articolo 2135, terzo comma, del codice civile e si considerano
produttive di reddito agrario». -/
def redditoAgrario288 (imprenditoreAgricolo : Bool) : ProdottoAgroforestale → Bool
  | .energia f k => imprenditoreAgricolo && k ≤ limiteAgrarieta f
  | .carburantiOChimici prev => imprenditoreAgricolo && prev

/-- @fonte tu_imposte_redditi 288 1
Second period: the 25 % coefficient is for «persone fisiche, … societa'
semplici e … altri soggetti di cui all'articolo 287, comma 1». -/
def soggettoCoefficiente288 (t : TipoSoggetto) (srlOCooperativaAgricola : Bool) : Bool :=
  t == .personaFisica || t == .societaSemplice || opzioneArt34Ammessa t srlOCooperativaAgricola true

/-- @fonte tu_imposte_redditi 288 2
Ground-mounted PV above the c. 1 ceiling «determinano il reddito d'impresa
nei modi ordinari» (no 25 % coefficient).
@fonte tu_imposte_redditi 288 3
Only for plants whose installation was completed after 31.12.2025 (proved by
GAUDI registration as «impianto realizzato»). -/
def redditoEnergiaFotovoltaicoATerra (kWh : Nat) (fineLavori : Data) (corrispettivi redditoOrdinario : Euro)
    (opzioneOrdinaria moduliATerra : Bool) : Option Euro :=
  if moduliATerra && Data.lt ⟨2025, 12, 31⟩ fineLavori && kWh > limiteAgrarieta .fotovoltaica then
    some redditoOrdinario
  else redditoEnergia .fotovoltaica kWh corrispettivi opzioneOrdinaria redditoOrdinario

theorem energia_sotto_soglia : redditoEnergia .fotovoltaica 260000 100000 false 0 = none := by decide
theorem energia_coefficiente : redditoEnergia .fotovoltaica 300000 100000 false 0 = some 25000 := by decide

/-! ## Art. 289 — Young farmers -/

/-- Conditions of c. 2. -/
structure CondizioniGiovaniAgricoltori where
  soggettoArt2L36_2024 : Bool
  altraImpresaAgricolaNeiTreAnniPrecedenti : Bool
  obblighiPrevidenzialiAssicurativiAdempiuti : Bool
  trasferimentoAziendaPreesistente : Bool
  nuovaCostituzioneRispettoAPrecedenti : Bool

/-- @fonte tu_imposte_redditi 289 2
Benefit granted if no other farming business in the three preceding years,
obligations met, and not a transfer of a pre-existing business or a new
entity replacing a previous one.
@parziale the EU state-aid compliance and the Ministry's handling of the State-aid register are not encoded -/
def beneficioGiovaniAmmesso (c : CondizioniGiovaniAgricoltori) : Bool :=
  c.soggettoArt2L36_2024 && !c.altraImpresaAgricolaNeiTreAnniPrecedenti
    && c.obblighiPrevidenzialiAssicurativiAdempiuti
    && !c.trasferimentoAziendaPreesistente && !c.nuovaCostituzioneRispettoAPrecedenti

/-- @fonte tu_imposte_redditi 289 1
Substitute tax replacing income taxes, surcharges and IRAP: «aliquota del
12,5 per cento alla base imponibile costituita dal reddito d'impresa», for
agricultural activities not taxed forfettariamente or under art. 34, for the
start year and the four following. Returns the tax for period `y`, or `none`
if the regime does not apply. -/
def impostaGiovaniAgricoltori (c : CondizioniGiovaniAgricoltori) (opzione attivitaAmmessa : Bool)
    (annoInizio y : Nat) (redditoImpresa : Euro) : Option Euro :=
  if opzione && attivitaAmmessa && beneficioGiovaniAmmesso c && annoInizio ≤ y && y ≤ annoInizio + 4 then
    some (pct (max 0 redditoImpresa) 125 1000)
  else none

end LeanLeggi.Codice.ImposteRedditi.ParteD
