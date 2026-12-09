import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 364–368
Ravvedimento with substitute tax for taxpayers who join the concordato
preventivo biennale (art. 364: adhesion by 31 Oct 2024; art. 365: biennium
2025-2026; art. 365-bis: renewal for 2026-2027). The three articles share the
same 18-comma structure, so they are encoded once, parametrised by
`ConfigRavvedimento`, and every docstring tags the same comma of all three.
Then: art. 366 (authentic interpretation), art. 367 (repeals), art. 368
(application from 1 January 2027).
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Artt. 364, 365, 365-bis — parameters of each article -/

/-- Data that differ between artt. 364, 365 and 365-bis. -/
structure ConfigRavvedimento where
  /-- Years with the ordinary rates of cc. 4-5. -/
  anniAliquote : List Int
  /-- Years covered by cc. 7 and 13. -/
  anniPeriodo : List Int
  /-- Date at which the declared income is taken (cc. 2, 8, 15). -/
  dataDichiarato : Data
  /-- First day of the single-payment window (c. 11), if any. -/
  inizioVersamento : Option Data
  /-- Last day of the single payment (c. 11). -/
  scadenzaVersamento : Data
  /-- Maximum number of monthly instalments (c. 11). -/
  maxRate : Nat
  /-- Start of legal interest on instalments (c. 11). -/
  decorrenzaInteressi : Data
  /-- Five-day tolerance on the first payment (art. 364 c. 11 only). -/
  tolleranzaCinqueGiorni : Bool
  /-- Years whose ravvedimento extends the assessment term (c. 17, first period). -/
  anniProroga : List Int
  /-- New lapse date for those years (c. 17, first period). -/
  prorogaRavvedimento : Data
  /-- Second period of c. 17: terms expiring on the given date (`none` = all
  terms) are extended to the second date. -/
  prorogaGenerale : Option Data × Data

/-- Art. 364 (adhesion by 31 October 2024). -/
def cfg364 : ConfigRavvedimento :=
  { anniAliquote := [2018, 2019, 2022], anniPeriodo := [2018, 2019, 2020, 2021, 2022],
    dataDichiarato := ⟨2024, 10, 9⟩, inizioVersamento := none,
    scadenzaVersamento := ⟨2025, 3, 31⟩, maxRate := 24,
    decorrenzaInteressi := ⟨2025, 3, 31⟩, tolleranzaCinqueGiorni := true,
    anniProroga := [2018, 2019, 2020, 2021], prorogaRavvedimento := ⟨2027, 12, 31⟩,
    prorogaGenerale := (some ⟨2024, 12, 31⟩, ⟨2025, 12, 31⟩) }

/-- Art. 365 (biennium 2025-2026). -/
def cfg365 : ConfigRavvedimento :=
  { anniAliquote := [2019, 2022, 2023], anniPeriodo := [2019, 2020, 2021, 2022, 2023],
    dataDichiarato := ⟨2025, 8, 2⟩, inizioVersamento := some ⟨2026, 1, 1⟩,
    scadenzaVersamento := ⟨2026, 3, 15⟩, maxRate := 10,
    decorrenzaInteressi := ⟨2026, 3, 15⟩, tolleranzaCinqueGiorni := false,
    anniProroga := [2019, 2020, 2021, 2022], prorogaRavvedimento := ⟨2028, 12, 31⟩,
    prorogaGenerale := (some ⟨2025, 12, 31⟩, ⟨2026, 12, 31⟩) }

/-- Art. 365-bis (renewal for 2026-2027). The declared income is taken at the
article's entry into force, which the text does not state: it is a parameter. -/
def cfg365bis (entrataInVigore : Data) : ConfigRavvedimento :=
  { anniAliquote := [2022, 2023], anniPeriodo := [2020, 2021, 2022, 2023],
    dataDichiarato := entrataInVigore, inizioVersamento := some ⟨2027, 1, 1⟩,
    scadenzaVersamento := ⟨2027, 3, 15⟩, maxRate := 10,
    decorrenzaInteressi := ⟨2027, 3, 16⟩, tolleranzaCinqueGiorni := false,
    anniProroga := [2020, 2021, 2022, 2023], prorogaRavvedimento := ⟨2029, 12, 31⟩,
    prorogaGenerale := (none, ⟨2027, 12, 31⟩) }

/-! ## c. 1 — Access -/

/-- @fonte tu_adempimenti 364 1
@fonte tu_adempimenti 365 1
@fonte tu_adempimenti 365-bis 1
«I soggetti che hanno applicato gli indici sintetici di affidabilita'
fiscale (ISA) e che aderiscono ... al concordato preventivo biennale ...
possono adottare il regime di ravvedimento».
Taxpayers who applied the ISA and joined the CPB (art. 364: by 31 Oct 2024;
art. 365: for 2025-2026; art. 365-bis: renewal for 2026-2027) may opt. -/
def ammessoRavvedimento (applicatoISA aderisceCPB : Bool) : Bool :=
  applicatoISA && aderisceCPB

/-! ## cc. 2-3 — Taxable base -/

/-- @fonte tu_adempimenti 364 2
@fonte tu_adempimenti 365 2
@fonte tu_adempimenti 365-bis 2
«... incrementato nella misura del: a) 5 per cento per i soggetti con
punteggio ISA pari a 10; ... f) 50 per cento ... inferiore a 3».
Increase (per cent) by ISA score, given in hundredths (10 = 1000). -/
def incrementoISA (punteggioCentesimi : Int) : Int :=
  if punteggioCentesimi ≥ 1000 then 5
  else if punteggioCentesimi ≥ 800 then 10
  else if punteggioCentesimi ≥ 600 then 20
  else if punteggioCentesimi ≥ 400 then 30
  else if punteggioCentesimi ≥ 300 then 40
  else 50

/-- @fonte tu_adempimenti 364 2
@fonte tu_adempimenti 365 2
@fonte tu_adempimenti 365-bis 2
«la base imponibile ... e' costituita dalla differenza tra il reddito
d'impresa o di lavoro autonomo gia' dichiarato ... e il valore dello stesso
incrementato». The base is the increase over the income declared at the
article's reference date (`ConfigRavvedimento.dataDichiarato`). -/
def baseSostitutivaRedditi (dichiarato : Euro) (punteggioCentesimi : Int) : Euro :=
  pct dichiarato (incrementoISA punteggioCentesimi) 100

/-- @fonte tu_adempimenti 364 3
@fonte tu_adempimenti 365 3
@fonte tu_adempimenti 365-bis 3
«... differenza tra il valore della produzione netta gia' dichiarato ... e il
valore dello stesso incrementato nella misura stabilita dal comma 2».
IRAP base: the same increase applied to the declared net production. -/
def baseSostitutivaIrap (produzioneNetta : Euro) (punteggioCentesimi : Int) : Euro :=
  pct produzioneNetta (incrementoISA punteggioCentesimi) 100

/-! ## cc. 4-6 — Rates -/

/-- @fonte tu_adempimenti 364 4
@fonte tu_adempimenti 365 4
@fonte tu_adempimenti 365-bis 4
«a) 10 per cento, se ... pari o superiore a 8; b) 12 per cento, se ... pari
o superiore a 6 ma inferiore a 8; c) 15 per cento, se ... inferiore a 6».
Income substitute-tax rate (per thousand) by ISA level. -/
def aliquotaRedditiMille (punteggioCentesimi : Int) : Int :=
  if punteggioCentesimi ≥ 800 then 100
  else if punteggioCentesimi ≥ 600 then 120
  else 150

/-- @fonte tu_adempimenti 364 5
@fonte tu_adempimenti 365 5
@fonte tu_adempimenti 365-bis 5
«... l'imposta sostitutiva dell'imposta regionale sulle attivita' produttive
con l'aliquota del 3,9 per cento». IRAP substitute rate, per thousand. -/
def aliquotaIrapMille : Int := 39

/-- @fonte tu_adempimenti 364 6
@fonte tu_adempimenti 365 6
@fonte tu_adempimenti 365-bis 6
«per i soli periodi d'imposta 2020 e 2021 ... applicano le imposte
sostitutive di cui ai commi 4 e 5 diminuite del 30 per cento».
COVID years: the cc. 4-5 taxes are cut by 30%. -/
def annoCovid (anno : Int) : Bool := anno == 2020 || anno == 2021

/-- Substitute taxes (income, IRAP) for one ordinary year under cc. 2-6.
For 2020-2021 the rates of cc. 4-5 are used and reduced by 30% (c. 6), even
though cc. 4-5 do not list those years. `none` if the year is outside both. -/
def impostaSostitutivaOrdinaria (cfg : ConfigRavvedimento) (anno : Int)
    (redditoDichiarato produzioneNetta : Euro) (punteggioCentesimi : Int) : Option (Euro × Euro) :=
  let r := pct (baseSostitutivaRedditi redditoDichiarato punteggioCentesimi) (aliquotaRedditiMille punteggioCentesimi) 1000
  let i := pct (baseSostitutivaIrap produzioneNetta punteggioCentesimi) aliquotaIrapMille 1000
  if cfg.anniAliquote.contains anno then some (r, i)
  else if annoCovid anno && cfg.anniPeriodo.contains anno then some (pct r 70 100, pct i 70 100)
  else none

/-! ## cc. 7-10 — Special cases and minimum -/

/-- Exclusion circumstances of c. 7. -/
inductive CausaEsclusioneISA where
  | covid          -- a)
  | nonNormale     -- b)
  | pluriattivita  -- c)
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 364 7
@fonte tu_adempimenti 365 7
@fonte tu_adempimenti 365-bis 7
«con un ammontare di ricavi ... fino a 5.164.569 euro e che non determinano
il reddito con criteri forfetari, possono accedere ... nel caso in cui
sussista una delle seguenti circostanze». Revenues/fees up to 5,164,569 euro
(in cents), not flat-rate, and one c. 7 cause in a year of the range. Cause
c) requires other activities above 30% of total revenues. -/
def accessoCasiSpeciali (cfg : ConfigRavvedimento) (ricavi : Euro) (forfetario : Bool)
    (cause : List (Int × CausaEsclusioneISA)) (ricaviAltreAttivita ricaviTotali : Euro) : Bool :=
  ricavi ≤ 516456900 && !forfetario &&
  cause.any (fun (a, c) => cfg.anniPeriodo.contains a &&
    match c with
    | .pluriattivita => ricaviAltreAttivita * 100 > ricaviTotali * 30
    | _ => true)

/-- @fonte tu_adempimenti 364 8
@fonte tu_adempimenti 365 8
@fonte tu_adempimenti 365-bis 8
«a) ... incrementato nella misura del 25 per cento; b) ... l'aliquota del
12,5 per cento; c) ... 25 per cento; d) ... l'aliquota del 3,9 per cento».
In c. 7 years: 25% increase, rates 12.5% (income) and 3.9% (IRAP). -/
def impostaSostitutivaSpeciale (redditoDichiarato produzioneNetta : Euro) : Euro × Euro :=
  (pct (pct redditoDichiarato 25 100) 125 1000, pct (pct produzioneNetta 25 100) 39 1000)

/-- @fonte tu_adempimenti 364 9
@fonte tu_adempimenti 365 9
@fonte tu_adempimenti 365-bis 9
«... sono diminuite del 30 per cento, ad eccezione delle ipotesi di cui al
comma 7, lettera c)». The c. 8 taxes are cut by 30%, except cause c). -/
def impostaSpecialeRidotta (causa : CausaEsclusioneISA) (redditoDichiarato produzioneNetta : Euro) : Euro × Euro :=
  let (r, i) := impostaSostitutivaSpeciale redditoDichiarato produzioneNetta
  if causa = .pluriattivita then (r, i) else (pct r 70 100, pct i 70 100)

/-- @fonte tu_adempimenti 364 10
@fonte tu_adempimenti 365 10
@fonte tu_adempimenti 365-bis 10
«il valore complessivo dell'imposta sostitutiva delle imposte sui redditi
... non puo' essere inferiore a 1.000 euro». Minimum 1,000 euro per year
on the income substitute tax (cents). -/
def minimoSostitutivaRedditi (imposta : Euro) : Euro := max imposta 100000

/-! ## cc. 11-12 — Payment -/

/-- @fonte tu_adempimenti 364 11
@fonte tu_adempimenti 365 11
@fonte tu_adempimenti 365-bis 11
@parziale the instalment due dates are not stated: monthly from the single-payment deadline is assumed
«in un'unica soluzione entro il 31 marzo 2025 oppure mediante pagamento
rateale in un massimo di ventiquattro rate mensili» (art. 364); ten
instalments and a 1 Jan – 15 Mar window in artt. 365/365-bis.
Due date of instalment `k` (1-based). -/
def scadenzaRataRavv (cfg : ConfigRavvedimento) (k : Nat) : Data :=
  cfg.scadenzaVersamento.addMesi (k - 1)

/-- @fonte tu_adempimenti 364 11
@fonte tu_adempimenti 365 11
@fonte tu_adempimenti 365-bis 11
«E' considerato tempestivo il pagamento ... effettuato entro i cinque giorni
successivi alla scadenza prevista, purche' ... anteriormente alla notifica
degli atti di cui al comma 12» (art. 364 only).
The single payment or first instalment is on time if within the window (or
within 5 more days, before any c. 12 act, where the tolerance applies). -/
def primoVersamentoTempestivo (cfg : ConfigRavvedimento) (pagamento : Data) (notificaAtto : Option Data) : Bool :=
  let dopoInizio := match cfg.inizioVersamento with
    | some i => i.le pagamento
    | none => true
  let primaNotifica := match notificaAtto with
    | some n => pagamento.lt n
    | none => true
  dopoInizio &&
  (pagamento.le cfg.scadenzaVersamento ||
   (cfg.tolleranzaCinqueGiorni && pagamento.le (cfg.scadenzaVersamento.addGiorni 5) && primaNotifica))

/-- @fonte tu_adempimenti 364 11
@fonte tu_adempimenti 365 11
@fonte tu_adempimenti 365-bis 11
«l'opzione, per ciascuna annualita', si perfeziona mediante il pagamento di
tutte le rate. Il pagamento di una delle rate, diverse dalla prima, entro il
termine di pagamento della rata successiva non comporta la decadenza».
`pagamenti[k-1]` is the payment date of instalment `k`. The option is
perfected if the plan has at most `maxRate` instalments, the first is on
time and each later instalment is paid by the next instalment's due date
(the last by its own due date). -/
def rateizzazioneRegolare (cfg : ConfigRavvedimento) (pagamenti : List (Option Data)) : Bool :=
  let n := pagamenti.length
  n ≥ 1 && n ≤ cfg.maxRate &&
  (List.range n).all fun i =>
    match pagamenti[i]? with
    | some (some d) =>
      if i == 0 then primoVersamentoTempestivo cfg d none
      else if i + 1 < n then d.le (scadenzaRataRavv cfg (i + 2))
      else d.le (scadenzaRataRavv cfg (i + 1))
    | _ => false

/-- @fonte tu_adempimenti 364 11
@fonte tu_adempimenti 365 11
@fonte tu_adempimenti 365-bis 11
@parziale the legal interest rate is a parameter (basis points per year)
«rate mensili di pari importo maggiorate di interessi calcolati al tasso
legale con decorrenza dal ...». Equal instalments plus legal interest from
the article's start date to the instalment's due date. -/
def importoRataRavv (cfg : ConfigRavvedimento) (totale : Euro) (n k : Nat) (tassoBp : Int) : Euro :=
  let quota := totale / (n : Int)
  let giorni := max 0 (Data.giorniTra cfg.decorrenzaInteressi (scadenzaRataRavv cfg k))
  quota + quota * tassoBp * giorni / (10000 * 365)

/-- @fonte tu_adempimenti 364 11
@fonte tu_adempimenti 365 11
@fonte tu_adempimenti 365-bis 11
«Non si fa comunque luogo al rimborso ... in ipotesi di decadenza dalla
rateizzazione. ... il versamento ... puo' essere eseguito dalla societa' o
associazione in luogo dei singoli soci». No refund on lapse; for art. 5 TUIR
entities and transparent companies the entity may pay for its members. -/
def puoVersareEnte (soggettoArt5OTrasparente : Bool) : Bool := soggettoArt5OTrasparente

/-- @fonte tu_adempimenti 364 12
@fonte tu_adempimenti 365 12
@fonte tu_adempimenti 365-bis 12
«Il ravvedimento non si perfeziona se il pagamento, in unica soluzione o
della prima rata ... e' successivo alla notifica di processi verbali di
constatazione o schemi di atto di accertamento ... ovvero di atti di
recupero». Not perfected if the first payment follows the notice of a PVC,
draft assessment or recovery act. -/
def ravvedimentoNonPrecluso (primoPagamento : Data) (notificaAtto : Option Data) : Bool :=
  match notificaAtto with
  | some n => !(n.lt primoPagamento)
  | none => true

/-! ## cc. 13-17 — Effects -/

/-- Exceptions of c. 13. -/
structure EccezioniRavvedimento where
  decadenzaCPB : Bool               -- a)
  misuraCautelareORinvio : Bool     -- b) (excluded offences already filtered out)
  decadenzaRateazione : Bool        -- c)
  causaEsclusioneInfedele : Bool    -- d)

/-- @fonte tu_adempimenti 364 13
@fonte tu_adempimenti 365 13
@fonte tu_adempimenti 365-bis 13
«le rettifiche del reddito d'impresa o di lavoro autonomo di cui all'articolo
254, nonche' quelle di cui all'articolo 283, comma 2, secondo periodo, non
possono essere effettuate, fatta eccezione per ...».
After payment (or during regular instalments), adjustments under art. 254
and art. 283 c. 2 second period are barred for the period's years, unless
a) CPB lapse, b) precautionary measure or committal for trial for a tax
offence in those years (artt. 76, 82, 83, 84 c. 1 TU sanzioni, art. 2621
c.c., artt. 648-bis/ter/ter.1 c.p. excepted), c) instalment lapse, d)
untruthful c. 7 cause. -/
def rettificaPreclusa (cfg : ConfigRavvedimento) (anno : Int) (versatoORegolare : Bool)
    (e : EccezioniRavvedimento) : Bool :=
  versatoORegolare && cfg.anniPeriodo.contains anno &&
  !(e.decadenzaCPB || e.misuraCautelareORinvio || e.decadenzaRateazione || e.causaEsclusioneInfedele)

/-- @fonte tu_adempimenti 364 14
@fonte tu_adempimenti 365 14
@fonte tu_adempimenti 365-bis 14
«la decadenza intervenuta riguarda unicamente l'annualita' di riferimento.
... restano comunque validi i pagamenti gia' effettuati, non si da' luogo a
rimborso». In case b) or a missed instalment, the lapse hits only the year
concerned; payments stay, no refund, assessment within the c. 17 terms. -/
def annualitaDecaduta (annoCausa anno : Int) : Bool := anno == annoCausa

/-- @fonte tu_adempimenti 364 15
@fonte tu_adempimenti 365 15
@fonte tu_adempimenti 365-bis 15
«Restano altresi' validi i ravvedimenti ... gia' effettuati alla data del
...». Earlier ravvedimenti (art. 14 TU sanzioni, l. 197/2022 cc. 174-178)
made by the reference date stay valid, with no refund. -/
def ravvedimentoPrecedenteValido (cfg : ConfigRavvedimento) (effettuato : Data) : Bool :=
  effettuato.le cfg.dataDichiarato

/-- @fonte tu_adempimenti 364 16
@fonte tu_adempimenti 365 16
@fonte tu_adempimenti 365-bis 16
«... il cui periodo d'imposta non coincide con l'anno solare, al periodo
d'imposta in corso al 31 dicembre di ciascun anno di riferimento».
A non-calendar period counts for year `anno` if it is running on 31 Dec. -/
def periodoRiferimento (anno : Int) (inizio fine : Data) : Bool :=
  inizio.le (Data.fineAnno anno) && (Data.fineAnno anno).le fine

/-- @fonte tu_adempimenti 364 17
@fonte tu_adempimenti 365 17
@fonte tu_adempimenti 365-bis 17
«i termini di decadenza per l'accertamento, di cui all'articolo 293, relativi
alle annualita' oggetto di ravvedimento, sono prorogati al 31 dicembre ...
In ogni caso ... i termini ... in scadenza al 31 dicembre ... sono prorogati».
Assessment lapse date for a CPB adherent: years under ravvedimento in the
first-period list move to `prorogaRavvedimento`; otherwise terms expiring on
the stated date (art. 365-bis: all terms) move to the second date. -/
def termineAccertamentoCPB (cfg : ConfigRavvedimento) (anno : Int) (ravveduto : Bool) (termine : Data) : Data :=
  if ravveduto && cfg.anniProroga.contains anno then cfg.prorogaRavvedimento
  else match cfg.prorogaGenerale with
    | (some s, nuova) => if termine == s then nuova else termine
    | (none, nuova) => nuova

/-! ## Art. 366 — Authentic interpretation -/

/-- Object of a contribution (conferimento). -/
inductive OggettoConferimento where
  | azienda | ramoAzienda | altriBeni
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 366 1
«per operazioni di conferimento si intendono esclusivamente quelle che hanno
a oggetto un'azienda o un ramo di azienda».
For the CPB exclusion/termination causes (artt. 94 c. 1 e, 105 c. 1 d), only
contributions of a business or business branch count. -/
def conferimentoRilevanteCPB (o : OggettoConferimento) : Bool :=
  o = .azienda || o = .ramoAzienda

/-! ## Art. 367 — Repeals; Art. 368 — Application -/

/-- @fonte tu_adempimenti 367 3
«quando leggi, regolamenti, decreti, o altre norme o provvedimenti, fanno
riferimento a disposizioni espressamente abrogate dal comma 1, il
riferimento si intende alle corrispondenti disposizioni del presente testo
unico». A reference to a provision repealed by c. 1 is read as a reference
to the corresponding TU provision (`corrispondenza`, a parameter), unless
the TU provides otherwise or the repeal is for incompatibility. -/
def riferimentoAggiornato (corrispondenza : String → Option String) (diversamentePrevisto : Bool)
    (riferimento : String) : String :=
  if diversamentePrevisto then riferimento
  else (corrispondenza riferimento).getD riferimento

/-- @fonte tu_adempimenti 368 1
«Le disposizioni del presente testo unico si applicano a decorrere dal 1°
gennaio 2027». The TU applies from 1 January 2027. -/
def testoUnicoApplicabile (d : Data) : Bool := Data.le ⟨2027, 1, 1⟩ d

/-!
@nonnormativo tu_adempimenti 364 18 Director's measure sets how the options are communicated
@nonnormativo tu_adempimenti 365 18 Director's measure sets how the options are communicated
@nonnormativo tu_adempimenti 365-bis 18 Director's measure sets how the options are communicated
@nonnormativo tu_adempimenti 367 1 list of repealed provisions
@nonnormativo tu_adempimenti 367 2 list of provisions that remain repealed
-/

/-! ## Sanity checks -/

theorem ravv_incremento : incrementoISA 1000 = 5 ∧ incrementoISA 850 = 10 ∧ incrementoISA 299 = 50 := by decide
theorem ravv_imposta2019 :
    impostaSostitutivaOrdinaria cfg364 2019 10000000 10000000 700 = some (240000, 78000) := by decide
theorem ravv_covid :
    impostaSostitutivaOrdinaria cfg365 2020 10000000 0 900 = some (70000, 0) := by decide
theorem ravv_fuori : impostaSostitutivaOrdinaria (cfg365bis ⟨2026, 6, 1⟩) 2019 1 1 1000 = none := by decide
theorem ravv_minimo : minimoSostitutivaRedditi 5000 = 100000 := by decide
theorem ravv_speciale : impostaSpecialeRidotta .covid 10000000 0 = (218750, 0) := by decide
theorem ravv_tolleranza :
    primoVersamentoTempestivo cfg364 ⟨2025, 4, 4⟩ none = true ∧
    primoVersamentoTempestivo cfg365 ⟨2026, 3, 16⟩ none = false ∧
    primoVersamentoTempestivo cfg365 ⟨2025, 12, 31⟩ none = false := by decide
theorem ravv_proroga :
    termineAccertamentoCPB cfg364 2019 true ⟨2025, 12, 31⟩ = ⟨2027, 12, 31⟩ ∧
    termineAccertamentoCPB cfg365 2023 false ⟨2025, 12, 31⟩ = ⟨2026, 12, 31⟩ := by decide
theorem applicazione_2027 : testoUnicoApplicabile ⟨2026, 12, 9⟩ = false := by decide

end LeanLeggi.Codice.Adempimenti.ParteB
