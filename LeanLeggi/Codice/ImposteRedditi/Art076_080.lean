import LeanLeggi.Codice.ImposteRedditi.Art064_075
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 76–80
Redditi diversi.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteA
set_option linter.constructorNameAsVariable false
open LeanLeggi.Codice

/-! ## Art. 76 — Redditi diversi -/

/-- Facts about a real-estate sale (art. 76 c. 1 b), c)). -/
structure CessioneImmobile where
  /-- years from purchase or construction (from the donor's purchase if
  received by gift) -/
  anniPossesso : Nat
  perSuccessione : Bool
  /-- urban unit used as main home of seller or family for most of the time
  since purchase (for c): of the ten years before, or of the shorter period) -/
  abitazionePrincipaleMaggiorParte : Bool
  terrenoEdificabile : Bool
  /-- superbonus works (art. 119 D.L. 34/2020) completed this many years
  before the sale, if any -/
  anniDaFineSuperbonus : Option Nat

/-- @fonte tu_imposte_redditi 76 1 b
Outside c): gains on real estate bought or built not more than five years
before, except inherited property and urban units used as main home for
most of the time; and in every case gains on building land. Gifts: the five
years run from the donor's purchase (encoded in `anniPossesso`). -/
def plusvalenzaImmobileB (c : CessioneImmobile) : Bool :=
  !letteraCApplicabile c && (c.terrenoEdificabile ||
    (c.anniPossesso ≤ 5 && !c.perSuccessione && !c.abitazionePrincipaleMaggiorParte))
where
  letteraCApplicabile (c : CessioneImmobile) : Bool :=
    match c.anniDaFineSuperbonus with
    | some n => n ≤ 10 && !c.perSuccessione && !c.abitazionePrincipaleMaggiorParte
    | none => false

/-- @fonte tu_imposte_redditi 76 1 c
Gains on real estate on which superbonus works (art. 119 D.L. 34/2020) were
completed not more than ten years before the sale, except inherited property
and main homes for most of the ten years (or of the shorter holding). -/
def plusvalenzaImmobileC (c : CessioneImmobile) : Bool := plusvalenzaImmobileB.letteraCApplicabile c

/-- Holding sold, for art. 76 c. 1 d), e). -/
structure CessionePartecipazione where
  negoziata : Bool
  /-- voting rights in the ordinary meeting and capital share of all sales
  in twelve months, in hundredths of a percent -/
  dirittiVoto : Nat
  capitale : Nat
  azioniRisparmio : Bool := false

/-- @fonte tu_imposte_redditi 76 1 d
Qualified holdings: shares (not savings shares) and other stakes in art. 5
partnerships and art. 82 c. 1 a), b), d) entities, and rights to acquire
them, representing over 2% of votes or 5% of capital (listed) or 20% / 25%
(others), counting all sales in twelve months; assimilated: 1) art. 46 c. 2
a) instruments not representing equity; 2) associazione in partecipazione
contracts with contribution above 5% / 25% of book equity (always, for
non-resident associanti failing art. 46 c. 2 a)); 3) such contracts with
contribution above 25% of the associante's assets (art. 49 c. 2). -/
def partecipazioneQualificata (p : CessionePartecipazione) : Bool :=
  !p.azioniRisparmio &&
  (if p.negoziata then p.dirittiVoto > 200 || p.capitale > 500
   else p.dirittiVoto > 2000 || p.capitale > 2500)

def contrattoAssociazioneQualificato (apporto patrimonioNetto beniAssociante : Euro) (negoziata nonResidenteSenzaCondizione : Bool) : Bool :=
  nonResidenteSenzaCondizione
    || (if negoziata then 100 * apporto > 5 * patrimonioNetto else 100 * apporto > 25 * patrimonioNetto)
    || 100 * apporto > 25 * beniAssociante

/-- @fonte tu_imposte_redditi 76 1 e
Non-qualified holdings: gains on other shares and stakes in art. 5 and art.
82 entities (and rights to acquire them); assimilated: association contracts
with contribution not above the d) thresholds. -/
def partecipazioneNonQualificata (p : CessionePartecipazione) : Bool := !partecipazioneQualificata p

/-- Other kinds of redditi diversi (art. 76 c. 1). -/
inductive Diverso76
  /-- @fonte tu_imposte_redditi 76 1 a
  Gains from parcelling out land or making it buildable and selling it. -/
  | a_lottizzazione
  /-- @fonte tu_imposte_redditi 76 1 f
  Gains on sale or redemption of non-commodity securities, mass
  certificates, foreign currency (forward sale or from deposits;
  withdrawal counts as sale), raw or coined precious metals, and fund units. -/
  | f_titoliValuteMetalli
  /-- @fonte tu_imposte_redditi 76 1 g
  Income from forward contracts and derivatives on financial instruments,
  currencies, metals, goods, rates or other financial parameters (deemed
  financial instruments). -/
  | g_derivati
  /-- @fonte tu_imposte_redditi 76 1 h
  Gains from sale or closure of capital-income relationships, sale or
  redemption of money claims or instruments, and differentials depending on
  an uncertain event. -/
  | h_altriProventi
  /-- @fonte tu_imposte_redditi 76 1 i
  Gains from redemption, sale, exchange or holding of crypto-assets
  (digital representation of value or rights on DLT); an exchange between
  crypto-assets with equal characteristics and functions is not relevant. -/
  | i_cripto (permutaStesseCaratteristiche : Bool)
  /-- @fonte tu_imposte_redditi 76 1 l
  Lottery, contest, game and betting wins and prizes, and prizes for
  artistic, scientific or social merit. -/
  | l_vincite
  /-- @fonte tu_imposte_redditi 76 1 m
  Land-type income not determinable by the cadastre, incl. land let for
  non-agricultural uses. -/
  | m_fondiariNonCatastali
  /-- @fonte tu_imposte_redditi 76 1 n
  Income of real estate abroad. -/
  | n_immobiliEsteri
  /-- @fonte tu_imposte_redditi 76 1 o
  Economic use of works of genius, patents, know-how, save art. 55 c. 2 a)
  (author or inventor). -/
  | o_dirittiNonAutore (autoreOInventore : Bool)
  /-- @fonte tu_imposte_redditi 76 1 p
  Usufruct and other real rights, subletting, hire of movables, lease or
  usufruct of businesses; leasing the only business is not business activity,
  but later sale gains are redditi diversi. -/
  | p_godimento
  /-- @fonte tu_imposte_redditi 76 1 q
  Gains on later sale of businesses acquired under art. 69 (death or gift). -/
  | q_aziendeArt69
  /-- @fonte tu_imposte_redditi 76 1 r
  Difference between market value and annual fee for business assets given
  in use to partners or family. -/
  | r_beniASoci
  /-- @fonte tu_imposte_redditi 76 1 s
  Occasional commercial activities. -/
  | s_commercialiOccasionali
  /-- @fonte tu_imposte_redditi 76 1 t
  Occasional self-employment and obligations to do, not do or allow. -/
  | t_autonomoOccasionale
  /-- @fonte tu_imposte_redditi 76 1 u
  Travel allowances, flat refunds, prizes and fees of amateur choirs, bands
  and drama groups to directors and technical collaborators. -/
  | u_coriBande
  /-- @fonte tu_imposte_redditi 76 1 v
  Gains on heterogeneous transformation (art. 171 c. 2) where the above
  letters would tax them. -/
  | v_trasformazioneEterogenea (presuppostiAltreLettere : Bool)

/-- @fonte tu_imposte_redditi 76 1
Redditi diversi only if not capital income and not earned in a profession,
business, snc/sas, or as an employee. -/
def redditoDiverso (capitale professioneOImpresa societaPersone lavoroDipendente : Bool) (d : Diverso76) : Bool :=
  !capitale && !professioneOImpresa && !societaPersone && !lavoroDipendente &&
  match d with
  | .i_cripto stesse => !stesse
  | .o_dirittiNonAutore aut => !aut
  | .v_trasformazioneEterogenea p => p
  | _ => true

/-- @fonte tu_imposte_redditi 76 2
For c. 1 d), e), f) the most recently acquired items are deemed sold first
(LIFO); for g) the most recent relationships are closed first. Returns the
lots sold, from a list ordered oldest first. -/
def lottiCedutiLIFO (lotti : List (Int × Euro)) (quantita : Int) : List (Int × Euro) :=
  (lotti.reverse.foldl (fun (acc : List (Int × Euro) × Int) (l : Int × Euro) =>
    let (presi, resto) := acc
    if resto ≤ 0 then (presi, resto)
    else let q := min l.1 resto; (presi ++ [(q, l.2)], resto - q)) ([], quantita)).1

/-- @fonte tu_imposte_redditi 76 3
Gains on foreign currency from deposits count only if the total deposits,
at the exchange rate at the start of the period, exceeded 51,645.69 euro for
at least seven continuous working days. -/
def valuteRilevanti (giacenzePerGiornoLavorativo : List Euro) : Bool :=
  (giacenzePerGiornoLavorativo.foldl (fun (acc : Nat × Nat) g =>
    let run := if g > 5164569 then acc.1 + 1 else 0
    (run, max acc.2 run)) (0, 0)).2 ≥ 7

/-- @fonte tu_imposte_redditi 76 4
f), g), h) include redemption or closure of instruments subscribed at issue
or not bought from third parties; f) includes switches between sub-funds of
the same fund. -/
def realizzoRilevante (cessione rimborsoOChiusura conversioneComparto : Bool) : Bool :=
  cessione || rimborsoOChiusura || conversioneComparto

/-! ## Art. 77 — Plusvalenze -/

/-- @fonte tu_imposte_redditi 77 1
a)–c) gains = consideration received in the period − purchase or building
cost and other inherent costs; gifts: the donor's cost plus gift tax; c)
superbonus property: if works ended ≤ 5 years before and 110% was used with
transfer/discount options, their cost is ignored; if > 5 years, 50% of it
counts; property held over five years: cost revalued by the consumer price
index (input). -/
def plusvalenzaImmobiliare (corrispettivo costo altriCosti speseSuperbonus : Euro) (letteraC : Bool)
    (anniFineLavori : Nat) (bonus110ConOpzioni : Bool) (anniPossesso : Nat) (rivalutazioneISTAT4 : Int) : Euro :=
  let superbonus : Euro :=
    if letteraC && bonus110ConOpzioni then (if anniFineLavori ≤ 5 then 0 else speseSuperbonus / 2)
    else speseSuperbonus
  let base := costo + altriCosti + superbonus
  let base' := if letteraC && anniPossesso > 5 then applica4 base rivalutazioneISTAT4 else base
  corrispettivo - base'

/-- @fonte tu_imposte_redditi 77 2
Parcelled land bought over five years before the works: normal value in the
fifth year before; land acquired free: normal value at start of works;
building land of 76 c. 1 b): price plus costs revalued by the consumer price
index, plus INVIM; inherited land: declared value plus succession tax;
donated land: donor's cost plus gift tax. -/
inductive AcquistoTerreno
  | oneroso (prezzo : Euro) (anniPrimaOpere : Nat) (valoreNormaleQuintoAnno : Euro)
  | gratuito (valoreNormaleInizioOpere : Euro)
  | successione (valoreDichiarato impostaSuccessione : Euro)
  | donazione (costoDonante impostaDonazione : Euro)

def costoTerreno (a : AcquistoTerreno) (edificabileB : Bool) (rivalutazioneISTAT4 : Int) (invim altriCosti : Euro) : Euro :=
  match a with
  | .oneroso p anni vn =>
      if edificabileB then applica4 (p + altriCosti) rivalutazioneISTAT4 + invim
      else (if anni > 5 then vn else p) + altriCosti
  | .gratuito vn => vn + altriCosti
  | .successione v i => v + i + altriCosti
  | .donazione c i => c + i + altriCosti

/-- Losses carried forward under art. 77, each with the period in which it
was realised. -/
abbrev RiportiMinus := List (Anno × Euro)

/-- Shared rule of art. 77 cc. 3, 4, 6, 11: an excess of losses «e' riportata
in deduzione … dall'ammontare delle plusvalenze dei periodi successivi, ma
non oltre il quarto, a condizione che sia indicata nella dichiarazione dei
redditi relativa al periodo d'imposta nel quale le minusvalenze sono state
realizzate». Given the period `anno`, the period's net balance and the
losses carried, returns (taxable amount, losses carried to the next
period): a positive balance absorbs the losses of the four previous periods,
oldest first (older ones have expired); a negative balance is carried only
if stated in the return. -/
def compensaConRiporto (anno : Anno) (saldo : Euro) (riporti : RiportiMinus)
    (indicataInDichiarazione : Bool) : Euro × RiportiMinus :=
  let validi := riporti.filter fun r => anno ≤ r.1 + 4
  if saldo ≥ 0 then
    validi.foldl (fun (acc : Euro × RiportiMinus) r =>
      let usato := min acc.1 r.2
      (acc.1 - usato, if r.2 - usato > 0 then acc.2 ++ [(r.1, r.2 - usato)] else acc.2))
      (saldo, [])
  else (0, validi ++ (if indicataInDichiarazione then [(anno, -saldo)] else []))

/-- A loss of 2020 is still usable in 2024 (the fourth following period)
but not in 2025. -/
theorem riporto_quarto_periodo :
    (compensaConRiporto 2024 1000 [(2020, 600)] true).1 = 400 ∧
    (compensaConRiporto 2025 1000 [(2020, 600)] true).1 = 1000 := by decide

/-- @fonte tu_imposte_redditi 77 3
Qualified gains (other than from società semplici and c. 4 items) count for
5%, netted against 5% of related losses; excess losses carried forward
against 5% of later gains, not beyond the fourth period, if stated in the
return (`compensaConRiporto`, amounts in 5% units). The same applies to
EU/EEA companies without PE, subject to corporate tax there, selling
qualified holdings meeting art. 96 c. 1 a)–d).
Returns (taxable, losses carried forward). -/
def plusQualificate (anno : Anno) (plus minus : Euro) (riporti : RiportiMinus)
    (indicataInDichiarazione : Bool) : Euro × RiportiMinus :=
  compensaConRiporto anno (pct plus 5 100 - pct minus 5 100) riporti indicataInDichiarazione

/-- Second period of c. 3: who else gets the 5% rule. -/
def soggettoUEConPlusQualificate5 (enteArt82d senzaSO residenteUEoSEEConScambio soggettoImpostaSocieta
    requisitiArt96abcd : Bool) : Bool :=
  enteArt82d && senzaSO && residenteUEoSEEConScambio && soggettoImpostaSocieta && requisitiArt96abcd

/-- @fonte tu_imposte_redditi 77 4
Gains on holdings in privileged-tax entities (and non-compliant foreign
association contracts) count in full unless the art. 162 c. 2 b) condition
is proved (uninterruptedly from the first period of holding; for holdings
of more than five periods sold outside the group, for the five periods
before the sale); listed securities excluded; failing a ruling, report in
the return. -/
def plusParadisoIntegrale (paradiso negoziata esimente : Bool) : Bool := paradiso && !negoziata && !esimente

/-- @fonte tu_imposte_redditi 77 4
Fifth period: the art. 162 c. 2 b) condition must hold «ininterrottamente,
sin dal primo periodo di possesso»; for holdings of more than five periods
realised with counterparties outside the seller's group, the five periods
before the realisation suffice. `condizionePerPeriodo` lists the periods of
holding, oldest first. -/
def esimente162c2bProvata (condizionePerPeriodo : List Bool) (controparteStessoGruppo : Bool) : Bool :=
  if condizionePerPeriodo.length > 5 && !controparteStessoGruppo then
    (condizionePerPeriodo.drop (condizionePerPeriodo.length - 5)).all id
  else condizionePerPeriodo.all id

/-- @fonte tu_imposte_redditi 77 4
Third period: these gains are netted with the related losses in full; an
excess of losses is carried forward in full against later such gains, not
beyond the fourth period, if stated in the return. -/
def compensazioneParadiso (anno : Anno) (plus minus : Euro) (riporti : RiportiMinus)
    (indicataInDichiarazione : Bool) : Euro × RiportiMinus :=
  compensaConRiporto anno (plus - minus) riporti indicataInDichiarazione

/-- @fonte tu_imposte_redditi 77 5
For holdings in privileged entities meeting art. 162 c. 2 a), the resident
controlling seller gets a credit (art. 185) for the investee's taxes on
profits during holding, pro rata of the shares sold and within the Italian
tax on the gains, net of what was used under art. 49 c. 4; added to income. -/
def creditoCessioneParadiso (impostePartecipata impostaItaliana usatoArt49 : Euro) (quotaCeduta : Quota) : Euro :=
  max 0 (min (applicaQuota impostePartecipata quotaCeduta) impostaItaliana - usatoArt49)

/-- @fonte tu_imposte_redditi 77 6
Non-qualified gains (d), e) other than cc. 3–4 and f)) are netted with
losses and with g) and h) income and losses; an excess of losses is carried
forward against later gains and income, not beyond the fourth period, if
stated in the return. Returns (taxable, losses carried forward). -/
def compensazioneDiversi (anno : Anno) (plusEProventi minusEPerdite : Euro) (riporti : RiportiMinus)
    (indicataInDichiarazione : Bool) : Euro × RiportiMinus :=
  compensaConRiporto anno (plusEProventi - minusEPerdite) riporti indicataInDichiarazione

/-- Acquisition title for art. 77 c. 7. -/
inductive TitoloAcquisto
  | oneroso (costo : Euro)
  | successione (valoreDefinitoODichiarato : Option Euro) (valoreNormaleSeEsente : Euro)
  | donazione (costoDonante : Euro)

/-- @fonte tu_imposte_redditi 77 7
d), e), f) gains = consideration or redemption − cost (plus inherent
charges, succession/gift tax, no interest); inherited: value for succession
tax (normal value if exempt); gift: donor's cost; bonus shares: original
cost spread over all shares; partnership stakes: cost ± imputed income and
losses, − profits distributed up to imputed income; currencies sold forward:
spot value at contract; currencies from deposits without documentation:
lowest monthly rate (art. 119 c. 10). Losses likewise. -/
def plusvalenzaFinanziaria (corrispettivo oneri : Euro) (t : TitoloAcquisto) : Euro :=
  let costo := match t with
    | .oneroso c => c
    | .successione v vn => v.getD vn
    | .donazione c => c
  corrispettivo - costo - oneri

def costoSocioSocietaPersone (costo redditiImputati perditeImputate utiliDistribuiti : Euro) : Euro :=
  costo + redditiImputati - perditeImputate - min utiliDistribuiti redditiImputati

/-- @fonte tu_imposte_redditi 77 8 a
Accrued but uncollected capital income (other than dividends and art. 46
c. 2 a) / 118 c. 15 b) profits) is deducted from both consideration and
cost. -/
def scomputoRateo (corrispettivo costo rateo : Euro) : Euro × Euro := (corrispettivo - rateo, costo - rateo)

/-- @fonte tu_imposte_redditi 77 8 b
Currency withdrawn from deposits: consideration = normal value at the
withdrawal date. -/
def corrispettivoPrelievoValuta (valoreNormalePrelievo : Euro) : Euro := valoreNormalePrelievo

/-- @fonte tu_imposte_redditi 77 8 c
Precious metals without documented cost: the gain is the whole
consideration. -/
def plusvalenzaMetalli (corrispettivo : Euro) (costoDocumentato : Option Euro) : Euro :=
  corrispettivo - costoDocumentato.getD 0

/-- @fonte tu_imposte_redditi 77 8 d
Sales under g) contracts: price ± option premiums paid or received. -/
def corrispettivoDerivato (prezzo premiRiscossi premiPagati : Euro) : Euro := prezzo + premiRiscossi - premiPagati

/-- @fonte tu_imposte_redditi 77 8 e
Deferred or instalment payment: the gain uses the share of cost matching the
sums received in the period. -/
def plusvalenzaRateale (incassato corrispettivoTotale costo : Euro) : Euro :=
  if corrispettivoTotale = 0 then 0 else incassato - costo * incassato / corrispettivoTotale

/-- @fonte tu_imposte_redditi 77 9
g) income: algebraic sum of differentials and other items per relationship
(cc. 7–8 apply); option premiums count when exercised or expired, or in the
gain if d)–f) assets are sold on exercise; gains on goods are ignored. -/
def redditoDerivati (differenziali : List Euro) (premiOpzioniChiuse : Euro) : Euro :=
  somma differenziali + premiOpzioniChiuse

/-- @fonte tu_imposte_redditi 77 10
h) income: positive difference between amounts received and amounts paid
plus inherent charges (no interest), less accrued uncollected capital
income; c. 8 e) applies. -/
def redditoAltriProventi (percepito pagato oneri rateiNonRiscossi : Euro) : Euro :=
  max 0 ((percepito - rateiNonRiscossi) - (pagato + oneri))

/-- @fonte tu_imposte_redditi 77 11
Crypto gains = consideration (or normal value exchanged) − cost; netted with
losses, carried forward four periods if declared; inherited: succession
value; gift: donor's cost; undocumented cost = zero; holding income taxed
without deduction. -/
def plusvalenzaCripto (corrispettivo : Euro) (costoDocumentato : Option Euro) : Euro :=
  corrispettivo - costoDocumentato.getD 0

/-- @fonte tu_imposte_redditi 77 11
Second period: crypto gains are netted with the related losses; an excess
of losses is carried forward in full against later crypto gains, not beyond
the fourth period, if stated in the return. Holding income (last period) is
added without any deduction. Returns (taxable, losses carried forward). -/
def redditoCripto (anno : Anno) (plus minus proventiDetenzione : Euro) (riporti : RiportiMinus)
    (indicataInDichiarazione : Bool) : Euro × RiportiMinus :=
  let r := compensaConRiporto anno (plus - minus) riporti indicataInDichiarazione
  (r.1 + proventiDetenzione, r.2)

/-- @fonte tu_imposte_redditi 77 12
Costs of business assets given in use to partners or family for less than
market value are never deductible. -/
def costoBeneASociDeducibile (corrispettivo valoreMercato : Euro) : Bool := corrispettivo ≥ valoreMercato

/-- @fonte tu_imposte_redditi 77 13
The difference between market value and annual fee is income of the
user under art. 76 c. 1 r). -/
def redditoUtilizzatore (valoreMercato corrispettivo : Euro) : Euro := max 0 (valoreMercato - corrispettivo)

/-- @fonte tu_imposte_redditi 77 14
Qualified gains and losses realised from 1 Jan 2021 by UCITS and supervised
AIFs established in EU/EEA states with information exchange do not count. -/
def esenteOICREstero (dal2021 ucitsOAifVigilato ueSeeConScambio : Bool) : Bool :=
  dal2021 && ucitsOAifVigilato && ueSeeConScambio

/-- @fonte tu_imposte_redditi 77 15
For art. 25 c. 2 and art. 304 c. 5, real estate traded or used directly in
the business is not counted. -/
def immobileRilevanteArt25c2 (merceOStrumentaleImpresa : Bool) : Bool := !merceOStrumentaleImpresa

/-- @fonte tu_imposte_redditi 77 16
Art. 25 c. 2 and art. 304 c. 5 do not apply to gains of the c. 14 funds. -/
def art25c2Applicabile (oicrComma14 : Bool) : Bool := !oicrComma14

/-! ## Art. 78 — Premi vincite e indennità -/

/-- @fonte tu_imposte_redditi 78 1
Prizes and wins of art. 76 c. 1 l) are income in full, without deduction,
save c. 2. -/
def redditoVincite (importo : Euro) (casinoUESEE : Bool) : Euro := if casinoUESEE then 0 else importo

/-- @fonte tu_imposte_redditi 78 2
Wins paid by authorised casinos in Italy, the EU or the EEA do not count. -/
theorem vincite_casino : redditoVincite 100000 true = 0 := by decide

/-- @fonte tu_imposte_redditi 78 3
Receipts lottery: adult residents buying outside business with electronic
payment from their own (or family's, or by prior proxy) accounts, from
merchants transmitting receipts, giving their lottery code, may take part;
refusals can be reported (from 1 March 2021); prizes are not income and bear
no levy. -/
def partecipaLotteria (maggiorenne residente pagamentoElettronico fuoriImpresa codiceLotteria esercenteTrasmette
    contoProprioOFamiliareODelega : Bool) : Bool :=
  maggiorenne && residente && pagamentoElettronico && fuoriImpresa && codiceLotteria && esercenteTrasmette
    && contoProprioOFamiliareODelega

def redditoPremioLotteria (_premio : Euro) : Euro := 0

/-- @fonte tu_imposte_redditi 78 4
Amateur choirs and bands (art. 76 c. 1 u)): excluded up to 10,000 euro a
year; documented out-of-town travel, meals, lodging excluded (`totale`
includes those refunds). -/
def redditoCoriBande (totale rimborsiDocumentatiFuoriComune : Euro) : Euro :=
  max 0 (totale - rimborsiDocumentatiFuoriComune - 1000000)

/-! ## Art. 79 — Redditi di natura fondiaria -/

/-- @fonte tu_imposte_redditi 79 1
Census dues, tithes and land income not determinable by the cadastre, and
Italian property not to be recorded with rendita, count when and as
received. -/
def redditoFondiarioPercepito (percepitoNelPeriodo : Euro) : Euro := percepitoNelPeriodo

/-- @fonte tu_imposte_redditi 79 2
Foreign land and buildings: the net amount assessed abroad for the
corresponding period (or the foreign period ending in the Italian one);
buildings not taxed abroad: rent received less 15%. -/
def redditoImmobileEstero (valutazioneEstera : Option Euro) (canonePercepito : Euro) : Euro :=
  match valutazioneEstera with
  | some v => v
  | none => canonePercepito - pct canonePercepito 15 100

/-! ## Art. 80 — Altri redditi -/

/-- @fonte tu_imposte_redditi 80 1
76 c. 1 o) income: amount received, less 25% if the rights were bought for
consideration. -/
def redditoDirittiAcquistati (percepito : Euro) (acquistatiOnerosi : Bool) : Euro :=
  if acquistatiOnerosi then percepito - pct percepito 25 100 else percepito

/-- @fonte tu_imposte_redditi 80 2
p), s), t): amount received minus specifically inherent expenses; p), q)
gains as under art. 95 (input). -/
def redditoDiversoNetto (percepito speseInerenti : Euro) : Euro := percepito - speseInerenti

/-- @fonte tu_imposte_redditi 80 3
Occasional commercial operations (s)) of farmers beyond the limits «di cui
al comma 2, lettera c» of art. 34 (sic: c) is plant production in buildings;
the handling and processing limits are in letter e), see `AnomalieA`): the
art. 66 cc. 2–3 profitability rates (15% / 25%) apply. -/
def redditoOccasionaleAgricoltore (corrispettiviManipolazione corrispettiviServizi : Euro) : Euro :=
  redditoManipolazioneAltri corrispettiviManipolazione + redditoServiziAgricoli corrispettiviServizi

end LeanLeggi.Codice.ImposteRedditi.ParteA
