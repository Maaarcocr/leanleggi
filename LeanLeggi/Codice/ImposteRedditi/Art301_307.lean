import LeanLeggi.Codice.ImposteRedditi.VocabolarioD
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 301–307
Società di comodo, IRES surcharge, dividends to società semplici, substitute
tax on capital gains (regime dichiarativo, amministrato, gestito).

@nonnormativo tu_imposte_redditi 307 15 approval of the return form by provvedimento
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteD
open LeanLeggi.Codice

/-! ## Art. 301 — Società di comodo -/

/-- Kind of real-estate fixed asset for cc. 1 b) and 3 b). -/
inductive TipoImmobile
  | ordinario
  | a10
  /-- residential, acquired or revalued in the year or the two preceding -/
  | abitativoRecente
  /-- in a comune with fewer than 1,000 inhabitants (overrides the others) -/
  | comunePiccolo
  deriving DecidableEq, Repr

/-- Asset values (already averaged where c. 2 requires; leased assets at the
lessor's cost or, failing documents, lease payments plus redemption price). -/
structure BeniComodo where
  /-- a) art. 94 c. 1 c), d), e) assets + quotas in art. 5 companies + credits -/
  titoliECrediti : Euro
  /-- b) real-estate fixed assets by kind -/
  immobili : List (TipoImmobile × Euro)
  /-- c) art. 48 c. 1 a) TU IVA assets (ships) -/
  navi : Euro
  /-- d) other fixed assets -/
  altreImmobilizzazioni : Euro

/-- Percent in basis points for c. 1 b). -/
def pbImmobiliTest : TipoImmobile → Int
  | .ordinario => 300 | .a10 => 250 | .abitativoRecente => 200 | .comunePiccolo => 50

/-- Percent in basis points for c. 3 b). -/
def pbImmobiliMinimo : TipoImmobile → Int
  | .ordinario => 238 | .a10 => 200 | .abitativoRecente => 150 | .comunePiccolo => 45

/-- @fonte tu_imposte_redditi 301 1
Minimum revenue: 1 % of a), 3 % (A/10 2.5 %, recent residential 2 %, small
comuni 0.5 %) of real estate, 6 % of ships, 15 % of other fixed assets. -/
def ricaviMinimiComodo (b : BeniComodo) : Euro :=
  aliquotaPB b.titoliECrediti 100
  + (b.immobili.map fun (t, v) => aliquotaPB v (pbImmobiliTest t)).foldl (· + ·) 0
  + aliquotaPB b.navi 600 + aliquotaPB b.altreImmobilizzazioni 1500

/-- Causes of exclusion, c. 1 nn. 1)–11), and art. 301 c. 7. -/
structure EsclusioniComodo where
  obbligoSocietaCapitali : Bool           -- 1)
  primoPeriodo : Bool                     -- 2)
  amministrazioneControllataOStraordinaria : Bool -- 3)
  quotataOControllanteOControllataDaQuotata : Bool -- 4)
  serviziPubbliciTrasporto : Bool         -- 5)
  sociAlmeno50 : Bool                     -- 6)
  /-- 7) employees in each of the two previous years (minimum) -/
  dipendentiMinimoDueEsercizi : Nat
  proceduraConcorsuale : Bool             -- 8)
  valoreProduzione : Euro                 -- 9)
  totaleAttivo : Euro                     -- 9)
  quotaEntiPubbliciPct : Nat              -- 10)
  congruaStudiSettore : Bool              -- 11)
  /-- c. 7: objective situation identified by provvedimento of the Agency -/
  situazioneProvvedimento : Bool

/-- @fonte tu_imposte_redditi 301 1
Exclusions 1)–11) from the test. -/
def esclusoComodo (e : EsclusioniComodo) : Bool :=
  e.obbligoSocietaCapitali || e.primoPeriodo || e.amministrazioneControllataOStraordinaria
  || e.quotataOControllanteOControllataDaQuotata || e.serviziPubbliciTrasporto || e.sociAlmeno50
  || e.dipendentiMinimoDueEsercizi ≥ 10 || e.proceduraConcorsuale
  || e.valoreProduzione > e.totaleAttivo || e.quotaEntiPubbliciPct ≥ 20 || e.congruaStudiSettore

/-- @fonte tu_imposte_redditi 301 7
«Con provvedimento del direttore dell'Agenzia delle entrate possono essere
individuate determinate situazioni oggettive, [nelle quali] non trovano
applicazione le disposizioni di cui al presente articolo.» -/
def disapplicazioneProvvedimento (e : EsclusioniComodo) : Bool := e.situazioneProvvedimento

/-- Subjects in scope of c. 1. -/
def soggettoComodo (t : TipoSoggetto) (spaSapaSrl nonResidenteConSO : Bool) : Bool :=
  t == .snc || t == .sas || spaSapaSrl || nonResidenteConSO

/-- @fonte tu_imposte_redditi 301 1
«si considerano non operativi se l'ammontare complessivo dei ricavi, degli
incrementi delle rimanenze e dei proventi, esclusi quelli straordinari … e'
inferiore alla somma degli importi» of the percentages.
@fonte tu_imposte_redditi 301 2
Revenues and asset values are the averages of the year and the two
preceding: inputs are the three yearly values. -/
def nonOperativa (inAmbito : Bool) (e : EsclusioniComodo) (ricavi3 : List Euro) (beni3 : List BeniComodo) : Bool :=
  let media (xs : List Euro) : Euro := if xs.isEmpty then 0 else xs.foldl (· + ·) (0 : Euro) / (xs.length : Int)
  inAmbito && !esclusoComodo e && !disapplicazioneProvvedimento e &&
    media ricavi3 < media (beni3.map ricaviMinimiComodo)

/-- @fonte tu_imposte_redditi 301 2
Value of a leased asset: lessor's cost, or failing documentation the sum of
lease payments and redemption price; owned assets per art. 119 c. 1. -/
def valoreBeneLeasing (costoConcedente : Option Euro) (canoni riscatto : Euro) : Euro :=
  costoConcedente.getD (canoni + riscatto)

/-- @fonte tu_imposte_redditi 301 3
Presumed minimum income: 0.75 % of a), 2.38 % (A/10 2 %, recent residential
1.5 %, small comuni 0.45 %) of real estate, 4.75 % of ships, 12 % of other
fixed assets, on the values of the year. -/
def redditoMinimoComodo (b : BeniComodo) : Euro :=
  aliquotaPB b.titoliECrediti 75
  + (b.immobili.map fun (t, v) => aliquotaPB v (pbImmobiliMinimo t)).foldl (· + ·) 0
  + aliquotaPB b.navi 475 + aliquotaPB b.altreImmobilizzazioni 1200

/-- @fonte tu_imposte_redditi 301 3
«Le perdite di esercizi precedenti possono essere computate soltanto in
diminuzione della parte di reddito eccedente quello minimo». Taxable income
of a non-operating company (ordinary assessment powers aside). -/
def redditoImponibileComodo (b : BeniComodo) (reddito perditePregresse : Euro) : Euro :=
  max (redditoMinimoComodo b) (reddito - perditePregresse)

/-- @fonte tu_imposte_redditi 301 4
IRAP: net production value presumed not lower than the c. 3 minimum income
plus wages, co.co.co. fees, occasional self-employment fees and interest
expense. -/
def valoreProduzioneMinimo (b : BeniComodo) (retribuzioni cococo autonomiOccasionali interessiPassivi : Euro) : Euro :=
  redditoMinimoComodo b + retribuzioni + cococo + autonomiOccasionali + interessiPassivi

/-- Uses of a VAT credit. -/
structure UsoCreditoIva where
  rimborso : Bool
  compensazione : Bool
  cessione : Bool
  riportoAPeriodiSuccessivi : Bool

/-- @fonte tu_imposte_redditi 301 5
The VAT credit of a non-operating company «non e' ammessa al rimborso ne' puo'
costituire oggetto di compensazione … o di cessione»; after three consecutive
periods with VAT operations below the c. 1 amount it is no longer carried
forward. -/
def usiCreditoIvaAmmessi (nonOperativa : Bool) (periodiConsecutiviSottoSoglia : Nat) : UsoCreditoIva :=
  if nonOperativa then ⟨false, false, false, periodiConsecutiviSottoSoglia < 3⟩
  else ⟨true, true, true, true⟩

/-- @fonte tu_imposte_redditi 301 6
With objective situations that made the revenues, income or VAT operations
impossible, the company «puo' interpellare l'amministrazione» (art. 11 c. 1
e) L. 212/2000). The rules are disapplied if the answer is positive. -/
def disapplicazioneInterpello (situazioniOggettive rispostaPositiva : Bool) : Bool :=
  situazioniOggettive && rispostaPositiva

/-- @fonte tu_imposte_redditi 301 8
A taxpayer who believes the c. 6 conditions exist but filed no ruling
request, or got no positive answer, «deve darne separata indicazione nella
dichiarazione dei redditi». -/
def obbligoSeparataIndicazione (ritieneCondizioniC6 interpelloPresentato rispostaPositiva : Bool) : Bool :=
  ritieneCondizioniC6 && (!interpelloPresentato || !rispostaPositiva)

/-- @fonte tu_imposte_redditi 301 9
c. 1 applies from the period in progress at 31.12.1994 (`y` = year in which
the period is in progress at 31 December). -/
def comodoApplicabile (y : Nat) : Bool := y ≥ 1994

/-- @fonte tu_imposte_redditi 301 10
Artt. 172 c. 12 and 173 c. 21 also apply to mergers and demergers involving
non-operating companies. Returns whether those provisions apply. -/
def limitiFusioneApplicabili (applicabiliOrdinariamente coinvolgeSocietaComodo : Bool) : Bool :=
  applicabiliOrdinariamente || coinvolgeSocietaComodo

/-! ## Art. 302 — IRES surcharge for non-operating companies -/

/-- Inputs for the surcharge. -/
structure FattiMaggiorazione where
  nonOperativa : Bool
  redditoProprio : Euro
  /-- income imputed by transparency from a participated (art. 124) when this
  company is the participant: excluded (c. 4 second period) -/
  redditoImputatoDaPartecipataArt124 : Euro
  /-- art. 5 income imputed by a non-operating partnership to this IRES company -/
  redditoImputatoDaComodoArt5 : Euro

/-- @fonte tu_imposte_redditi 302 1
«applicata con una maggiorazione di 10,5 punti percentuali»; also on art. 5
income imputed by a non-operating company to an IRES subject.
@fonte tu_imposte_redditi 302 4
A participant opting for art. 124 applies it «senza tener conto del reddito
imputato dalla societa' partecipata». Surcharge amount. -/
def maggiorazioneComodo (f : FattiMaggiorazione) : Euro :=
  (if f.nonOperativa then aliquotaPB (max 0 (f.redditoProprio - f.redditoImputatoDaPartecipataArt124)) 1050 else 0)
  + aliquotaPB (max 0 f.redditoImputatoDaComodoArt5) 1050

/-- Who pays the surcharge. -/
inductive VersanteMaggiorazione | consolidanteOPartecipante | societaStessa
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 302 2
A non-operating company in the national consolidation (art. 126)
«assoggett[a] autonomamente il proprio reddito imponibile alla
maggiorazione … e provvedono al relativo versamento».
@fonte tu_imposte_redditi 302 3
Same for art. 5 income imputed to a company in a consolidation.
@fonte tu_imposte_redditi 302 4
Same for a non-operating company participated under art. 124 or 125. -/
def versanti302 (inConsolidatoOImputataAConsolidato partecipataArt124o125 : Bool) :
    VersanteMaggiorazione × VersanteMaggiorazione :=
  -- (who pays ordinary IRES on the company's income, who pays the surcharge)
  (if inConsolidatoOImputataAConsolidato || partecipataArt124o125 then .consolidanteOPartecipante else .societaStessa,
   .societaStessa)

/-- @fonte tu_imposte_redditi 302 5
cc. 1–4 apply from the period after the one in progress at 17.9.2011. -/
def maggiorazioneApplicabile (annoPeriodoInCorsoAl17_9_2011 y : Nat) : Bool :=
  y > annoPeriodoInCorsoAl17_9_2011

/-! ## Art. 303 — Dividends to società semplici -/

/-- Partner of a società semplice receiving its share. -/
inductive SocioSS
  | soggettoIres          -- a) art. 98
  | imprenditoreIrpef     -- b) art. 70
  | personaFisicaNonImpresa -- c) art. 74
  | enteNonCommerciale    -- d) art. 82 c. 1 c)
  | nonResidente (art55c5 : Bool) -- e)
  deriving DecidableEq, Repr

/-- Treatment of the share. -/
inductive TrattamentoDividendo
  | imponibile (quota : Euro)
  | ritenuta (aliquotaPB : Int)
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 303 1
Dividends are attributed by transparency; per share: a) 95 % excluded;
b) 41.86 % excluded (in the year received); c) withholding of art. 55 TU
versamenti; d) fully taxable; e) art. 55 withholding (rate of art. 55 c. 5
for those subjects). `aliquota55` and `aliquota55c5` in basis points. -/
def trattamentoDividendoSS (s : SocioSS) (quota : Euro) (aliquota55 aliquota55c5 : Int) : TrattamentoDividendo :=
  match s with
  | .soggettoIres => .imponibile (quota - aliquotaPB quota 9500)
  | .imprenditoreIrpef => .imponibile (quota - aliquotaPB quota 4186)
  | .personaFisicaNonImpresa => .ritenuta aliquota55
  | .enteNonCommerciale => .imponibile quota
  | .nonResidente c5 => .ritenuta (if c5 then aliquota55c5 else aliquota55)

theorem dividendo_ires : trattamentoDividendoSS .soggettoIres 10000 2600 120 = .imponibile 500 := by decide

/-- @fonte tu_imposte_redditi 303 2
«Resta fermo il regime fiscale applicabile agli utili provenienti da imprese
o enti … a regime fiscale privilegiato» (art. 162 c. 1). -/
def regimeDividendoSS (paradisoFiscale : Bool) (regimeParadisi regime303 : α) : α :=
  if paradisoFiscale then regimeParadisi else regime303

/-- @fonte tu_imposte_redditi 303 3
For shares in centralized deposit, the art. 57 substitute tax replaces the
withholding, same rate and conditions; both operated on the information
given by the società semplice. -/
inductive PrelievoDividendo | ritenutaArt55 | sostitutivaArt57
  deriving DecidableEq, Repr

def prelievoDividendoSS (depositoAccentrato : Bool) : PrelievoDividendo :=
  if depositoAccentrato then .sostitutivaArt57 else .ritenutaArt55

/-! ## Art. 304 — Substitute tax on redditi diversi d)–i) -/

/-- @fonte tu_imposte_redditi 304 1
Gains under art. 76 c. 1 d)–i) bear a substitute tax of 26 %; white-list
government bonds count «nella misura del 48,08 per cento». Not for art. 77
c. 4 (tax-haven) gains unless the art. 96 c. 1 c) conditions are proved by
ruling: those go to the ordinary taxation (`none`).
@fonte tu_imposte_redditi 304 7
For crypto-assets (lett. i) realized from 1.1.2026 the rate is 33 %; for
euro e-money tokens 26 %. Returns the tax. -/
def sostitutivaRedditiDiversi (reddito : Euro) (titoliWhiteList partecipazioneParadisoArt77c4
    interpelloArt96c1c criptoLetteraI emtInEuro : Bool) (realizzo : Data) : Option Euro :=
  if partecipazioneParadisoArt77c4 && !interpelloArt96c1c then none
  else
    let base := if titoliWhiteList then pct reddito 4808 10000 else reddito
    let pbAliq := if criptoLetteraI && !emtInEuro && Data.le ⟨2026, 1, 1⟩ realizzo then 3300 else 2600
    some (aliquotaPB base pbAliq)

theorem crypto_33 : sostitutivaRedditiDiversi 10000 false false false true false ⟨2026, 3, 1⟩ = some 3300 := by decide

/-- @fonte tu_imposte_redditi 304 7
«Non costituisce realizzo di plusvalenza o minusvalenza la mera conversione
tra euro e token di moneta elettronica denominati in euro, ne' il rimborso in
euro del relativo valore nominale.» Tokens qualify if stably pegged to the
euro with reserves fully in euro assets at EU-authorized entities. -/
def realizzoCrypto (conversioneEuroEmt rimborsoNominaleEmt : Bool) : Bool :=
  !(conversioneEuroEmt || rimborsoNominaleEmt)

def emtDenominatoInEuro (ancoratoEuro riserveInteramenteInEuroPressoAutorizzatiUe : Bool) : Bool :=
  ancoratoEuro && riserveInteramenteInEuroPressoAutorizzatiUe

/-- @fonte tu_imposte_redditi 304 2
Second period: «L'obbligo di dichiarazione non sussiste per le plusvalenze e
gli altri proventi per i quali il contribuente abbia esercitato l'opzione di
cui all'articolo 306.»
@parziale the first period only allows ministerial decrees on documentation -/
def obbligoDichiarazione304 (opzioneArt306 : Bool) : Bool := !opzioneArt306

/-- @fonte tu_imposte_redditi 304 3
Paid directly «nei termini e nei modi previsti per il versamento delle
imposte sui redditi dovute a saldo in base alla dichiarazione». -/
def scadenzaSostitutiva304 (scadenzaSaldoImposteRedditi : Data) : Data := scadenzaSaldoImposteRedditi

/-- @fonte tu_imposte_redditi 304 4
Gains and income of art. 76 c. 1 e)–h) of non-residents of art. 67 c. 1 TU
versamenti do not concur to income,
@fonte tu_imposte_redditi 304 5
except gains on unlisted participations whose value «per piu' della meta'
… in qualsiasi momento nel corso dei trecentosessantacinque giorni che
precedono la loro cessione» derives from Italian real estate. -/
def esenteNonResidente (soggettoArt67c1 letteraEaH partecipazioneNonQuotata : Bool)
    (quotaImmobiliareMaxPct : Nat) : Bool :=
  soggettoArt67c1 && letteraEaH && !(partecipazioneNonQuotata && quotaImmobiliareMaxPct > 50)

/-- @fonte tu_imposte_redditi 304 6
@fonte tu_imposte_redditi 306 11
@fonte tu_imposte_redditi 307 14
For assessment, collection, sanctions, refunds and litigation on the
substitute tax «si applicano le disposizioni previste in materia di imposte
sui redditi». -/
def disciplinaProceduraleSostitutiva (regoleImposteRedditi : α) : α := regoleImposteRedditi

/-! ## Art. 305 — Anti-avoidance -/

/-- @fonte tu_imposte_redditi 305 1
A donee (or gratuitous successor) who sells the securities «entro i
successivi cinque anni, e' tenuto al pagamento dell'imposta sostitutiva come
se la donazione non fosse stata fatta». Tax cost to use. -/
def costoFiscaleDonazione (mesiDallaDonazione : Nat) (costoDonante costoDonatario : Euro) : Euro :=
  if mesiDallaDonazione < 60 then costoDonante else costoDonatario

/-! ## Art. 306 — Regime del risparmio amministrato -/

/-- Kind of gain under art. 76 c. 1. -/
inductive LetteraRedditoDiverso | d | e | f | fTermineValute | fDepositiValuta | g | h | i
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 306 1
Option per gain on d), e), f) (not currency deposits) if the securities are
in custody/administration with banks, SIM or other designated subjects; for
forward currency sales, g), h) and i) only if those subjects intervene as
intermediaries or counterparties. White-list bonds count at 48.08 %.
@fonte tu_imposte_redditi 306 2
For crypto (i) the option may also be given to the VASPs of art. 3 c. 2
v-bis) D.Lgs. 231/2007. -/
def opzioneAmministratoAmmessa (l : LetteraRedditoDiverso) (inCustodiaPressoIntermediario
    intermediarioInterviene operatoreVaspArt3 : Bool) : Bool :=
  match l with
  | .d | .e | .f => inCustodiaPressoIntermediario
  | .fDepositiValuta => false
  | .fTermineValute | .g | .h => intermediarioInterviene
  | .i => intermediarioInterviene || operatoreVaspArt3

/-- @fonte tu_imposte_redditi 306 1
White-list bonds: «computati nella misura del 48,08 per cento». -/
def baseAmministrato (reddito : Euro) (titoliWhiteList : Bool) : Euro :=
  if titoliWhiteList then pct reddito 4808 10000 else reddito

/-- @fonte tu_imposte_redditi 306 3
The option is exercised at the opening of the account or, for existing
accounts, before the start of the period (for g), h) also at the first
contract); it lasts the whole period, revocable by year end for the next
period. For non-residents and for OICR units the intermediary applies the
tax even without option unless the taxpayer renounces (effective from the
next operation).
@parziale the reporting duties of non-resident intermediaries (art. 10 D.Lgs. 461/1997) are not encoded -/
def regimeAmministratoAttivo (opzioneTempestiva revocataEntroAnnoPrecedente nonResidenteOOicr rinuncia : Bool) : Bool :=
  (opzioneTempestiva && !revocataEntroAnnoPrecedente) || (nonResidenteOOicr && !rinuncia)

/-- @fonte tu_imposte_redditi 306 4
The intermediary applies the tax on each gain; lacking data it must ask the
taxpayer before the operation and «sospendono l'esecuzione delle operazioni»
until it gets them; for crypto a self-declaration is not admitted; on
inaccurate information the tax is recovered only from the taxpayer (plus the
art. 69-bis TU sanzioni penalty). -/
def operazioneEseguibile (datiDisponibili : Bool) (datiDaDocumentazione datiDaAutocertificazione crypto : Bool) : Bool :=
  datiDisponibili || datiDaDocumentazione || (datiDaAutocertificazione && !crypto)

inductive ResponsabileRecupero | contribuente | intermediario
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 306 4
«il recupero dell'imposta sostitutiva non applicata o applicata in misura
inferiore e' effettuato esclusivamente a carico del contribuente». -/
def responsabileRecuperoInesattaComunicazione : ResponsabileRecupero := .contribuente

/-- @fonte tu_imposte_redditi 306 5
For homogeneous categories the cost is the weighted average cost of the
category (not for forward currency sales). Input: list of (quantity, unit
cost). -/
def costoMedioPonderato (lotti : List (Int × Euro)) : Euro :=
  let q := (lotti.map Prod.fst).foldl (· + ·) 0
  if q = 0 then 0 else (lotti.map fun (n, c) => n * c).foldl (· + ·) 0 / q

theorem costo_medio : costoMedioPonderato [(10, 100), (30, 200)] = 175 := by decide

/-- @fonte tu_imposte_redditi 306 6
Losses offset later gains in the same relationship, same period and «nei
successivi ma non oltre il quarto»; on revocation or closure (or OICR
redemption) they move to another relationship of the same holders, or to the
return, within the same fourth-period limit; certification is issued. -/
def perditaAmministratoUtilizzabile (annoPerdita y : Nat) : Bool :=
  annoPerdita ≤ y && y ≤ annoPerdita + 4

/-- @fonte tu_imposte_redditi 306 7
A transfer to a relationship of different holders, or to a managed account
(art. 307), is a sale at the value under art. 307 c. 5 «salvo che il
trasferimento non sia avvenuto per successione o donazione»; the
intermediary may suspend operations until funded. -/
def trasferimentoRealizzo (intestatariDiversiOGestione successioneODonazione : Bool) : Bool :=
  intestatariDiversiOGestione && !successioneODonazione

/-- @fonte tu_imposte_redditi 306 8
On withdrawal, transfer to the same holders, or revocation, the cost is
the one determined under cc. 4–5 as certified by the intermediary. -/
def costoDopoPrelievo (costoCertificatoC4C5 : Euro) : Euro := costoCertificatoC4C5

/-- @fonte tu_imposte_redditi 306 9
The intermediary pays «entro il giorno 16 del secondo mese successivo a
quello in cui e' stata applicata»; certificates by March of the following
year or within 12 days of a request. -/
def scadenzaVersamentoAmministrato (applicazione : Data) : Data := giorno16MeseSuccessivo applicazione 2

/-- Certificate deadline: end of March of the following year, or 12 days
after the request (as a day count) when requested. -/
def scadenzaAttestazioneAmministrato (anno : Nat) : Data := ⟨anno + 1, 3, 31⟩
def scadenzaAttestazioneSuRichiesta (giornoRichiesta : Giorno) : Giorno := giornoRichiesta + 12

/-- @fonte tu_imposte_redditi 306 10
Annual communication to the Agency, by the deadline of the withholding
agents' return (art. 4 c. 4-bis DPR 322/1998), of total gains and substitute
taxes of the previous calendar year. -/
def obbligoComunicazioneAmministrato (applicatoImposteAnnoPrecedente : Bool) : Bool := applicatoImposteAnnoPrecedente

/-! ## Art. 307 — Regime del risparmio gestito -/

/-- @fonte tu_imposte_redditi 307 1
Individuals with a non-business portfolio managed by an authorized subject
may opt for the substitute tax on income of artt. 46 and 76 c. 1 d)–i);
not for art. 77 c. 4 holdings unless art. 96 c. 1 c) is proved by ruling. -/
def opzioneGestitoEfficace (patrimonioNonImpresa gestoreAbilitato partecipazioneArt77c4 interpello : Bool) : Bool :=
  patrimonioNonImpresa && gestoreAbilitato && (!partecipazioneArt77c4 || interpello)

/-- @fonte tu_imposte_redditi 307 2
Option at signing or, for existing contracts, before the start of the
period; effective for the period, revocable only by the end of each calendar
year for the following period. -/
def opzioneGestitoVigente (esercitataPrimaDelPeriodo revocataEntroFineAnnoPrecedente : Bool) : Bool :=
  esercitataPrimaDelPeriodo && !revocataEntroFineAnnoPrecedente

/-- Withholdings and substitute taxes not applied inside a managed portfolio (c. 3 a)–f)). -/
inductive PrelievoEscluso
  | sostitutiva63c1c2 | ritenuta48c2 | ritenute48c3c4e58 | ritenute55c1c6 | ritenuta59c1c2c8 | ritenutaFondiImmobiliari
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 307 3
With the option, income entering the result «non [è] soggett[o] alle imposte
sui redditi, nonche' all'imposta sostitutiva di cui all'articolo 304, comma 1»,
and the withholdings a)–f) are not applied. -/
def prelievoApplicabileInGestione (opzione : Bool) (_p : PrelievoEscluso) : Bool := !opzione

/-- Data for the managed-portfolio result. -/
structure DatiGestione where
  patrimonioFine : Euro
  prelievi : Euro
  conferimenti : Euro
  redditiSoggettiARitenuta : Euro
  redditiNelComplessivo : Euro
  redditiEsenti : Euro
  patrimonioInizio : Euro
  oneriECommissioni : Euro
  /-- part of the result from white-list bonds (counted at 48.08 %) -/
  quotaWhiteList : Euro

/-- @fonte tu_imposte_redditi 307 4
Result = end value (gross of the tax) + withdrawals − contributions − income
subject to withholding − income in the complessivo − exempt income − start
value, net of fees; white-list bond income at 48.08 %; rate 26 %.
@fonte tu_imposte_redditi 307 6
For contracts started or ended in the year, the value at signing / closing
replaces the start / end value (inputs already so).
@fonte tu_imposte_redditi 307 10
A negative result is carried to the following periods «ma non oltre il
quarto»: `perditeRiportabili` are the usable ones. Returns (result, tax). -/
def risultatoGestione (d : DatiGestione) (perditeRiportabili : Euro) : Euro × Euro :=
  let r := d.patrimonioFine + d.prelievi - d.conferimenti - d.redditiSoggettiARitenuta
    - d.redditiNelComplessivo - d.redditiEsenti - d.patrimonioInizio - d.oneriECommissioni
    - (d.quotaWhiteList - pct d.quotaWhiteList 4808 10000)
  let netto := r - min (max 0 r) perditeRiportabili
  (r, if netto > 0 then pct netto 26 100 else 0)

theorem gestito_esempio : (risultatoGestione ⟨11000, 0, 0, 0, 0, 0, 10000, 0, 0⟩ 0).2 = 260 := by decide

/-- @fonte tu_imposte_redditi 307 5
Valuation by CONSOB rules; but unlisted instruments or crypto «il cui valore
complessivo medio annuo sia superiore al 10 per cento dell'attivo medio
gestito» are at normal value (the option can be revoked for them). -/
def valoreNormaleObbligatorio (valoreMedioNonQuotati attivoMedio : Euro) : Bool :=
  10 * valoreMedioNonQuotati > attivoMedio

/-- @fonte tu_imposte_redditi 307 7
Contribution to a managed portfolio is a sale; if the instruments came from
a previous managed portfolio, the value at its closing is used; if from the
art. 306 regime, the value under art. 306 c. 7. Returns the contribution
value to use. -/
def valoreConferimento (valoreChiusuraGestionePrec valoreArt306c7 : Option Euro) (valoreCorrente : Euro) : Euro :=
  match valoreChiusuraGestionePrec, valoreArt306c7 with
  | some v, _ => v
  | none, some v => v
  | none, none => valoreCorrente

/-- @fonte tu_imposte_redditi 307 8
On withdrawal, transfer (except by succession or donation) or revocation,
the value on the day of withdrawal (c. 5 criteria) enters the result.
@fonte tu_imposte_redditi 307 9
That value is then the cost for later gains, certified by the manager. -/
def valorePrelievo (successioneODonazione : Bool) (valoreGiornoPrelievo : Euro) : Option Euro :=
  if successioneODonazione then none else some valoreGiornoPrelievo

/-- @fonte tu_imposte_redditi 307 11
Paid by the manager «entro il 16 febbraio di ciascun anno ovvero entro il
sedicesimo giorno del secondo mese successivo a quello in cui e' stato
revocato il mandato»; the manager may disinvest unless the client provides
funds by the 15th of the payment month. -/
def scadenzaGestito (anno : Nat) (revoca : Option Data) : Data :=
  match revoca with
  | some r => giorno16MeseSuccessivo r 2
  | none => ⟨anno + 1, 2, 16⟩

def disinvestimentoAmmesso (provvistaEntroIl15 : Bool) : Bool := !provvistaEntroIl15

/-- @fonte tu_imposte_redditi 307 12
The manager files the return on the taxes withheld together with its own
income return; managers other than art. 82 c. 1 a) and d) entities by the
withholding agents' deadline. -/
inductive TermineDichiarazioneGestore | conDichiarazioneRedditi | terminiSostituti
  deriving DecidableEq, Repr

def termineDichiarazioneGestore (enteArt82c1aOd : Bool) : TermineDichiarazioneGestore :=
  if enteArt82c1aOd then .conDichiarazioneRedditi else .terminiSostituti

/-- @fonte tu_imposte_redditi 307 13
A negative result at the end of the contract is certified, usable under art.
77 c. 4 [sic] or in another art. 306/307 relationship of the taxpayer; the
four-year window counts from each period in which the loss accrued. -/
def perditaGestioneUtilizzabile (annoMaturazione y : Nat) : Bool :=
  annoMaturazione ≤ y && y ≤ annoMaturazione + 4

end LeanLeggi.Codice.ImposteRedditi.ParteD
