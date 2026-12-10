import LeanLeggi.Codice.ImposteRedditi.Art027_045
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 46–54
Redditi di capitale; redditi di lavoro dipendente e assimilati.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteA
set_option linter.constructorNameAsVariable false
open LeanLeggi.Codice

/-! ## Art. 46 — Redditi di capitale -/

/-- Sources of capital income, art. 46 c. 1 a)–p). -/
inductive FonteCapitale
  /-- @fonte tu_imposte_redditi 46 1 a
  Interest and other proceeds of loans, deposits and current accounts. -/
  | a_mutuiDepositi
  /-- @fonte tu_imposte_redditi 46 1 b
  Interest and proceeds of bonds and similar securities, other non-share
  securities, and mass certificates. -/
  | b_obbligazioni
  /-- @fonte tu_imposte_redditi 46 1 c
  Perpetual annuities (artt. 1861, 1869 c.c.). -/
  | c_renditePerpetue
  /-- @fonte tu_imposte_redditi 46 1 d
  Fees for guarantees. -/
  | d_garanzie
  /-- @fonte tu_imposte_redditi 46 1 e
  Proceeds of peer-to-peer loans through platforms run by art. 106 TUB
  intermediaries or art. 114 TUB payment institutions authorised by the Bank
  of Italy (`piattaformaAutorizzata`). -/
  | e_p2p (piattaformaAutorizzata : Bool)
  /-- @fonte tu_imposte_redditi 46 1 f
  Profits from holdings in IRES-subject companies and entities, save art. 55
  c. 2 c) (promoters' and founders' shares: self-employment). -/
  | f_utiliSocieta (promotoreOFondatore : Bool)
  /-- @fonte tu_imposte_redditi 46 1 g
  Profits from associazioni in partecipazione and art. 2554 c.c. contracts,
  save art. 55 c. 2 b) (contribution of labour only: self-employment). -/
  | g_associazionePartecipazione (apportoSoloLavoro : Bool)
  /-- @fonte tu_imposte_redditi 46 1 h
  Proceeds of collective management of pooled assets. -/
  | h_gestioneCollettiva
  /-- @fonte tu_imposte_redditi 46 1 i
  Repos and pronti contro termine on securities and currencies. -/
  | i_pronti
  /-- @fonte tu_imposte_redditi 46 1 l
  Proceeds of guaranteed securities lending. -/
  | l_mutuoTitoli
  /-- @fonte tu_imposte_redditi 46 1 m
  Income in capitals paid under life and capitalisation insurance. -/
  | m_assicurazioniVita
  /-- @fonte tu_imposte_redditi 46 1 n
  Returns on pension benefits of art. 52 c. 1 m) paid periodically and on
  pension-purpose life annuities. -/
  | n_rendimentiPrevidenziali
  /-- @fonte tu_imposte_redditi 46 1 o
  Income imputed to trust beneficiaries (art. 82 c. 2), even non-resident,
  and income paid to residents by trusts in privileged-tax states (art. 162),
  even to non-identified beneficiaries. -/
  | o_trust
  /-- @fonte tu_imposte_redditi 46 1 p
  Other proceeds from the use of capital, except relationships yielding
  positive and negative differentials depending on an uncertain event. -/
  | p_altriImpieghi (eventoIncerto : Bool)

/-- @fonte tu_imposte_redditi 46 1
Whether the item is capital income (exceptions in f), g), p)). -/
def redditoDiCapitale : FonteCapitale → Bool
  | .e_p2p aut => aut
  | .f_utiliSocieta prom => !prom
  | .g_associazionePartecipazione lav => !lav
  | .p_altriImpieghi inc => !inc
  | _ => true

/-- @fonte tu_imposte_redditi 46 2 a
Similar to shares: instruments of art. 82 c. 1 a), b), d) entities whose
remuneration consists totally of participation in the economic results of
the issuer, its group or the deal; for foreign issuers (d)) only if the
remuneration is totally non-deductible in the issuer's state, as stated by
the issuer or other certain evidence. -/
def similareAzioni (remunerazioneTotalmentePartecipativa emittenteEstero indeducibileEstero : Bool) : Bool :=
  remunerazioneTotalmentePartecipativa && (!emittenteEstero || indeducibileEstero)

/-- @fonte tu_imposte_redditi 46 2 b
Similar to bonds: 1) interest-bearing vouchers of car hire-purchase
companies (R.D.L. 436/1927); 2) mass securities with an unconditional
obligation to pay at maturity not less than the stated sum, giving no
participation in or control of management. -/
def similareObbligazioni (buonoVenditaRateAuto : Bool) (titoloMassa obbligoIncondizionatoNonInferiore partecipazioneGestione : Bool) : Bool :=
  buonoVenditaRateAuto || (titoloMassa && obbligoIncondizionatoNonInferiore && !partecipazioneGestione)

/-- Tax treatment classes for securities. -/
inductive TrattamentoTitolo | obbligazioniSpaQuotate | titoliStato | ordinario
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 46 3
Securitisation notes (art. 5 L. 130/1999) are treated as bonds of SpA with
shares listed on Italian regulated markets (incl. parte I, titolo II, capo
II, sez. IV TU versamenti). -/
def trattamentoCartolarizzazione (titoloL130 : Bool) : TrattamentoTitolo :=
  if titoloL130 then .obbligazioniSpaQuotate else .ordinario

/-- @fonte tu_imposte_redditi 46 4
Securities of international bodies set up by agreements in force in Italy
are treated as Italian State securities for all tax purposes. -/
def trattamentoOrganismiInternazionali (emessoDaOrganismoInternazionale : Bool) : TrattamentoTitolo :=
  if emessoDaOrganismoInternazionale then .titoliStato else .ordinario

/-! ## Art. 47 — Determinazione del reddito di capitale -/

/-- @fonte tu_imposte_redditi 47 1
Capital income is the interest, profits and proceeds received in the period
«senza alcuna deduzione»; for a), b), g), h) it includes the difference
between what is received at maturity and the issue price or sum invested;
for h) at the exchange rate of the day invested or cashed; for b), the part
depending on uncertain parameters accrues entirely when they become
relevant; i) positive difference of the overall transfer prices less the
coupons accrued (save exempt income); l) fee plus the equivalent of the
coupons accrued. -/
def redditoCapitale (proventi differenzaScadenza : Euro) (f : FonteCapitale) : Euro :=
  match f with
  | .a_mutuiDepositi | .b_obbligazioni | .g_associazionePartecipazione _ | .h_gestioneCollettiva =>
      proventi + differenzaScadenza
  | _ => proventi

def redditoPronti (corrispettivoTermine corrispettivoPronti interessiMaturatiNonEsenti : Euro) : Euro :=
  max 0 (corrispettivoTermine - corrispettivoPronti) - interessiMaturatiNonEsenti

def redditoMutuoTitoli (compenso controvaloreInteressi : Euro) : Euro := compenso + controvaloreInteressi

/-- @fonte tu_imposte_redditi 47 2
Loans: interest is presumed received at the due dates and in the amount
agreed in writing, failing which as accrued in the period; failing a
written rate, at the legal rate (input). -/
def interessiPresunti (pattuitiScritto : Option Euro) (maturati : Euro) (capitale saggioLegale4 : Int)
    (misuraScritta : Bool) : Euro :=
  if !misuraScritta then applica4 capitale saggioLegale4
  else pattuitiScritto.getD maturati

/-- @fonte tu_imposte_redditi 47 3
For current accounts and banking operations in current account, interest
offset by law or contract counts as received. -/
def interessiContoCorrente (accreditati compensati : Euro) : Euro := accreditati + compensati

/-- @fonte tu_imposte_redditi 47 4
Life and capitalisation insurance capitals are income for the excess over
premiums paid; capital converted into an annuity counts as paid; not for
capital benefits under D.Lgs. 252/2005. -/
def redditoPolizza (capitale premi : Euro) (prestazioneD252 : Bool) : Euro :=
  if prestazioneD252 then 0 else capitale - premi

/-- @fonte tu_imposte_redditi 47 5
n) income: each annuity instalment less the instalment computed without
financial returns. -/
def redditoRendimentoRata (rata rataSenzaRendimenti : Euro) : Euro := rata - rataSenzaRendimenti

/-- @fonte tu_imposte_redditi 47 6
Foreign trusts: if income and capital cannot be told apart, the whole amount
received is income. -/
def redditoTrust (percepito redditoDistinto : Option Euro) : Euro :=
  match redditoDistinto with
  | some r => r
  | none => percepito.getD 0

/-- @fonte tu_imposte_redditi 47 7
Securities lending with pledge in cash or goods: proceeds of the collateral
belong to the pledgor if the pledgee does no act of disposal on it (escrow
accounts referable to the pledgor, and re-pledging in further lending whose
beneficiaries do not dispose, are not acts of disposal). -/
def proventiGaranziaAlCostituente (attoDisposizione contoVincolatoORipegno : Bool) : Bool :=
  !attoDisposizione || contoVincolatoORipegno

/-- @fonte tu_imposte_redditi 47 8
For i), l) and equivalent operations, the art. 98 c. 2 regime, withholdings
and foreign tax credits go to the recipient only if they would have gone to
the beneficial owner. -/
def regimeAlPercettore (spettanteAlBeneficiarioEffettivo : Bool) : Bool := spettanteAlBeneficiarioEffettivo

/-! ## Art. 48 — Versamenti dei soci -/

/-- @fonte tu_imposte_redditi 48 1
Sums paid by members to commercial companies and art. 82 c. 1 b) entities
are deemed loans unless the accounts show another title. -/
def versamentoPresuntoMutuo (altroTitoloDaBilancio : Bool) : Bool := !altroTitoloDaBilancio

/-- @fonte tu_imposte_redditi 48 2
Same for sums paid to associations and consortia by members. -/
def versamentoAssociazionePresuntoMutuo (altroTitoloDaRendiconto : Bool) : Bool :=
  versamentoPresuntoMutuo altroTitoloDaRendiconto

/-! ## Art. 49 — Utili da partecipazione -/

/-- @fonte tu_imposte_redditi 49 1
Whatever the shareholders resolve, the year's profit and the reserves other
than those of c. 5 (not in tax suspension) are presumed distributed first.
Returns the part of a distribution deemed profit. -/
def quotaUtilePresunta (distribuzione utileERiserveDisponibili : Euro) : Euro :=
  min distribuzione utileERiserveDisponibili

/-- @fonte tu_imposte_redditi 49 2
Associazione in partecipazione (art. 118 c. 15 b)) with an associante under
art. 75: profits count for 58.14% if the contribution exceeds 25% of final
inventories (artt. 101–102) plus depreciable assets net of depreciation
(art. 119); with non-resident associanti only if art. 46 c. 2 a) last
period is met, otherwise in full. -/
def utileAssociato (utile apporto rimanenze beniNetti : Euro) (associanteNonResidente condizioneIndeducibilita : Bool) : Euro :=
  if associanteNonResidente && !condizioneIndeducibilita then utile
  else if 4 * apporto > rimanenze + beniNetti then pct utile 5814 10000
  else utile

/-- @fonte tu_imposte_redditi 49 3
Profits in kind: normal value at the date of art. 118 c. 2 a). -/
def utileInNatura (valoreNormaleAllaData : Euro) : Euro := valoreNormaleAllaData

/-- @fonte tu_imposte_redditi 49 4
Profits from privileged-tax states (art. 162 c. 1), directly or through
controlled foreign holdings, count in full, unless already imputed under
art. 186 c. 9 or the art. 162 c. 2 b) condition is shown from the first
period of holding; under art. 162 c. 2 a) the controlling resident gets a
credit (art. 185) for the investee's taxes, within the Italian tax, added to
income; failing ruling, the receipt must be reported in the return.
Returns (taxable share in 1/10,000 of the profit, credit allowed?). -/
def utiliParadiso (daParadiso giaImputatoArt186c9 esimente162c2b esimente162c2a : Bool) : Int × Bool :=
  if daParadiso && !giaImputatoArt186c9 && !esimente162c2b then (10000, false)
  else (0, daParadiso && esimente162c2a)

def redditoConCredito (reddito credito : Euro) : Euro := reddito + credito

/-- @fonte tu_imposte_redditi 49 5
Distributions from share premium, equalisation interest, capital
contributions and tax-free revaluation balances are not profits, but reduce
the tax cost of the shares. Returns (profit, new cost). -/
def distribuzioneRiserveCapitale (ricevuto costo : Euro) : Euro × Euro := (0, costo - ricevuto)

/-- @fonte tu_imposte_redditi 49 6
Bonus shares from capitalised reserves are not profits; a later reduction
of capital is a distribution of profits to the extent the increase came
from reserves other than those of c. 5, imputed first to them (oldest first). -/
def riduzioneCapitaleUtile (riduzione aumentoDaRiserveUtili : Euro) : Euro :=
  min riduzione aumentoDaRiserveUtili

/-- @fonte tu_imposte_redditi 49 7
On withdrawal, exclusion, redemption, capital reduction or liquidation, the
part exceeding the price paid for the cancelled shares is profit. -/
def utileRecesso (ricevuto prezzoPagato : Euro) : Euro := max 0 (ricevuto - prezzoPagato)

/-- @fonte tu_imposte_redditi 49 8
The article also applies, as far as applicable, to profits from IRES
entities other than companies. -/
def applicabileEnti (enteIres : Bool) : Bool := enteIres

/-- @fonte tu_imposte_redditi 49 9
For c. 4 and art. 98 c. 4, profits received from the period after 31 Dec
2014 but accrued when the investee was not in the D.M. 21 Nov 2001 list
(or, later, not privileged) are not from a privileged state; on sale the
reserve layers pass to the buyer. -/
def nonDaParadiso (percepitoDopo2014 maturatoInStatoNonPrivilegiato : Bool) : Bool :=
  percepitoDopo2014 && maturatoInStatoNonPrivilegiato

/-- @fonte tu_imposte_redditi 49 10
Distributions are presumed to come first from profits not from privileged
states. Returns (non-privileged part, privileged part). -/
def stratificazione (distribuzione riserveNonPrivilegiate : Euro) : Euro × Euro :=
  let np := min distribuzione riserveNonPrivilegiate
  (np, distribuzione - np)

/-! ## Art. 50 — Redditi imponibili ad altro titolo -/

/-- @fonte tu_imposte_redditi 50 1
Interest and profits of artt. 46–49 earned by art. 82 c. 1 a), b) entities,
permanent establishments of d) entities, or in business, are not capital
income. -/
def esclusoCapitale (enteArt82ab stabileOrgD inImpresa : Bool) : Bool := enteArt82ab || stabileOrgD || inImpresa

/-- @fonte tu_imposte_redditi 50 2
Such proceeds, unless subject to final withholding or substitute tax, are
business income. -/
def componenteImpresa (esclusoCapitale ritenutaTitoloImpostaOSostitutiva : Bool) : Bool :=
  esclusoCapitale && !ritenutaTitoloImpostaOSostitutiva

/-! ## Art. 51 — Redditi di lavoro dipendente -/

/-- @fonte tu_imposte_redditi 51 1
Employment income derives from work under the direction of others, any
qualification, incl. home work when employment under labour law. -/
def lavoroDipendente (allaDipendenzaESottoDirezione lavoroDomicilioDipendente : Bool) : Bool :=
  allaDipendenzaESottoDirezione || lavoroDomicilioDipendente

/-- @fonte tu_imposte_redditi 51 2
Also employment income: a) pensions and equivalent allowances; b) sums of
art. 429 last para. c.p.c. -/
def fonteArt51c2 (pensione somme429 : Bool) : Option FonteLavoro :=
  if pensione then some .pensione else if somme429 then some .somme429cpc else none

/-! ## Art. 52 — Redditi assimilati -/

/-- Facts for the conditions of art. 52 c. 1. -/
structure FattiAssimilato where
  /-- a) compensation; salari correnti -/
  compenso : Euro := 0
  salariCorrenti : Euro := 0
  /-- b) to be paid back to the employer by contract or to the State by law -/
  riversato : Bool := false
  /-- c) the student is employed by the payer -/
  dipendenteErogante : Bool := false
  /-- d) the office falls in the employee's duties or the profession's object -/
  compitiIstituzionaliOProfessione : Bool := false
  /-- g) rendered by professionals or in business -/
  professionistaOImpresa : Bool := false
  /-- l) annuity with pension function -/
  funzionePrevidenziale : Bool := false
  /-- n) annuity of art. 46 c. 1 c) -/
  renditaPerpetua : Bool := false

/-- @fonte tu_imposte_redditi 52 1
Assimilated income, letters a)–p), with their conditions: a) co-operative
members within current wages + 20%; b) third-party fees not reversed; c)
grants if no employment with the payer; d) directors, auditors, co.co.co.
outside the duties or profession; e) priests; f) intramoenia; g) public
functions (not by professionals or in business), tax judges, honorary
magistrates; h) honorary magistrates under L. 213/2023; i) parliamentary
and elective allowances and life annuities; l) annuities without pension
function; m) supplementary pensions and PEPP; n) other periodic allowances
(art. 10 c. 1 c), d) included, art. 46 c. 1 c) excluded); o) socially useful
work; p) horse-racing officials in the register. Returns the assimilated
amount. -/
def importoAssimilato (l : Lettera52) (f : FattiAssimilato) (importo : Euro) : Euro :=
  match l with
  | .a => min importo (pct f.salariCorrenti 120 100)
  | .b => if f.riversato then 0 else importo
  | .c => if f.dipendenteErogante then 0 else importo
  | .d => if f.compitiIstituzionaliOProfessione then 0 else importo
  | .g => if f.professionistaOImpresa then 0 else importo
  | .l => if f.funzionePrevidenziale then 0 else importo
  | .n => if f.renditaPerpetua then 0 else importo
  | _ => importo

/-- @fonte tu_imposte_redditi 52 2
a) income is assimilated only if the co-operative is in the register, its
statute states the mutuality principles and they are observed. -/
def cooperativaAmmessa (iscrittaAlbo principiStatuto principiOsservati : Bool) : Bool :=
  iscrittaAlbo && principiStatuto && principiOsservati

/-- @fonte tu_imposte_redditi 52 3
Members of craft co-operatives working autonomously (art. 1 c. 3 L.
142/2001) are taxed under this article, social security unchanged. -/
def socioCooperativaArtigiana (socioCoopArtigianaAutonomo : Bool) : Option Lettera52 :=
  if socioCoopArtigianaAutonomo then some .a else none

/-! ## Art. 53 — Determinazione del reddito di lavoro dipendente -/

/-- A payment by the employer: amount and day paid (day of year;
next-year days > 365). -/
structure Erogazione where
  importo : Euro
  /-- year the payment refers to -/
  annoRiferimento : Anno
  /-- year and day-of-January of payment -/
  annoPagamento : Anno
  giornoGennaio : Nat

/-- @fonte tu_imposte_redditi 53 1
All sums and values received in the period in connection with the
employment, gifts included; those paid by 12 January of the next period
count for the previous one. -/
def percepitoNelPeriodo (anno : Anno) (e : Erogazione) : Bool :=
  (e.annoPagamento = anno && !(e.annoRiferimento + 1 = anno && e.giornoGennaio ≤ 12))
    || (e.annoRiferimento = anno && e.annoPagamento = anno + 1 && e.giornoGennaio ≤ 12)

def redditoLavoroDipendenteLordo (anno : Anno) (es : List Erogazione) : Euro :=
  somma ((es.filter (percepitoNelPeriodo anno)).map (·.importo))

/-- Items excluded from employment income by art. 53 c. 2. -/
inductive Esclusione53
  /-- @fonte tu_imposte_redditi 53 2 a
  Compulsory social contributions (in full) and health-fund contributions to
  registered mutual funds, up to 3,615.20 euro together with art. 10 c. 1 i). -/
  | a_contributi (previdenziali sanitari sanitariArt10i : Euro)
  /-- @fonte tu_imposte_redditi 53 2 b
  Canteen meals; meal vouchers up to 4 euro a day (10 if electronic);
  meal allowances for building sites and remote units up to 5.29 a day. -/
  | b_vitto (mensa : Euro) (buoniPerGiorno : List (Euro × Bool)) (indennitaCantierePerGiorno : List Euro)
  /-- @fonte tu_imposte_redditi 53 2 c
  Collective transport for all or categories of employees. -/
  | c_trasportoCollettivo (valore : Euro)
  /-- @fonte tu_imposte_redditi 53 2 d
  Local, regional, interregional public-transport passes for the employee
  and dependent family, for all or categories. -/
  | d_abbonamenti (importo : Euro) (dipendenteOFamiliareACarico : Bool)
  /-- @fonte tu_imposte_redditi 53 2 e
  Fees of art. 52 c. 1 b) and g) to be reversed. -/
  | e_reversibili (importo : Euro)
  /-- @fonte tu_imposte_redditi 53 2 f
  Use of works and services for the purposes of art. 109 c. 1, for all or
  categories and art. 12 family members. -/
  | f_opereServizi (valore : Euro)
  /-- @fonte tu_imposte_redditi 53 2 g
  Education, childcare, summer camps and scholarships for family members. -/
  | g_istruzione (valore : Euro)
  /-- @fonte tu_imposte_redditi 53 2 h
  Assistance for elderly or non-self-sufficient family members. -/
  | h_assistenza (valore : Euro)
  /-- @fonte tu_imposte_redditi 53 2 i
  Long-term-care and serious-illness insurance for employees and dependent
  family. -/
  | i_ltc (premi : Euro)
  /-- @fonte tu_imposte_redditi 53 2 l
  Shares offered to all employees up to 2,065.83 euro, if not sold or
  bought back within three years (else taxed in the year of sale). -/
  | l_azioni (valore : Euro) (cedutePrimaDiTreAnni : Bool)
  /-- @fonte tu_imposte_redditi 53 2 m
  Sums withheld for art. 10 charges, and employer payments for art. 10
  c. 1 b) medical expenses under agreements, certified by the employer. -/
  | m_oneri (importo : Euro) (attestato : Bool)
  /-- @fonte tu_imposte_redditi 53 2 n
  Croupiers' tips: 25% excluded. -/
  | n_mance (importo : Euro)
  /-- @fonte tu_imposte_redditi 53 2 o
  Pay from waiving pension contributions after the first pension date. -/
  | o_rinunciaAccredito (importo : Euro)

/-- @fonte tu_imposte_redditi 53 2
Amount excluded from income by each item, with the «generalita' o
categorie» condition (`generalita`) where the text requires it. -/
def importoEscluso (generalita : Bool) : Esclusione53 → Euro
  | .a_contributi p s s10 => p + max 0 (min s (361520 - s10))
  | .b_vitto m bs ic =>
      m + somma (bs.map fun (v, el) => min v (if el then 1000 else 400)) + somma (ic.map (min · 529))
  | .c_trasportoCollettivo v => if generalita then v else 0
  | .d_abbonamenti i amm => if generalita && amm then i else 0
  | .e_reversibili i => i
  | .f_opereServizi v => if generalita then v else 0
  | .g_istruzione v => if generalita then v else 0
  | .h_assistenza v => if generalita then v else 0
  | .i_ltc p => if generalita then p else 0
  | .l_azioni v ced => if generalita && !ced then min v 206583 else 0
  | .m_oneri i att => if att then i else 0
  | .n_mance i => pct i 25 100
  | .o_rinunciaAccredito i => i

/-- @fonte tu_imposte_redditi 53 3
The share exclusion of c. 2 l) covers only shares of the employer or of
companies controlling it, controlled by it, or under common control. -/
def azioniAmmesse (emittenteDatore controllante controllata stessaControllante : Bool) : Bool :=
  emittenteDatore || controllante || controllata || stessaControllante

/-- @fonte tu_imposte_redditi 53 4
Fringe benefits at normal value (art. 9); goods/services the employer
trades in, at the average price at that stage, else at cost. Up to 258.23
euro in the period they are excluded, above that they count in full; for
2025–2027 the threshold is 1,000 euro and covers also utility bills, rent
or mortgage interest on the main home; 2,000 euro with children meeting
art. 12 c. 2 (the text says «Il limite di cui al primo periodo», but the
first period sets no limit: see report). Returns the taxable part. -/
def fringeBenefitImponibile (anno : Anno) (valoreBeni rimborsiUtenzeAffittoMutuo : Euro) (conFigli : Bool) : Euro :=
  if 2025 ≤ anno && anno ≤ 2027 then
    let limite : Euro := if conFigli then 200000 else 100000
    let tot := valoreBeni + rimborsiUtenzeAffittoMutuo
    if tot ≤ limite then 0 else tot
  else (if valoreBeni ≤ 25823 then 0 else valoreBeni) + rimborsiUtenzeAffittoMutuo

def valoreBeneDatore (prezzoMedioStadio : Option Euro) (costoDatore : Euro) : Euro :=
  prezzoMedioStadio.getD costoDatore

/-- @fonte tu_imposte_redditi 53 5
For cc. 2 and 4 goods and services may be given through paper or
electronic vouchers with a face value: their value is the face value. -/
def valoreDocumentoLegittimazione (valoreNominale : Euro) : Euro := valoreNominale

/-- Fuel type of a company car (art. 53 c. 6 a)). -/
inductive Alimentazione | ordinaria | elettrica | ibridaPlugIn
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 53 6 a
Cars (art. 54 c. 1 a), c), m) C.d.S.), motorcycles and mopeds for mixed
use: 50% of the cost of 15,000 km at ACI tariffs, net of sums withheld;
10% for battery-electric and 20% for plug-in hybrids; +50% after 31
December of the fifth year from first registration; +5% for accessories not
in the tables and not bought by the worker. -/
def valoreAutoPromiscua (costoKmACI : Euro) (a : Alimentazione) (oltreQuintoAnno accessoriNonValorizzati : Bool)
    (trattenute : Euro) : Euro :=
  let perc : Int := match a with | .ordinaria => 50 | .elettrica => 10 | .ibridaPlugIn => 20
  let v1 := pct (costoKmACI * 15000) perc 100
  let v2 := if oltreQuintoAnno then pct v1 150 100 else v1
  let v3 := if accessoriNonValorizzati then pct v2 105 100 else v2
  max 0 (v3 - trattenute)

/-- @fonte tu_imposte_redditi 53 6 b
Loans: 50% of the difference between interest at the official reference
rate (at each instalment, or at grant for fixed rate) and interest at the
rate applied; not for loans before 1997, short loans to workers in
solidarity/CIG, usury or extortion victims. -/
def valorePrestito (interessiTassoRiferimento interessiApplicati : Euro) (escluso : Bool) : Euro :=
  if escluso then 0 else pct (max 0 (interessiTassoRiferimento - interessiApplicati)) 50 100

/-- @fonte tu_imposte_redditi 53 6 c
Buildings let or lent: rendita + all costs (utilities not paid by the user)
minus what is paid; 30% of that if the employee must live there; for
buildings outside the cadastre, controlled (else market) rent minus what is
paid. -/
def valoreFabbricatoConcesso (renditaPiuSpese corrisposto : Euro) (obbligoDimora : Bool) : Euro :=
  let d := renditaPiuSpese - corrisposto
  if obbligoDimora then pct d 30 100 else d

/-- @fonte tu_imposte_redditi 53 6 d
Free rail travel: average revenue per passenger-km (ministerial decree, by
31 December, effective next period) × 2,600 km, net of sums withheld. -/
def valoreTrasportoFerroviario (introitoMedioKm trattenute : Euro) : Euro :=
  max 0 (introitoMedioKm * 2600 - trattenute)

/-- @fonte tu_imposte_redditi 53 6
For c. 4 the values are fixed by letters a)–d). -/
def valoreFringeComma6 (auto prestito fabbricato treno : Euro) : Euro := auto + prestito + fabbricato + treno

/-- Reimbursement mode for a travel day (art. 53 c. 7). -/
inductive RimborsoTrasferta
  /-- flat allowance; `alloggio`/`vitto` reimbursed or provided -/
  | forfettario (indennita : Euro) (alloggio vitto : Bool)
  /-- itemised reimbursement; other undocumented expenses -/
  | analitico (altreSpese : Euro)

/-- @fonte tu_imposte_redditi 53 7
Out-of-town travel allowances count above 46.48 euro a day (77.47 abroad),
net of travel costs; the limit falls by one third if lodging or meals are
reimbursed or provided, by two thirds if both; with itemised reimbursement,
documented costs and up to 15.49 (25.82 abroad) of other expenses a day are
excluded; in-town allowances count except documented travel costs; taxi,
meals, lodging in Italy count unless paid traceably (save armed forces,
police, fire service from 2025). Returns the taxable part of one day. -/
def trasfertaImponibile (estero : Bool) : RimborsoTrasferta → Euro
  | .forfettario ind all vit =>
      let lim : Euro := if estero then 7747 else 4648
      let lim' := if all && vit then lim / 3 else if all || vit then lim - lim / 3 else lim
      max 0 (ind - lim')
  | .analitico altre => max 0 (altre - (if estero then 2582 else 1549))

/-- @fonte tu_imposte_redditi 53 7
Fifth period: reimbursements of meals, lodging, travel and non-scheduled
public transport (taxi, NCC) incurred in Italy are excluded only if paid
traceably; for the armed forces, police and fire service (from 1 Jan 2025)
the traceability condition does not apply. Expenses abroad are not
affected. -/
def rimborsoTrasfertaEscluso (inItalia tracciabile forzeArmatePoliziaVVF : Bool) : Bool :=
  !inItalia || tracciabile || forzeArmatePoliziaVVF

/-- @fonte tu_imposte_redditi 53 7
Fourth period: «Le indennita' o i rimborsi di spese per le trasferte
nell'ambito del territorio comunale, tranne i rimborsi di spese di viaggio e
trasporto comprovate e documentate, concorrono a formare il reddito.»
Returns the taxable part. -/
def trasfertaComunaleImponibile (indennitaERimborsi rimborsiViaggioDocumentati : Euro) : Euro :=
  max 0 (indennitaERimborsi - rimborsiViaggioDocumentati)

/-- @fonte tu_imposte_redditi 53 8
Allowances for workers in ever-changing places, navigation and flight
allowances, pilots' premiums (artt. 1803, 2161 c.o.m.) and art. 133 DPR
1229/1959 allowances count for 50% (categories may be set by decree). -/
def indennitaTrasfertisti (importo : Euro) : Euro := pct importo 50 100

/-- @fonte tu_imposte_redditi 53 9
Transfer allowances: 50% excluded, up to 1,549.37 euro a year in Italy
(4,648.11 abroad), first year only; documented travel, removal and
lease-termination costs reimbursed are excluded. Returns the taxable part. -/
def indennitaTrasferimentoImponibile (importo : Euro) (estero primoAnno : Bool) : Euro :=
  if !primoAnno then importo else
  importo - min (pct importo 50 100) (if estero then 464811 else 154937)

/-- @fonte tu_imposte_redditi 53 10
Allowances for service abroad count for 50%; for State employees, the base
allowance at 50% and 50% of the increases up to 87/40 of the base (twice
the base for art. 1808 c. 1 b) c.o.m.); only on the part exceeding pay also
due for work in Italy; excludes c. 7. -/
def indennitaEsteroImponibile (base maggiorazioni : Euro) (statale militare1808 : Bool) : Euro :=
  if !statale then pct (base + maggiorazioni) 50 100 else
  let tetto := if militare1808 then 2 * base else base * 87 / 40
  pct base 50 100 + pct (min maggiorazioni tetto) 50 100

/-- @fonte tu_imposte_redditi 53 11
Work abroad, continuous and exclusive, with more than 183 days abroad in
twelve months: income on the conventional pay of the labour-ministry decree;
not for seafarers on ships. -/
def retribuzioneConvenzionaleApplicabile (giorniEstero : Nat) (continuativoEsclusivo marittimo : Bool) : Bool :=
  continuativoEsclusivo && giorniEstero > 183 && !marittimo

/-- @fonte tu_imposte_redditi 53 12
The exempt amounts may be revalued by DPCM when the average consumer price
index for the 12 months to 31 August exceeds by more than 2% that of the
same period of 1998 (survey by 30 September; cost covered by the budget law). -/
def rivalutazioneAmmessa (indiceMedioCorrente indiceMedio1998 : Int) : Bool :=
  100 * indiceMedioCorrente > 102 * indiceMedio1998

/-- @fonte tu_imposte_redditi 53 13
Survivors' pensions received by orphans count only above 1,000 euro. -/
def pensioneOrfani (importo : Euro) : Euro := max 0 (importo - 100000)

/-! ## Art. 54 — Determinazione dei redditi assimilati -/

/-- Special rules of art. 54 c. 1 a)–f). -/
inductive Regola54
  /-- @fonte tu_imposte_redditi 54 1 a
  SSN intramoenia in private studios authorised by the director: 75%. -/
  | a_intramoenia (compensi : Euro)
  /-- @fonte tu_imposte_redditi 54 1 b
  Elective offices: expense reimbursements set by the competent bodies are
  excluded; life annuities taxed for the part not funded by contributions
  already taxed (ratio of taxed contributions to total annuity spending, per
  payer, in 1/10,000). -/
  | b_cariche (indennita rimborsiDeliberati : Euro) (vitalizio : Euro) (quotaTrattenuteTassate4 : Int)
  /-- @fonte tu_imposte_redditi 54 1 c
  Annuities of art. 52 c. 1 l), n): art. 53 does not apply; presumed
  received as per their titles, save proof. -/
  | c_rendite (importoTitolo : Euro)
  /-- @fonte tu_imposte_redditi 54 1 d
  Supplementary pensions (52 c. 1 m)): art. 11 and art. 23 c. 6 D.Lgs.
  252/2005 apply (and PEPP national rules); the taxable amount is an input. -/
  | d_previdenzaComplementare (imponibileD252 : Euro)
  /-- @fonte tu_imposte_redditi 54 1 e
  Socially useful workers of pension age with reddito complessivo (net of
  the main-home deduction) ≤ 9,296.22: income above 3,098.74 only. -/
  | e_lsu (compensi complessivoNetto : Euro) (etaPensionabile : Bool)
  /-- @fonte tu_imposte_redditi 54 1 f
  Horse-racing officials: income above 15,000 euro only. -/
  | f_ippica (compensi : Euro)

/-- @fonte tu_imposte_redditi 54 1
Art. 53 applies to assimilated income save the special rules a)–f).
Returns the taxable amount. -/
def imponibileAssimilato : Regola54 → Euro
  | .a_intramoenia c => pct c 75 100
  | .b_cariche ind rimb vit q => max 0 (ind - rimb) + (vit - applica4 vit q)
  | .c_rendite i => i
  | .d_previdenzaComplementare i => i
  | .e_lsu c tot eta => if eta && tot ≤ 929622 then max 0 (c - 309874) else c
  | .f_ippica c => max 0 (c - 1500000)

end LeanLeggi.Codice.ImposteRedditi.ParteA
