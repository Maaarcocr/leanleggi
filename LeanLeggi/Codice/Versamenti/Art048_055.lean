import LeanLeggi.Codice.Versamenti.Art033_047
/-!
# TU versamenti e riscossione (D.Lgs. 33/2025), artt. 48–55-bis
Ritenute su interessi e redditi di capitale, acconto bancario, esenzioni per
non residenti, assicurazioni vita, direttiva interessi-canoni, titoli
atipici, dividendi, versamento anticipato delle ritenute sui dividendi.

Non-normative commi in this file:

@nonnormativo tu_versamenti 53 8 DM amends annexes A and B to follow EU law
@nonnormativo tu_versamenti 55-bis 12 pure delegation to a DM on implementation and data flows
-/
namespace LeanLeggi.Codice.Versamenti
open LeanLeggi.Codice

/-- Kind of recipient of capital income, deciding whether a withholding is
on account or final (art. 48 c. 5, art. 54 c. 2, art. 55 c. 8). -/
inductive Percipiente
  /-- a) individual entrepreneur, the asset belonging to the business (TU redditi art. 74) -/
  | imprenditoreBeneImpresa
  /-- b) snc, sas and assimilated (art. 5) -/
  | societaPersone
  /-- c) companies and entities of art. 82 c. 1 a)–b), Italian PEs of d) -/
  | societaIres
  /-- exempt from IRES -/
  | esenteIres
  /-- natural person outside business, non-resident, and every other case -/
  | altro
  deriving DecidableEq, Repr

/-- Nature of a withholding. -/
inductive Titolo | acconto | imposta | nessuna
  deriving DecidableEq, Repr

/-! ## Art. 48 — Interessi e redditi di capitale -/

/-- @fonte tu_versamenti 48 1
Issuers of bonds, similar securities and commercial paper withhold «del 26
per cento» on interest and proceeds paid to holders. -/
def ritenutaObbligazioni (interessi : Euro) : Euro := pct interessi 26 100

/-- Excluded relationships of art. 48 c. 2 a)–c). -/
inductive EsclusioneConto
  | a_bancaEstera | b_interbancario | c_contoMefFondoAmmortamento
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 48 2
Poste and banks withhold 26% on interest on accounts and deposits (also
certificates and banks' own savings bonds); not on a) interest paid by
Italian banks to foreign banks or foreign branches, b) interbank and
bank–Poste accounts, c) accounts of the MEF and public-debt funds. -/
def ritenutaConti (interessi : Euro) (esclusione : Option EsclusioneConto) : Euro :=
  if esclusione.isSome then 0 else pct interessi 26 100

/-- @fonte tu_versamenti 48 3
If c. 2 interest is due by non-residents, the art. 33 agents that intervene
in collection withhold. Returns who withholds: `true` = the collecting agent. -/
def ritenutaPerIntermediario (debitoreNonResidente intermediarioArt33 : Bool) : Bool :=
  debitoreNonResidente && intermediarioArt33

/-- @fonte tu_versamenti 48 4
On repo and securities lending proceeds (TU redditi art. 46 c. 1 i, l): 26%
or the lower rate for government and white-list bonds underlying; for i)
also on interest accrued during the contract. `aliquotaSottostante` = the
lower rate where it applies. -/
def ritenutaPronticontro (proventi : Euro) (aliquotaSottostante : Option Int) : Euro :=
  pct proventi (min 26 (aliquotaSottostante.getD 26)) 100

/-- @fonte tu_versamenti 48 5
cc. 1–4 withholdings are on account for a) entrepreneurs (business assets),
b) partnerships, c) IRES companies and PEs; for c. 4, on account if the
underlying proceeds would not bear final withholding; final for IRES-exempt
and every other case; no withholding on cc. 3–4 proceeds paid to b) and c).
Second period: the c. 4 withholding is on account «qualora i proventi
derivanti dai titoli sottostanti non sarebbero assoggettabili a ritenuta a
titolo di imposta» towards the persons to whom the proceeds are imputable
(`comma4SottostanteNonAImposta`). -/
def titoloRitenutaInteressi (p : Percipiente) (proventiComma3o4 : Bool)
    (comma4SottostanteNonAImposta : Bool := false) : Titolo :=
  match p with
  | .societaPersone | .societaIres => if proventiComma3o4 then .nessuna else .acconto
  | .imprenditoreBeneImpresa => .acconto
  | .esenteIres => .imposta
  | .altro => if proventiComma3o4 && comma4SottostanteNonAImposta then .acconto else .imposta

/-- @fonte tu_versamenti 48 6
Other capital income paid by art. 33 agents: 26% on account; final for
non-residents (not PEs), even on business proceeds; also on loans to
foreign PEs of resident firms (final if income of non-residents). -/
def ritenutaAltriRedditiCapitale (importo : Euro) (altraRitenutaOSostitutiva nonResidente : Bool) : Euro × Titolo :=
  if altraRitenutaOSostitutiva then (0, .nessuna)
  else (pct importo 26 100, if nonResidente then .imposta else .acconto)

/-- Lenders of art. 48 c. 7. -/
inductive Finanziatore
  | entiCreditiziUE | entiDirettiva2013_36 | assicurazioniUE | investitoreIstituzionaleVigilato | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 48 7
No c. 6 withholding on medium-long term loans to businesses by EU credit
institutions, entities of dir. 2013/36/EU art. 2(5)(4)–(23), EU insurers or
supervised foreign institutional investors (art. 67 c. 1 b). -/
def esenteFinanziamentoMLT (f : Finanziatore) (medioLungoTermineAImprese : Bool) : Bool :=
  medioLungoTermineAImprese && f != .altro

/-- @fonte tu_versamenti 48 8
The c. 1 withholding also applies to the difference between the sum paid
at maturity and the issue price. -/
def ritenutaScarto (rimborso prezzoEmissione : Euro) : Euro :=
  ritenutaObbligazioni (max 0 (rimborso - prezzoEmissione))

/-- @fonte tu_versamenti 48 9
Managers of art. 46 c. 1 e) withhold finally on capital income paid to
natural persons at the c. 1 rate (26%). -/
def ritenutaGestori (reddito : Euro) (personaFisica : Bool) : Euro :=
  if personaFisica then pct reddito 26 100 else 0

/-! ## Art. 49 — Acconto sulle ritenute bancarie -/

/-- @fonte tu_versamenti 49 1
Banks pay yearly, on account of the art. 32 c. 1 b) payments, «nove decimi
delle ritenute complessivamente versate per il periodo di imposta
precedente» (but see c. 5). -/
def accontoBancheNoveDecimi (ritenutePeriodoPrecedente : Euro) : Euro := ritenutePeriodoPrecedente * 9 / 10

/-- @fonte tu_versamenti 49 5
«Il versamento in acconto e' fissato al 50 per cento per ciascuna delle due
scadenze», i.e. 100% in total: inconsistent with the nine tenths of c. 1. -/
def rataAccontoBanche (ritenutePeriodoPrecedente : Euro) : Euro := pct ritenutePeriodoPrecedente 50 100

/-- @fonte tu_versamenti 49 2
Paid in equal parts by 16 June and 16 October, brought forward to the
previous working day if the banks are closed. -/
def scadenzeAccontoBanche (anno : Nat) : Data × Data := (⟨anno, 6, 16⟩, ⟨anno, 10, 16⟩)

def anticipaAlLavorativoPrecedente (lavorativo : Giorno → Bool) (d : Giorno) : Giorno :=
  let rec go : Nat → Giorno → Giorno
    | 0, g => g
    | n + 1, g => if lavorativo g then g else go n (g - 1)
  go 10 d

/-- @fonte tu_versamenti 49 3
Any excess over the withholdings actually made in the period is refunded
under art. 77 with art. 83 interest. -/
def eccedenzaAccontoBanche (versato ritenuteOperate : Euro) : Euro := max 0 (versato - ritenuteOperate)

/-- @fonte tu_versamenti 49 4
Late, omitted or short payment: TU sanzioni art. 10 c. 2 applies (penalties
of art. 38). Returns the shortfall to which it applies. -/
def carenzaAccontoBanche (dovuto versatoInTempo : Euro) : Euro := max 0 (dovuto - versatoInTempo)

/-- @fonte tu_versamenti 49 6
From 29 November 2004 cc. 1–5 apply also to Poste and, for postal savings
books, to Cassa depositi e prestiti. -/
def soggettoAccontoBanche (bancaOPosteOCdp : Bool) : Bool := bancaOPosteOCdp

/-! ## Art. 50 — Esenzione per non residenti -/

/-- Capital income relationships of TU redditi art. 46 c. 1 relevant here. -/
inductive Rapporto46
  | a_depositoConto | a_prestitoDenaro | a_altro | c | d | i | l | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 50 1
Capital income from art. 46 c. 1 a) (not deposits and accounts, not loans),
c), d), i), l) is not taxed if received by white-list residents abroad (art.
67 c. 1). -/
def esenteNonResidente (r : Rapporto46) (residenteArt67 : Bool) : Bool :=
  residenteArt67 && match r with
  | .a_altro | .c | .d | .i | .l => true
  | _ => false

/-- @fonte tu_versamenti 50 2
The requirements are proved by the documentation of art. 68 c. 2. -/
def esenzioneDocumentata (requisiti documentazioneArt68 : Bool) : Bool := requisiti && documentazioneArt68

/-- @fonte tu_versamenti 50 3
For i) and l) contracts on shares, the exemption does not cover the share of
the proceeds equal to dividends paid during the contract. Returns the
exempt part. -/
def quotaEsenteRepoAzioni (provento utiliPagatiNelContratto : Euro) (suAzioni : Bool) : Euro :=
  if suAzioni then max 0 (provento - utiliPagatiNelContratto) else provento

/-! ## Art. 51 — Assicurazioni vita e capitalizzazione -/

/-- @fonte tu_versamenti 51 1
On art. 46 c. 1 m) income the insurer applies a substitute tax at the rate of
TU redditi art. 307 (parameter). -/
def sostitutivaVita (reddito : Euro) (aliquotaArt307 : Int) : Euro := pct reddito aliquotaArt307 100

/-- @fonte tu_versamenti 51 2
On art. 46 c. 1 n) income the art. 33 agents apply the same art. 307 rate. -/
def sostitutivaCapitalizzazione (reddito : Euro) (aliquotaArt307 : Int) : Euro := pct reddito aliquotaArt307 100

/-- Who applies the art. 51 c. 3 tax. -/
inductive ApplicaSostitutiva | impresaEsteraLPS | rappresentanteFiscale | intermediarioArt33 | percipienteInDichiarazione
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 51 3
On cc. 1–2 income due by non-residents to residents: 26% substitute tax,
applied by the foreign insurer under free provision of services or its
jointly liable tax representative; failing that, by the art. 33 collecting
agent; if received abroad directly, TU redditi art. 20 applies. -/
def sostitutivaEstera (reddito : Euro) : Euro := pct reddito 26 100

def chiApplica (impresaApplica rappresentante intermediario : Bool) : ApplicaSostitutiva :=
  if impresaApplica then .impresaEsteraLPS
  else if rappresentante then .rappresentanteFiscale
  else if intermediario then .intermediarioArt33 else .percipienteInDichiarazione

/-- @fonte tu_versamenti 51 4
m) income is computed net of the share referable to government and
white-list bonds (share set by DM). -/
def redditoVitaNetto (reddito quotaTitoliPubblici : Euro) : Euro := reddito - quotaTitoliPubblici

/-! ## Art. 52 — Imposta sulle riserve matematiche -/

/-- @fonte tu_versamenti 52 2
The rate of c. 1 rises to 0.50% from the period after the one in progress at
31 December 2022. Rate in hundredths of percent. -/
def aliquotaRiserveCentesimi (annoPeriodo : Nat) : Int := if annoPeriodo > 2022 then 50 else 20

/-- Cap on credit + tax as a share of reserves, in hundredths of percent:
2.50% in 2013, minus 0.1 point a year to 2024, then 1.25% from 2025. -/
def tettoCreditoCentesimi (anno : Nat) : Int :=
  if anno < 2013 then 10000 else if anno ≤ 2024 then 250 - 10 * ((anno : Int) - 2013) else 125

/-- @fonte tu_versamenti 52 1
Insurers pay a tax of 0.20% (0.50% from c. 2) of life reserves, excluding
death, disability, long-term-care, pension-fund and D.Lgs. 252/2005 art. 13
c. 1 b) contracts; it is a credit against art. 51 and l. 482/1985 taxes; if
the year's taxes are below the tax paid five years earlier, the difference
may be offset beyond the art. 3 c. 10 limit or transferred within the group;
if credit not yet used plus the tax exceeds the cap percent of reserves, the
tax is reduced accordingly. Returns the tax due for the year. -/
def impostaRiserve (anno : Nat) (riserveImponibili riserveTotali creditoResiduo : Euro) : Euro :=
  let lorda := pct riserveImponibili (aliquotaRiserveCentesimi anno) 10000
  let tetto := pct riserveTotali (tettoCreditoCentesimi anno) 10000
  max 0 (min lorda (tetto - creditoResiduo))

def eccedenzaCompensabileRiserve (impostaQuintoAnnoPrecedente sostitutiveERitenuteAnno : Euro) : Euro :=
  max 0 (impostaQuintoAnnoPrecedente - sostitutiveERitenuteAnno)

theorem art52_tetto_2024 : tettoCreditoCentesimi 2024 = 140 := by decide

/-- @fonte tu_versamenti 52 3
Assessment, collection, penalties and litigation follow income-tax rules. -/
def regimeProceduraleRiserve : String := "imposte sui redditi"

/-- @fonte tu_versamenti 52 4
From the period in progress at 1 January 2004, insurers under free provision
of services pay too, but only on reserves for contracts with Italian
residents; directly or via a jointly liable tax representative. -/
def riserveImponibiliLPS (riservePerContraentiResidenti : Euro) : Euro := riservePerContraentiResidenti

/-- @fonte tu_versamenti 52 5
cc. 1 and 3 also apply to the art. 51 c. 3 third-period agents, on the value
of those contracts; policyholders must fund it; those who do not are
reported and the tax is put on the roll (art. 93). -/
def iscrizioneRuoloContraente (provvistaFornita : Bool) : Bool := !provvistaFornita

/-! ## Art. 53 — Direttiva interessi e canoni -/

/-- Holding facts for art. 53 c. 2. -/
structure Partecipazioni where
  /-- payer → payee voting rights, percent -/
  pagatoreInBeneficiario : Nat
  /-- payee → payer -/
  beneficiarioInPagatore : Nat
  /-- a third qualifying EU company holds both -/
  terzaInEntrambe : Option (Nat × Nat)
  /-- months held without interruption -/
  mesiDetenzione : Nat
  /-- votes counted are those in the ordinary assembly (c.c. 2364, 2364-bis, 2479-bis) -/
  dirittiAssembleaOrdinaria : Bool

/-- @fonte tu_versamenti 53 2
Exemption if a) payer holds ≥ 25% of votes in payee, or b) payee ≥ 25% in
payer, or c) a qualifying third company ≥ 25% in both; d) votes in the
ordinary assembly; e) held for at least one year. -/
def requisitiPartecipazione (p : Partecipazioni) : Bool :=
  (p.pagatoreInBeneficiario ≥ 25 || p.beneficiarioInPagatore ≥ 25 ||
    (match p.terzaInEntrambe with | some (x, y) => x ≥ 25 && y ≥ 25 | none => false)) &&
  p.dirittiAssembleaOrdinaria && p.mesiDetenzione ≥ 12

/-- Payment categories of art. 53 c. 3. -/
inductive Pagamento53
  | canoneDirittoAutore | canoneBrevetti | canoneAttrezzature   -- a) 1–3
  | interesse                                                   -- b)
  | utili46c1g | remunerazioneStrumentiPartecipativi | rinunciaPerUtili | senzaRestituzioneOltre50anni  -- c) 1–4
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 53 3
Royalties a) and interest b) qualify; c) profit-participating returns,
art. 46 c. 2 a) and 118 c. 15 a) remunerations, credits convertible into
profit participation and credits without repayment or repayable after more
than fifty years are not interest. -/
def pagamentoQualificato : Pagamento53 → Bool
  | .canoneDirittoAutore | .canoneBrevetti | .canoneAttrezzature | .interesse => true
  | _ => false

/-- Requirements of art. 53 c. 4 on the beneficiary. -/
structure Beneficiario53 where
  formaAllegatoA : Bool
  residenteUE : Bool
  residenteExtraUEperConvenzione : Bool
  soggettoImpostaAllegatoB : Bool
  pagamentiTassatiAllegatoB : Bool
  /-- final beneficiary, not agent or nominee; for a PE: effectively connected
  and taxed there -/
  beneficiarioEffettivo : Bool

/-- @fonte tu_versamenti 53 4
a) annex-A form, EU resident not treaty-resident outside the EU, subject to
an annex-B tax without exemption; b) payments taxed under annex B;
c) beneficial owner. -/
def requisitiBeneficiario (b : Beneficiario53) : Bool :=
  b.formaAllegatoA && b.residenteUE && !b.residenteExtraUEperConvenzione &&
    b.soggettoImpostaAllegatoB && b.pagamentiTassatiAllegatoB && b.beneficiarioEffettivo

/-- @fonte tu_versamenti 53 1
Interest and royalties paid by a) Italian-resident annex-A companies subject
to IRES without exemption, or b) Italian PEs of qualifying EU companies
(connected payments), to qualifying EU companies or their EU PEs «sono
esentati da ogni imposta». -/
def esenzioneInteressiCanoni (pagatoreQualificato : Bool) (b : Beneficiario53) (p : Partecipazioni) (k : Pagamento53) : Bool :=
  pagatoreQualificato && requisitiBeneficiario b && requisitiPartecipazione p && pagamentoQualificato k

/-- @fonte tu_versamenti 53 5
Between associated parties, the exemption applies only up to the normal
value (TU redditi art. 119 c. 4). Returns the exempt amount. -/
def importoEsente (importo valoreNormale : Euro) (associati : Bool) : Euro :=
  if associati then min importo valoreNormale else importo

/-- @fonte tu_versamenti 53 6
A residence certificate from the foreign authority (and of the PE) plus the
beneficiary's declaration on cc. 2 and 4 must be given by the payment date;
it is effective for one year from issue. Days as counts. -/
def documentazioneEfficace (rilascio consegna pagamento : Giorno) : Bool :=
  consegna ≤ pagamento && pagamento < rilascio + 365

/-- @fonte tu_versamenti 53 7
The documentation is kept until the assessment terms for the period of
payment expire, and in any case until assessments are settled. -/
def obbligoConservazione (terminiAccertamentoDecorsi accertamentiDefiniti : Bool) : Bool :=
  !terminiAccertamentoDecorsi || !accertamentiDefiniti

/-- @fonte tu_versamenti 53 9
«In difetto dei requisiti indicati nel comma 4, lettera c)» (beneficial
ownership), art. 33 agents withhold 5% on interest paid to non-residents «a
condizione che gli interessi siano destinati a finanziare il pagamento di
interessi … su prestiti obbligazionari emessi dai percettori: a) negoziati»
on EU/EEA white-list regulated markets «; b) garantiti» by the payer, its
controlling parent or a sister company. The two letters describe the same
bonds and are cumulative. «L'atto di garanzia e' in ogni caso soggetto a
imposta di registro con aliquota dello 0,25 per cento.»
Returns (withholding, registration tax on the guarantee); `none` when the
regime does not apply (ordinary withholding rules govern). -/
def ritenutaEurobond (interessi valoreGaranzia : Euro)
    (mancaBeneficiarioEffettivo destinatiAInteressiObbligazionari quotati garantiti : Bool) :
    Option (Euro × Euro) :=
  if mancaBeneficiarioEffettivo && destinatiAInteressiObbligazionari && quotati && garantiti then
    some (pct interessi 5 100, pct valoreGaranzia 25 10000)
  else none

/-! ## Art. 54 — Titoli atipici -/

/-- @fonte tu_versamenti 54 1
Issuers of mass securities other than shares, bonds and fund units withhold
26% on all proceeds, including the excess of the redemption (or goods
value) over the issue price; also on buy-back or dealing, net of earlier
withholding. -/
def ritenutaAtipici (proventi giaOperata : Euro) : Euro := max 0 (pct proventi 26 100 - giaOperata)

/-- @fonte tu_versamenti 54 2
On account for a) entrepreneurs (business assets), b) partnerships, c) IRES
companies and PEs; final for IRES-exempt and all other cases. -/
def titoloRitenutaAtipici (p : Percipiente) : Titolo :=
  match p with
  | .imprenditoreBeneImpresa | .societaPersone | .societaIres => .acconto
  | _ => .imposta

/-- @fonte tu_versamenti 54 3
Paid by the 16th of the month after the withholding. -/
def scadenzaAtipici (anno mese : Nat) : Data :=
  let (a, m) := meseSuccessivo anno mese
  ⟨a, m, 16⟩

/-- @fonte tu_versamenti 54 4
Continuous-issue securities: by 31 March each year, an advance of 9% on the
increase of total value at 31 December (excluding that year's issues) over
the base of the previous payment (less redemptions, plus last year's issues
at issue price); a decrease reduces next year's payment; on redemption the
taxable difference is net of the share of advances, with refund of excess.
Returns (advance, decrease carried). -/
def anticipazioneAtipici (valore31dic baseRettificata decrementoPrecedente : Euro) : Euro × Euro :=
  let diff := valore31dic - baseRettificata - decrementoPrecedente
  if diff ≥ 0 then (pct diff 9 100, 0) else (0, -diff)

/-- @fonte tu_versamenti 54 5
The parties of c. 4 must file the DPR 322/1998 art. 4 return «anche se non vi
e' stata corresponsione di proventi». -/
def obbligoDichiarazioneAtipici (emissioneContinuativa : Bool) : Bool := emissioneContinuativa

/-- @fonte tu_versamenti 54 6
For securities issued by non-residents and placed in Italy, the resident
intermediaries withhold, pay and file; no withholding for partnerships, IRES
companies and PEs; they also make the c. 4 annual payment on securities
placed in Italy. -/
def ritenutaAtipiciEsteri (p : Percipiente) (proventi : Euro) : Euro :=
  match p with
  | .societaPersone | .societaIres => 0
  | _ => pct proventi 26 100

/-- @fonte tu_versamenti 54 7
The securities «devono recare l'indicazione del prezzo di emissione». -/
def titoloRegolare (indicaPrezzoEmissione : Bool) : Bool := indicaPrezzoEmissione

/-- @fonte tu_versamenti 54 8
Daily entries in a numbered register (TU adempimenti art. 29 cc. 1–4) of
issues, redemptions, buy-backs, dealings and distributions. Returns whether
the register is up to date given the last entry day and today. -/
def registroAggiornato (ultimaAnnotazione oggi : Giorno) (operazioniOggi : Bool) : Bool :=
  !operazioniOggi || ultimaAnnotazione ≥ oggi

/-- @fonte tu_versamenti 54 9
TU adempimenti and TU sanzioni artt. 77 and 81 apply to withholdings,
payments, returns and the register. -/
def articoliSanzioniAtipici : List Nat := [77, 81]

/-- @fonte tu_versamenti 54 10
Art. 48 c. 6 does not apply to proceeds of these securities. -/
def applicaArt48c6 (titoloAtipico : Bool) : Bool := !titoloAtipico

/-- @fonte tu_versamenti 54 11
For bills accepted by banks (TU registro all. 3 tariff part I art. 5 c. 4)
the regime of DL 546/1981 art. 1 third paragraph stays. -/
def regimeCambialiBancarie (accettataDaBanca : Bool) : Option String :=
  if accettataDaBanca then some "DL 546/1981 art. 1 terzo comma" else none

/-- @fonte tu_versamenti 54 12
The placement agent in Italy also fulfils cc. 5, 7, 8, 9 on securities
placed and operations in Italy. -/
def adempimentiCollocatore : List Nat := [5, 7, 8, 9]

/-! ## Art. 55 — Dividendi -/

/-- @fonte tu_versamenti 55 1
Companies of art. 82 c. 1 a)–b) withhold 26% final on profits paid to
resident natural persons (qualified and non-qualified holdings, art. 46 c. 2
a) instruments, art. 118 c. 15 b) participation contracts) not related to a
business; also entrepreneurs and partnerships on participation contracts.
Returns the withholding. -/
def ritenutaDividendi (utili : Euro) (relativoImpresa : Bool) : Euro :=
  if relativoImpresa then 0 else pct utili 26 100

/-- @fonte tu_versamenti 55 2
In the art. 49 cc. 5, 7 cases (TU redditi), the withholding applies to the
whole sum if the payee does not report the tax basis of the holding. -/
def baseRitenutaRecesso (somme costoFiscale : Euro) (costoComunicato : Bool) : Euro :=
  if costoComunicato then max 0 (somme - costoFiscale) else somme

/-- @fonte tu_versamenti 55 3
For profits in kind, the shareholder must pay the company the withholding,
computed on the normal value set by the company at the art. 118 c. 2 a) date. -/
def ritenutaUtiliInNatura (valoreNormale : Euro) : Euro := pct valoreNormale 26 100

/-- Non-resident recipient types for art. 55 cc. 4–5. -/
inductive NonResidente55
  | societaUEseeWhiteList        -- c. 5: 1.20%
  | fondoPensioneUEseeOPEPP       -- c. 4: 20%
  | oicrUEseeVigilato             -- c. 4: exempt
  | azionistaRisparmio
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 55 4
Non-residents: 26% final; 20% for EU/EEA white-list pension funds and PEPP
foreign sub-accounts; none for EU/EEA UCITS and supervised AIFs. Others
(not savings shareholders, pension funds, PEPP, c. 5 companies) may claim a
refund of foreign tax up to eleven twenty-sixths of the withholding. Returns
(withholding in basis points, max refund). -/
def ritenutaDividendiNonResidenti (n : NonResidente55) (utili impostaEsteraDefinitiva : Euro) : Euro × Euro :=
  match n with
  | .societaUEseeWhiteList => (pct utili 120 10000, 0)
  | .fondoPensioneUEseeOPEPP => (pct utili 20 100, 0)
  | .oicrUEseeVigilato => (0, 0)
  | .azionistaRisparmio => (pct utili 26 100, 0)
  | .altro =>
    let r := pct utili 26 100
    (r, min impostaEsteraDefinitiva (r * 11 / 26))

/-- @fonte tu_versamenti 55 5
EU/EEA white-list companies subject to corporate tax: 1.20% final. -/
theorem art55c5 : (ritenutaDividendiNonResidenti .societaUEseeWhiteList (euro 1000) 0).1 = 1200 := by decide

/-- @fonte tu_versamenti 55 6
Remunerations from non-resident issuers on holdings and art. 46 c. 2 a)
second-period instruments paid to resident natural persons: 26% final by
the collecting art. 33 agent; on account and on the whole amount if the
issuer is in a privileged-tax state (art. 162 c. 1) unless the c. 2 b)
condition is proved (second period); «La disposizione del primo periodo non
si applica» to holdings and instruments issued by listed companies (third
period: no final withholding here, the second period is unaffected); on the
whole amount for contracts with non-resident associanti not meeting art. 46
c. 2 a). -/
def ritenutaDividendiEsteri (remunerazione : Euro) (paradisoFiscale dimostrazione162 quotato : Bool) : Euro × Titolo :=
  if paradisoFiscale && !dimostrazione162 then (pct remunerazione 26 100, .acconto)
  else if quotato then (0, .nessuna)
  else (pct remunerazione 26 100, .imposta)

/-- @fonte tu_versamenti 55 7
c. 6 withholdings are made net of foreign withholding; c. 3 applies to
profits in kind. -/
def ritenutaNettaEstero (ritenuta ritenutaEstera : Euro) : Euro := max 0 (ritenuta - ritenutaEstera)

/-- @fonte tu_versamenti 55 8
No withholding under cc. 1 and 6 first period if the person declares the
profits relate to a business; 26% final for IRES-exempt entities. -/
def ritenutaDividendiDichiarazione (utili : Euro) (dichiaraImpresa esenteIres : Bool) : Euro :=
  if esenteIres then pct utili 26 100 else if dichiaraImpresa then 0 else pct utili 26 100

/-- @fonte tu_versamenti 55 9
For profits to residents subject to final withholding or managed-savings
tax, l. 1745/1962 artt. 5, 7, 8, 9 and 11 third paragraph do not apply. -/
def applicaL1745 (ritenutaImpostaOSostitutivaGestione : Bool) : Bool := !ritenutaImpostaOSostitutivaGestione

/-! ## Art. 55-bis — Versamento anticipato delle ritenute sui dividendi -/

/-- @fonte tu_versamenti 55-bis 2
Applies to resident art. 82 c. 1 a) parents preparing consolidated accounts
with consolidated revenues «superiori a 20 miliardi di euro» operating in
oil, gas, other energy products or electricity. -/
def soggettoVersamentoAnticipato (residenteSocietaControllante revenueEnergia : Bool) (ricaviConsolidati : Euro) : Bool :=
  residenteSocietaControllante && revenueEnergia && ricaviConsolidati > euro 20000000000

/-- @fonte tu_versamenti 55-bis 3
Revenues counted: from activities actually carried on in the group, net of
intra-group eliminations. -/
def ricaviRilevanti (ricaviAttivita infragruppo : Euro) : Euro := ricaviAttivita - infragruppo

/-- @fonte tu_versamenti 55-bis 1
From the period after 2025, qualifying companies pay in advance the art. 55
and 57 taxes on profits resolved the year before payment; for the first
year only for profits resolved before 27 August 2026 and payable after 31
December 2026.
@parziale the text does not say in which year's 30 November instalment a resolution falls; read as the year of resolution -/
def utileSoggettoAnticipo (annoDelibera annoCorresponsione annoVersamento : Nat)
    (delibera corresponsione : Data) : Bool :=
  if annoVersamento == 2026 then
    Data.leq delibera ⟨2026, 8, 26⟩ && !(Data.leq corresponsione ⟨2026, 12, 31⟩)
  else annoVersamento ≥ 2026 && annoDelibera + 1 == annoCorresponsione && annoDelibera == annoVersamento

/-- @fonte tu_versamenti 55-bis 4
The advance is «pari al 39 per cento» of the art. 55 and 57 taxes that would
be due if the profits were paid that year. -/
def importoAnticipo (ritenuteIpotetiche : Euro) : Euro := pct ritenuteIpotetiche 39 100

/-- @fonte tu_versamenti 55-bis 5
Later changes of the payment date do not affect the duty; on revocation the
advance for profits no longer distributed is a credit offsettable without
annual limits, or refunded on request. -/
def creditoDaRevoca (anticipo utiliDeliberati utiliRevocati : Euro) : Euro :=
  if utiliDeliberati ≤ 0 then 0 else anticipo * utiliRevocati / utiliDeliberati

/-- @fonte tu_versamenti 55-bis 6
Paid «entro il 30 novembre di ogni anno» via art. 3, with no offset. -/
def scadenzaAnticipo (anno : Nat) : Data := ⟨anno, 11, 30⟩

def compensazioneAmmessaAnticipo : Bool := false

/-- @fonte tu_versamenti 55-bis 7
A tax credit equal to the advance, usable from actual payment of the profits
against art. 55 and 57 taxes on that distribution; for art. 57 the company
passes the share to the intermediaries. Returns (tax still to pay, credit
left). -/
def scomputoCredito (credito ritenuteEffettive : Euro) : Euro × Euro :=
  (max 0 (ritenuteEffettive - credito), max 0 (credito - ritenuteEffettive))

/-- @fonte tu_versamenti 55-bis 8
The credit is not income for income taxes nor IRAP, and is ignored for the
ratios of TU redditi artt. 72 and 118 c. 10. -/
def creditoRilevanteRedditoIrap (_credito : Euro) : Euro := 0

/-- @fonte tu_versamenti 55-bis 9
The advance does not change the taxes; at payment the part exceeding the
credit is paid on ordinary terms. -/
def saldoAllaCorresponsione (ritenuteEffettive credito : Euro) : Euro := (scomputoCredito credito ritenuteEffettive).1

/-- @fonte tu_versamenti 55-bis 10
Any credit left after the set-off is immediately offsettable without annual
limits, or refunded on request. -/
def residuoCreditoAnticipo (credito ritenuteEffettive : Euro) : Euro := (scomputoCredito credito ritenuteEffettive).2

/-- @fonte tu_versamenti 55-bis 11
The advance is irrelevant for income taxes and IRAP: not deductible, no
income attributed to shareholders. Returns the deductible amount. -/
def anticipoDeducibile (_anticipo : Euro) : Euro := 0

end LeanLeggi.Codice.Versamenti
