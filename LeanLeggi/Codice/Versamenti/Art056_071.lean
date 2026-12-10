import LeanLeggi.Codice.Versamenti.Art048_055
/-!
# TU versamenti e riscossione (D.Lgs. 33/2025), artt. 56–71
Madre-figlia, imposta sostitutiva Monte Titoli, OICR italiani ed esteri,
fondi immobiliari esteri, esenzioni su obbligazioni, imposta sostitutiva sui
titoli pubblici e «grandi emittenti», conto unico, non residenti.

Non-normative commi in this file:

@nonnormativo tu_versamenti 57 9 DM may set simplified procedures and uniform forms
@nonnormativo tu_versamenti 62 3 generic repeal of incompatible provisions
@nonnormativo tu_versamenti 70 3 DM may set special procedures for non-resident intermediaries
@nonnormativo tu_versamenti 71 5 the art. 71 c. 4 decrees set how non-resident holders of bank bonds are detected
@nonnormativo tu_versamenti 71 6 the decrees of c. 4 may be amended by later decrees
-/
namespace LeanLeggi.Codice.Versamenti
open LeanLeggi.Codice

/-! ## Art. 56 — Direttiva madre-figlia -/

/-- @fonte tu_versamenti 56 3
The minimum holding of c. 1 «e' ridotta al 15 per cento» for profits from 1
January 2007 and «al 10 per cento» from 1 January 2009. -/
def sogliaMadreFiglia (distribuzione : Data) : Nat :=
  if Data.leq ⟨2009, 1, 1⟩ distribuzione then 10
  else if Data.leq ⟨2007, 1, 1⟩ distribuzione then 15 else 20

/-- Requirements of art. 56 c. 1 a)–d). -/
structure MadreUE where
  partecipazioneDiretta : Nat
  formaAllegatoI : Bool
  residenteUE : Bool
  residenteExtraUEperConvenzione : Bool
  soggettaImpostaDirettivaSenzaEsoneri : Bool
  mesiDetenzione : Nat

/-- @fonte tu_versamenti 56 1
EU parent companies with a direct holding of at least the threshold have a
right, on request, to a refund of the art. 55 cc. 4–5 withholding if a)
annex I form, b) EU resident and not treaty-resident outside, c) subject to
a listed tax without exemptions, d) held for at least one year. -/
def requisitiMadreFiglia (m : MadreUE) (distribuzione : Data) : Bool :=
  m.partecipazioneDiretta ≥ sogliaMadreFiglia distribuzione && m.formaAllegatoI && m.residenteUE &&
    !m.residenteExtraUEperConvenzione && m.soggettaImpostaDirettivaSenzaEsoneri && m.mesiDetenzione ≥ 12

/-- @fonte tu_versamenti 56 2
Also for TU redditi art. 98 c. 5 remunerations, in the measure not
deductible for the payer. Returns the refundable withholding. -/
def rimborsoRemunerazioni98c5 (ritenuta remunerazione quotaIndeducibile : Euro) (requisiti : Bool) : Euro :=
  if requisiti && remunerazione > 0 then ritenuta * quotaIndeducibile / remunerazione else 0

/-- @fonte tu_versamenti 56 4
Proof: certificate by the foreign tax authority for a)–c) and the company's
declaration for d). -/
def documentazioneMadreFiglia (certificatoAutoritaEstera dichiarazioneDetenzione : Bool) : Bool :=
  certificatoAutoritaEstera && dichiarazioneDetenzione

/-- @fonte tu_versamenti 56 5
On request, the art. 33 agents may not apply the withholding; documents
acquired by the payment date and kept until assessments are time-barred or
settled. -/
def nonApplicazioneRitenuta (requisiti richiesta : Bool) (acquisizione pagamento : Giorno) : Bool :=
  requisiti && richiesta && acquisizione ≤ pagamento

/-- @fonte tu_versamenti 56 6
Directive 2015/121 (anti-abuse) is implemented through statuto del
contribuente art. 10-bis: abusive arrangements lose the benefit. -/
def beneficioMadreFiglia (requisiti abusoArt10bis : Bool) : Bool := requisiti && !abusoArt10bis

/-! ## Art. 57 — Imposta sostitutiva sugli utili in Monte Titoli -/

/-- @fonte tu_versamenti 57 1
On profits from shares in Monte Titoli central deposit, a substitute tax
applies in place of the art. 55 cc. 1, 4, 5 withholding, with the same
rates and conditions. -/
def sostitutivaMonteTitoli (ritenutaArt55 : Euro) : Euro := ritenutaArt55

/-- @fonte tu_versamenti 57 2
Applied by the depositaries participating in Monte Titoli (CONSOB rules)
and by non-resident participants of linked foreign systems. -/
def applicaSostitutiva57 (aderenteMonteTitoli aderenteSistemaEsteroCollegato : Bool) : Bool :=
  aderenteMonteTitoli || aderenteSistemaEsteroCollegato

/-- @fonte tu_versamenti 57 3
They credit the tax to the art. 64 conto unico with value date of actual
payment and debit it to payees at payment; art. 65 applies. Returns the
pair (credit to conto unico, debit to payee), equal. -/
def movimentoContoUnico57 (imposta : Euro) : Euro × Euro := (imposta, imposta)

/-- @fonte tu_versamenti 57 4
Treaty rate: the depositary acquires a) the beneficial owner's declaration
and b) the residence certificate of its tax authority; the certificate is
effective «fino al 31 marzo dell'anno successivo a quello di presentazione». -/
def aliquotaConvenzionale (aliquotaInterna aliquotaTrattato : Int) (dichiarazione attestazione : Bool)
    (annoPresentazione : Nat) (oggi : Data) : Int :=
  if dichiarazione && attestazione && Data.leq oggi ⟨annoPresentazione + 1, 3, 31⟩ then
    min aliquotaInterna aliquotaTrattato
  else aliquotaInterna

/-- @fonte tu_versamenti 57 5
With the treaty rate no eleven-twenty-sixths refund (art. 55 c. 4); no tax on
profits of exempt international bodies. -/
def rimborsoUndiciVentiseiesimi (convenzioneApplicata : Bool) (rimborso : Euro) : Euro :=
  if convenzioneApplicata then 0 else rimborso

def sostitutivaEntiInternazionali (enteInternazionaleEsente : Bool) (imposta : Euro) : Euro :=
  if enteInternazionaleEsente then 0 else imposta

/-- @fonte tu_versamenti 57 6
Under art. 56 c. 1 conditions, no tax if the depositary acquires a) proof of
those conditions and b) a foreign certificate of «requisiti di cui
all'articolo 55, comma 1» (sic: art. 55 c. 1 concerns resident individuals;
art. 56 c. 1 is meant). -/
def esenzioneMadreFigliaMonteTitoli (condizioni56 documentazione certificazioneEstera : Bool) : Bool :=
  condizioni56 && documentazione && certificazioneEstera

/-- What the foreign certificate of art. 57 c. 6 b) must attest, read
literally: «i requisiti di cui all'articolo 55, comma 1», i.e. a natural
person resident in Italy (art. 55 c. 1 «persone fisiche residenti»). -/
def requisitiArt55c1 (personaFisica residenteItalia : Bool) : Bool := personaFisica && residenteItalia

/-- @fonte tu_versamenti 57 7
Documents of cc. 4 and 6 are kept until assessment terms lapse and
assessments are settled. -/
def conservazione57 (terminiDecorsi accertamentiDefiniti : Bool) : Bool := !(terminiDecorsi && accertamentiDefiniti)

/-- Entities eligible as fiscal representative (art. 57 c. 8, 58 c. 2, 59 c. 4, 70 c. 2). -/
inductive Rappresentante
  | bancaResidente | simResidente | stabileOrganizzazioneBancaSim | gestioneAccentrataArt82Tuf | altro
  deriving DecidableEq, Repr

def rappresentanteIdoneo (r : Rappresentante) : Bool := r != .altro

/-- @fonte tu_versamenti 57 8
Non-resident intermediaries in Monte Titoli appoint an eligible fiscal
representative, which a) pays the tax, b) makes l. 1745/1962 art. 7 reports,
c) keeps documents, d) answers the administration «entro quindici giorni». -/
def rispostaRappresentanteTempestiva (richiesta risposta : Giorno) : Bool := risposta ≤ richiesta + 15

/-! ## Art. 58 — OICR italiani e lussemburghesi storici -/

/-- @fonte tu_versamenti 58 1
Proceeds from Italian (non-real-estate) and historic Luxembourg funds: 26%
withholding by management companies, SICAV, SICAF, placement agents or the
art. 33 dealers; in central deposit, by the depositaries. -/
def ritenutaOICR (proventi : Euro) : Euro := pct proventi 26 100

/-- @fonte tu_versamenti 58 2
Non-resident participants appoint a fiscal representative that pays the
withholding and answers within fifteen days. -/
def rappresentante58 (r : Rappresentante) (richiesta risposta : Giorno) : Bool :=
  rappresentanteIdoneo r && risposta ≤ richiesta + 15

/-- @fonte tu_versamenti 58 3
Base: distributions, and the excess of redemption/sale value over weighted
average cost, net of the share of proceeds from government and white-list
bonds (share by DM); cost documented or self-declared. -/
def baseOICR (distribuiti valoreRealizzo costoMedio quotaTitoliPubblici : Euro) : Euro :=
  distribuiti + max 0 (valoreRealizzo - costoMedio) - quotaTitoliPubblici

/-- @fonte tu_versamenti 58 4
On account for entrepreneurs (business holdings), partnerships, IRES
companies and PEs; final for all others, including IRES-exempt or excluded. -/
def titoloRitenutaOICR (p : Percipiente) : Titolo :=
  match p with
  | .imprenditoreBeneImpresa | .societaPersone | .societaIres => .acconto
  | _ => .imposta

/-- @fonte tu_versamenti 58 5
Not taxed: proceeds of non-residents of art. 67 accrued during holding,
proved by deposit with an Italian intermediary. -/
def esenteNonResidenteOICR (residenteArt67 depositoIntermediarioItaliano : Bool) : Bool :=
  residenteArt67 && depositoIntermediarioItaliano

/-- @fonte tu_versamenti 58 6
No withholding on proceeds of insurers' units covering life reserves. -/
def ritenutaOICRAssicurazioni (proventi : Euro) (copreRiserveVita : Bool) : Euro :=
  if copreRiserveVita then 0 else ritenutaOICR proventi

/-- Operations deemed sale or redemption (art. 58 c. 7, art. 59 c. 5). -/
inductive OperazioneQuote | trasferimentoAltroIntestatario | conversioneComparto | trasferimentoStessoIntestatario | altra
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 58 7
Transfer to a relationship of another holder is a sale; switch between
sub-funds is a redemption; the taxpayer provides the funds. -/
def realizzoFittizio (o : OperazioneQuote) : Bool :=
  o == .trasferimentoAltroIntestatario || o == .conversioneComparto

/-- @fonte tu_versamenti 58 8
For foreign management companies running Italian funds, the withholding is
applied by the company (free provision of services) or a jointly liable
representative; by dealers on trading; by depositaries in central deposit. -/
def chiApplicaOICR (negoziazione depositoAccentrato : Bool) : String :=
  if depositoAccentrato then "depositario art. 33"
  else if negoziazione then "negoziatore art. 33"
  else "societa' di gestione estera o rappresentante fiscale"

/-- @fonte tu_versamenti 58 9
Proceeds received without withholding outside business bear a substitute
tax at the same final rate (26%). -/
def sostitutivaOICRNonTrattenuta (proventi : Euro) (fuoriImpresa ritenutaApplicata : Bool) : Euro :=
  if fuoriImpresa && !ritenutaApplicata then pct proventi 26 100 else 0

/-! ## Art. 59 — OICR di diritto estero -/

/-- Foreign fund kinds. -/
inductive OICREstero
  | ucitsUEseeWhiteList         -- c. 1
  | aifVigilatoUEseeWhiteList   -- c. 2 (non-real-estate)
  | immobiliare                 -- art. 60
  | altro                       -- c. 9
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 59 1
UCITS of EU/EEA white-list states placed in Italy (TUF art. 42): 26% by the
resident paying, buying or dealing agents, on distributions and on the gain
over weighted average cost. -/
def ritenutaOICREstero (distribuiti valoreRealizzo costoMedio : Euro) : Euro :=
  pct (distribuiti + max 0 (valoreRealizzo - costoMedio)) 26 100

/-- @fonte tu_versamenti 59 2
Same 26% on supervised non-UCITS, non-real-estate funds of EU/EEA white-list
states placed in Italy. -/
def ritenutaOICRAlternativo (distribuiti valoreRealizzo costoMedio : Euro) : Euro :=
  ritenutaOICREstero distribuiti valoreRealizzo costoMedio

/-- @fonte tu_versamenti 59 3
Proceeds of cc. 1–2 are net of the share from government and white-list
bonds (share by DM). -/
def proventiNettiTitoliPubblici (proventi quota : Euro) : Euro := proventi - quota

/-- @fonte tu_versamenti 59 4
Italian SGRs running foreign funds apply it themselves; dealers on trading;
depositaries in central deposit; non-residents appoint a fiscal
representative answering within fifteen days. -/
def rappresentante59 (r : Rappresentante) (richiesta risposta : Giorno) : Bool :=
  rappresentanteIdoneo r && risposta ≤ richiesta + 15

/-- @fonte tu_versamenti 59 5
Transfer to another holder is a sale; sub-fund switch a redemption. -/
def realizzoFittizio59 (o : OperazioneQuote) : Bool := realizzoFittizio o

/-- @fonte tu_versamenti 59 6
On account for entrepreneurs, partnerships, IRES companies and PEs; final
for all others. -/
def titoloRitenuta59 (p : Percipiente) : Titolo := titoloRitenutaOICR p

/-- @fonte tu_versamenti 59 7
No withholding on insurers' units covering life reserves. -/
def ritenuta59Assicurazioni (r : Euro) (copreRiserveVita : Bool) : Euro := if copreRiserveVita then 0 else r

/-- @fonte tu_versamenti 59 8
Units placed or proceeds received abroad: the art. 33 collecting agents
withhold. -/
def ritenutaPerIncasso (collocateAllEstero intermediarioIncasso : Bool) : Bool := collocateAllEstero && intermediarioIncasso

/-- @fonte tu_versamenti 59 9
Other foreign funds (not real estate, not cc. 1–2): proceeds form taxable
income, both distributions and gains over weighted average cost. -/
def redditoOICRNonArmonizzato (distribuiti valoreRealizzo costoMedio : Euro) : Euro :=
  distribuiti + max 0 (valoreRealizzo - costoMedio)

/-- @fonte tu_versamenti 59 10
On c. 9 proceeds the art. 33 collecting agents withhold 26% on account. -/
def ritenutaNonArmonizzati (reddito : Euro) : Euro × Titolo := (pct reddito 26 100, .acconto)

/-- @fonte tu_versamenti 59 11
cc. 1–2 foreign funds may use Italian treaties for the share of income
proportional to units held by residents of treaty states. -/
def quotaConvenzionale (reddito quoteResidentiConvenzione quoteTotali : Euro) (reciprocita : Bool) : Euro :=
  if reciprocita && quoteTotali > 0 then reddito * quoteResidentiConvenzione / quoteTotali else 0

/-- @fonte tu_versamenti 59 12
c. 11 applies only to funds of states granting the same right to Italian
funds (reciprocity: the `reciprocita` flag of `quotaConvenzionale`). -/
theorem senzaReciprocitaNienteConvenzione (r q t : Euro) : quotaConvenzionale r q t false = 0 := by
  simp [quotaConvenzionale]

/-! ## Art. 60 — Fondi immobiliari esteri -/

/-- @fonte tu_versamenti 60 1
Foreign real-estate funds: 26% by resident paying, buying or dealing agents
on distributions and on the redemption gain over weighted average cost. -/
def ritenutaImmobiliareEstero (distribuiti valoreRealizzo costoMedio : Euro) : Euro :=
  ritenutaOICREstero distribuiti valoreRealizzo costoMedio

/-- @fonte tu_versamenti 60 2
On account for entrepreneurs, partnerships, IRES companies and PEs. -/
def titoloRitenuta60 (p : Percipiente) (previdenzaOPeppOOicrItaliano : Bool) : Titolo :=
  if previdenzaOPeppOOicrItaliano then .nessuna else titoloRitenutaOICR p

/-- @fonte tu_versamenti 60 3
Final for all others; none for pension funds (D.Lgs. 252/2005), PEPP and
Italian funds (applied in `titoloRitenuta60`). -/
theorem art60c3 (p : Percipiente) : titoloRitenuta60 p true = .nessuna := rfl

/-- @fonte tu_versamenti 60 4
Units placed or proceeds received abroad: the art. 33 collecting agents
withhold. -/
def ritenuta60Incasso (collocateAllEstero intermediarioIncasso : Bool) : Bool := collocateAllEstero && intermediarioIncasso

/-- @fonte tu_versamenti 60 5
Income of the fund in its reports is attributed by transparency to resident
holders (other than DL 78/2010 art. 32 c. 3 investors) with more than 5% of
its assets, counting holdings through controlled companies, trustees,
nominees and family members (TU redditi art. 5 c. 5); measured at period
end. Percent in basis points. -/
def trasparenza (quotaDirettaBp quotaIndirettaBp quotaFamiliariBp : Nat) (investitoreArt32c3 : Bool) : Bool :=
  !investitoreArt32c3 && quotaDirettaBp + quotaIndirettaBp + quotaFamiliariBp > 500

/-- @fonte tu_versamenti 60 6
Attributed income counts regardless of receipt, pro rata; without data, the
annual result per unit; no 26% on attributed income. Returns the income
attributed. -/
def redditoImputato (redditoOrganismo risultatoPerQuota : Option Euro) (quoteDetenute quoteTotali : Int) : Euro :=
  match redditoOrganismo with
  | some r => if quoteTotali > 0 then r * quoteDetenute / quoteTotali else 0
  | none => (risultatoPerQuota.getD 0) * quoteDetenute

/-- @fonte tu_versamenti 60 7
For those holders, on sale the cost is raised by income and lowered by
losses attributed, and lowered by distributions up to results attributed;
gains on non-AIFMD, unsupervised real-estate funds are taxed in full. -/
def costoRettificato (costo redditiImputati perditeImputate distribuiti risultatiImputati : Euro) : Euro :=
  costo + redditiImputati - perditeImputate - min distribuiti risultatiImputati

/-! ## Art. 61 — OICR e cartolarizzazioni -/

/-- @fonte tu_versamenti 61 1
No art. 48 c. 1 withholding on bond interest paid to Italian or EU funds
investing more than 50% in such securities and held only by qualified
investors (TUF art. 100), per their rules; same for securitisation vehicles
(l. 130/1999) with notes held by qualified investors and > 50% in such
securities. -/
def esclusioneOICRQualificati (quotaInvestitaPermille : Nat) (soloInvestitoriQualificati daRegolamento : Bool) : Bool :=
  quotaInvestitaPermille > 500 && soloInvestitoriQualificati && daRegolamento

/-! ## Art. 62 — Grandi emittenti -/

/-- Issuer of a bond for art. 62. -/
inductive Emittente
  | banca | spaQuotataUEseeWhiteList | entePubblicoEconomicoTrasformato
  | altraSocieta (titoloNegoziato detenutoDaQualificati : Bool)
  | enteTerritoriale
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 62 1
No 26% art. 48 c. 1 withholding on bonds of banks, listed companies (EU/EEA
white-list markets or MTFs), transformed public bodies; nor on other
issuers' bonds that are traded there or, if not traded, held by qualified
investors. -/
def esenteRitenuta48 : Emittente → Bool
  | .banca | .spaQuotataUEseeWhiteList | .entePubblicoEconomicoTrasformato => true
  | .altraSocieta neg qual => neg || qual
  | .enteTerritoriale => false

/-- @fonte tu_versamenti 62 2
Bonds of local authorities (l. 724/1994 artt. 35, 37) follow art. 63; the
tax is due to the issuing authority. -/
def beneficiarioImposta (e : Emittente) : String :=
  if e == .enteTerritoriale then "ente territoriale emittente" else "Stato"

/-! ## Art. 63 — Imposta sostitutiva su obbligazioni per i residenti -/

/-- Residents of art. 63 c. 1 a)–d). -/
inductive Soggetto63
  | personaFisica | societaSempliceEAssimilate | enteNonCommerciale | esenteIres | altro
  deriving DecidableEq, Repr

def soggettoSostitutiva63 (s : Soggetto63) : Bool := s != .altro

/-- @fonte tu_versamenti 63 1
26% substitute tax on art. 62 bonds, 12.50% on government and equivalent
bonds and white-list sovereign/local bonds, on the part accrued during
holding, for a) natural persons, b) art. 5 entities other than snc/sas,
c) non-commercial entities (not funds), d) IRES-exempt. -/
def sostitutiva63 (s : Soggetto63) (interessiMaturatiPossesso : Euro) (titoloPubblico : Bool) : Euro :=
  if !soggettoSostitutiva63 s then 0
  else if titoloPubblico then pct interessiMaturatiPossesso 1250 10000
  else pct interessiMaturatiPossesso 26 100

theorem art63_esempio : sostitutiva63 .personaFisica (euro 100) true = 1250 := by decide

/-- @fonte tu_versamenti 63 2
26% on bonds due by non-residents for the holding period; 12.50% on foreign
issues of government-type bonds from 10 September 1992. -/
def sostitutivaObbligazioniEstere (interessi : Euro) (titoloPubblicoEmessoDal10set1992 : Bool) : Euro :=
  if titoloPubblicoEmessoDal10set1992 then pct interessi 1250 10000 else pct interessi 26 100

/-- @fonte tu_versamenti 63 3
The c. 2 tax applies to the persons listed in c. 1. -/
def sostitutiva63c2 (s : Soggetto63) (interessi : Euro) (pubblico : Bool) : Euro :=
  if soggettoSostitutiva63 s then sostitutivaObbligazioniEstere interessi pubblico else 0

/-- @fonte tu_versamenti 63 4
Applied by resident banks, SIMs, trust companies, stockbrokers and others
named by DM intervening in collection or transfers (any change of legal
title, onerous or free). -/
def trasferimentoRilevante (mutaTitolaritaGiuridica : Bool) : Bool := mutaTitolaritaGiuridica

/-- @fonte tu_versamenti 63 5
For postal savings bonds, Poste applies the tax (art. 66 c. 2).
@parziale DM may set special procedures -/
def applicaBuoniPostali : String := "Poste italiane S.p.a."

/-! ## Art. 64 — Conto unico -/

/-- Entries in the conto unico (art. 64 c. 1). -/
inductive Registrazione
  | a_accreditoScadenza (imposta : Euro)
  | b_accreditoVenditore (imposta : Euro)
  | c_addebitoAcquirente (imposta : Euro)

def Registrazione.segno : Registrazione → Euro
  | .a_accreditoScadenza x | .b_accreditoVenditore x => x
  | .c_addebitoAcquirente x => -x

/-- @fonte tu_versamenti 64 1
Credits a) on matured interest (incl. issue discount) and b) on accrued
interest paid to the seller; debit c) on accrued interest paid by the buyer;
the mirror charge or credit goes to the client with the same value date. -/
def movimentoCliente (r : Registrazione) : Euro := -r.segno

/-- @fonte tu_versamenti 64 2
a) at coupon or redemption day; b), c) at settlement date. -/
def dataRegistrazione (r : Registrazione) (scadenzaCedola regolamento : Giorno) : Giorno :=
  match r with
  | .a_accreditoScadenza _ => scadenzaCedola
  | _ => regolamento

/-- @fonte tu_versamenti 64 3
With several intermediaries, the entry goes to the one where the client
keeps the deposit or management account. -/
def intermediarioCompetente (depositario : String) (_altriIntervenuti : List String) : String := depositario

/-- @fonte tu_versamenti 64 4
Transfer to another deposit is treated as a sale for b) and c); for art. 63
c. 2 securities withdrawals are sales too. -/
def trattatoComeCompravendita (trasferimentoDeposito prelievo titoloEstero63c2 : Bool) : Bool :=
  trasferimentoDeposito || (prelievo && titoloEstero63c2)

/-- @fonte tu_versamenti 64 5
Securities put into a deposit of non-taxable persons without an
intermediary's transfer: the custodian credits the tax on interest accrued
to that date. -/
def accreditoImmissione (impostaMaturata : Euro) (depositoSoggettoNonSostitutiva senzaIntermediario : Bool) : Euro :=
  if depositoSoggettoNonSostitutiva && senzaIntermediario then impostaMaturata else 0

/-- @fonte tu_versamenti 64 6
For operations without consideration, the ordering party funds the tax; the
intermediary may refuse execution or delivery until paid. -/
def puoRifiutareEsecuzione (senzaCorrispettivo impostaVersata : Bool) : Bool := senzaCorrispettivo && !impostaVersata

/-- @fonte tu_versamenti 64 7
Positive month-end balance is paid under art. 65; a negative balance is the
first debit of next month. Returns (to pay, carried debit). -/
def saldoMensile (registrazioni : List Registrazione) (riporto : Euro) : Euro × Euro :=
  let s := somma (registrazioni.map Registrazione.segno) + riporto
  if s > 0 then (s, 0) else (0, s)

theorem art64_saldo : saldoMensile [.a_accreditoScadenza 100, .c_addebitoAcquirente 150] 0 = (0, -50) := by decide

/-- @fonte tu_versamenti 64 8
Zero-coupon bills up to twelve months (DL 556/1986): the face–issue price
difference counts as prepaid interest. -/
def interesseAnticipato (valoreNominale prezzoEmissione : Euro) (mesiDurata : Nat) : Option Euro :=
  if mesiDurata ≤ 12 then some (valoreNominale - prezzoEmissione) else none

/-! ## Art. 65 — Versamento -/

/-- @fonte tu_versamenti 65 1
Intermediaries pay the monthly balance by the 16th of the next month, and
report the year's payments by the DPR 322/1998 art. 4 deadline. -/
def scadenzaSaldoContoUnico (anno mese : Nat) : Data :=
  let (a, m) := meseSuccessivo anno mese
  ⟨a, m, 16⟩

/-- @fonte tu_versamenti 65 2
Art. 63 c. 1 persons who received interest without the tax report the part
accrued and collected and pay the tax with the income-tax balance. -/
def sostitutivaInDichiarazione (interessiNonTassati : Euro) (pubblico : Bool) : Euro :=
  if pubblico then pct interessiNonTassati 1250 10000 else pct interessiNonTassati 26 100

/-- @fonte tu_versamenti 65 3
Income-tax rules govern assessment, collection, penalties, refunds and
litigation. -/
def regime65 : String := "imposte sui redditi"

/-- @fonte tu_versamenti 65 5
If intermediaries failed to apply the tax, intermediary and taxpayer are
jointly liable for tax and DM interest, penalties on the intermediary under
«comma 4» (which is repealed: dangling reference). -/
def obbligatiSolidali65 (nonApplicata : Bool) : List String :=
  if nonApplicata then ["intermediario", "contribuente"] else []

/-- Commi of art. 65 in force (c. 4 was repealed by D.Lgs. 141/2026) and the
comma that c. 5 cites for the intermediaries' sanctions. -/
def commiInVigoreArt65 : List Nat := [1, 2, 3, 5]
def rinvioSanzioniArt65c5 : Nat := 4

/-! ## Art. 66 — Casi particolari -/

/-- @fonte tu_versamenti 66 1
Interest under art. 63 earned in business forms business income, in
derogation from TU redditi artt. 3 c. 3, 100 c. 1 b), 117 c. 1; the
substitute tax is credited under artt. 24 and 88. Returns (income counted,
credit). -/
def sostitutivaImpresa (interessi sostitutiva : Euro) (inEsercizioImpresa : Bool) : Euro × Euro :=
  if inEsercizioImpresa then (interessi, sostitutiva) else (0, 0)

/-- @fonte tu_versamenti 66 2
Securities not deposited with intermediaries: the paying intermediary always
applies the tax at maturity; if the issuer pays directly it applies it (art.
64 not applying if not an intermediary); art. 65 terms apply. -/
def chiApplica66 (depositati : Bool) (pagaEmittente emittenteIntermediario : Bool) : String :=
  if depositati then "intermediario depositario"
  else if pagaEmittente then (if emittenteIntermediario then "emittente (con conto unico)" else "emittente")
  else "intermediario erogante"

/-! ## Art. 67 — Non residenti -/

/-- Non-resident categories for art. 67. -/
inductive NonResidente67
  | residenteWhiteList | enteInternazionale | investitoreIstituzionaleWhiteList | bancaCentrale | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 67 1
Not taxed: interest on the bonds «di cui all'articolo 63, comma 1» received
by white-list residents (first period, `titoloArt63c1`); interest on any
bonds received by a) international bodies, b) white-list institutional
investors, c) central banks and reserve managers (second period). -/
def esente67 (n : NonResidente67) (titoloArt63c1 : Bool := true) : Bool :=
  match n with
  | .residenteWhiteList => titoloArt63c1
  | .altro => false
  | _ => true

/-! ## Art. 68 — Procedura per i non residenti -/

/-- @fonte tu_versamenti 68 1
Non-residents must deposit the securities with a resident bank or SIM (or
Italian PE) in direct electronic contact with the Agenzia. -/
def depositoIdoneo (bancaOSimResidente collegamentoTelematico : Bool) : Bool := bancaOSimResidente && collegamentoTelematico

/-- @fonte tu_versamenti 68 2
The custodian acquires a) a self-certification of the beneficial owner
(institutional investors: their managing body), effective until revoked and
not needed if equivalent certificates were given before; b) identification
and security data. -/
def autocertificazioneEfficace (resa revocata equivalentePrecedente : Bool) : Bool :=
  (resa || equivalentePrecedente) && !revocata

/-- @fonte tu_versamenti 68 3
The c. 2 information may come through the intermediaries in an indirect
deposit chain. -/
def informazioniAcquisite (diretta tramiteIntermediari : Bool) : Bool := diretta || tramiteIntermediari

/-- @fonte tu_versamenti 68 4
Without the c. 2 a) declaration the substitute tax applies; not required for
international bodies. -/
def applicaSostitutivaNonResidente (n : NonResidente67) (autocertificazione : Bool) : Bool :=
  if n == .enteInternazionale then false else !(esente67 n && autocertificazione)

/-- @fonte tu_versamenti 68 5
If b) data are missing or wrong, the custodian pays the tax «maggiorata
dell'1,5 per cento per ciascun mese, o frazione di mese, di ritardo», at
latest by the art. 69 c. 2 reporting deadline. Months rounded up. -/
def versamentoTardivoNonResidenti (imposta : Euro) (giorniRitardo : Nat) : Euro :=
  let mesi : Int := (giorniRitardo + 29) / 30
  imposta + imposta * 15 * mesi / 1000

/-! ## Art. 69 — Evidenze e comunicazioni -/

/-- @fonte tu_versamenti 69 1
The custodian keeps separate records of taxed and untaxed positions; art. 64
applies. -/
def evidenzaSeparata (posizioniSoggette posizioniEsenti : List Euro) : Euro × Euro :=
  (somma posizioniSoggette, somma posizioniEsenti)

/-- @fonte tu_versamenti 69 2
Reports «entro il 31 marzo e il 30 settembre» on untaxed proceeds of the
previous calendar half-year received by a) non-residents, b) residents on
securities held abroad. Returns the deadline for a half-year (1 or 2). -/
def scadenzaComunicazioneSemestrale (anno semestre : Nat) : Data :=
  if semestre == 1 then ⟨anno, 9, 30⟩ else ⟨anno + 1, 3, 31⟩

/-- @fonte tu_versamenti 69 4
Artt. 68–69 do not apply to securities deposited by ESCB central banks and
the ECB with eligible settlement systems. -/
def procedura68_69Applicabile (bancaCentraleSEBCoBCE enteInternazionaleOBancaCentraleEstera : Bool) : Bool :=
  !bancaCentraleSEBCoBCE && !enteInternazionaleOBancaCentraleEstera

/-- @fonte tu_versamenti 69 5
Nor to exempt proceeds of international bodies, foreign central banks and
reserve managers (second flag of `procedura68_69Applicabile`). -/
theorem art69c5 (b : Bool) : procedura68_69Applicabile b true = false := by cases b <;> rfl

/-! ## Art. 70 — Intermediari non residenti -/

/-- @fonte tu_versamenti 70 1
Non-resident entities in central securities administration with direct
links to the Agenzia are treated as resident banks and SIMs. -/
def equiparatoBancaResidente (aderisceSistemaAccentrato rapportiDirettiAgenzia : Bool) : Bool :=
  aderisceSistemaAccentrato && rapportiDirettiAgenzia

/-- @fonte tu_versamenti 70 2
They appoint an eligible representative that a) pays the tax, b) keeps the
self-certifications, c) provides information on request. -/
def rappresentante70 (r : Rappresentante) : Bool := rappresentanteIdoneo r

/-! ## Art. 71 — Altre disposizioni -/

/-- @fonte tu_versamenti 71 1
The art. 48 c. 1 withholding is final for non-commercial entities (TU
redditi art. 82 c. 1 c), for interest accrued from 1 January 1997. -/
def titolo48EntiNonCommerciali (maturazione : Data) : Titolo :=
  if Data.leq ⟨1997, 1, 1⟩ maturazione then .imposta else .acconto

/-- @fonte tu_versamenti 71 2
On reopening of an issue, the issue price is that of the first tranche;
for non-government bonds only if reopened within twelve months and the price
gap is within 1% of nominal value per year of duration. Prices in cents;
returns the issue price to use. -/
def prezzoEmissioneRiapertura (prezzoPrima prezzoTranche nominale : Euro) (anniDurata mesiDaEmissione : Nat)
    (titoloStato : Bool) : Euro :=
  let scarto := if prezzoTranche ≥ prezzoPrima then prezzoTranche - prezzoPrima else prezzoPrima - prezzoTranche
  if titoloStato || (mesiDaEmissione ≤ 12 && 100 * scarto ≤ nominale * anniDurata) then prezzoPrima
  else prezzoTranche

/-- @fonte tu_versamenti 71 3
References to art. 48 c. 1 withholdings in acts before 18 May 1996 also
cover the art. 63 substitute taxes. -/
def riferimentoEsteso (dataAtto : Data) : Bool := !(Data.leq ⟨1996, 5, 18⟩ dataAtto)

/-- @fonte tu_versamenti 71 4
DMs set a) the self-certification form, b) electronic reports, c) the list
of states allowing adequate exchange of information, «aggiornato con cadenza
semestrale». The list is an input. @parziale contents are left to the decrees -/
def statoWhiteList (elenco : List String) (stato : String) : Bool := elenco.contains stato

end LeanLeggi.Codice.Versamenti
