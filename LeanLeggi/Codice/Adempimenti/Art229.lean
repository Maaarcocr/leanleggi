import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, art. 229
Crypto-asset reporting (DAC8): definitions.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

namespace Cripto

/-! ### Comma 1 — assets, providers, operations, users -/

/-- Kinds of crypto-asset for DAC8 purposes. -/
structure CriptoAttivita where
  /-- a crypto-asset under art. 3(1)(5) MiCA (lett. a)) -/
  micaArt3_5 : Bool
  /-- central bank digital currency (lett. c)) -/
  valutaDigitaleBC : Bool
  /-- lett. e) 1)–5) features of electronic money -/
  rappresentaUnicaMonetaFiduciaria : Bool
  emessaPerPagamenti : Bool
  creditoVersoEmittente : Bool
  accettataDaTerzi : Bool
  rimborsabileAlNominale : Bool
  /-- c. 2: created solely to facilitate a transfer of funds on instructions -/
  soloPerTrasferimento : Bool := false
  /-- c. 2: days funds are held (from the day after the instruction, or from receipt) -/
  giorniDetenzione : Nat := 0
  /-- provider has adequately determined it cannot be used for payment or investment -/
  nonUtilizzabilePagamentoInvestimento : Bool

/-- @fonte tu_adempimenti 229 1 e
@fonte tu_adempimenti 229 2
Electronic money: features 1)–5) all present; excludes a product created
solely to facilitate a transfer of funds on the client's instructions,
unless funds are held more than sixty days. -/
def monetaElettronica (c : CriptoAttivita) : Bool :=
  c.rappresentaUnicaMonetaFiduciaria && c.emessaPerPagamenti && c.creditoVersoEmittente &&
  c.accettataDaTerzi && c.rimborsabileAlNominale &&
  !(c.soloPerTrasferimento && c.giorniDetenzione ≤ 60)

/-- @fonte tu_adempimenti 229 1 a
@fonte tu_adempimenti 229 1 b
Reportable crypto-asset: a MiCA crypto-asset other than CBDC, e-money, or
one the provider adequately determined cannot be used for payment or
investment. -/
def criptoOggettoComunicazione (c : CriptoAttivita) : Bool :=
  c.micaArt3_5 && !c.valutaDigitaleBC && !monetaElettronica c && !c.nonUtilizzabilePagamentoInvestimento

/-- @fonte tu_adempimenti 229 1 c
@fonte tu_adempimenti 229 1 d
@fonte tu_adempimenti 229 1 f
CBDC: digital fiat money issued by a central bank or monetary authority.
Fiat currency: official currency issued by a jurisdiction, its central
bank or designated monetary authority, in any form (incl. reserves, CBDC,
commercial bank money and e-money). Central bank: the main authority,
other than the government, issuing currency by law or government approval. -/
def valutaDigitaleBC (monetaFiduciariaDigitale emessaDaBCOAutoritaMonetaria : Bool) : Bool :=
  monetaFiduciariaDigitale && emessaDaBCOAutoritaMonetaria

def monetaFiduciaria (ufficiale emessaDaGiurisdizioneOBC : Bool) : Bool := ufficiale && emessaDaGiurisdizioneOBC

def bancaCentrale (principaleAutoritaEmittente diversaDalGoverno : Bool) : Bool :=
  principaleAutoritaEmittente && diversaDalGoverno

/-- Kind of crypto service provider. -/
inductive TipoPrestatore | casp | gestore | nessuno
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 229 1 g
@fonte tu_adempimenti 229 1 h
@fonte tu_adempimenti 229 1 i
@fonte tu_adempimenti 229 1 l
CASP (MiCA art. 3(1)(15)); crypto-asset operator: any other provider of
crypto services (including staking and lending); reporting provider: either
of them, carrying out exchange transactions for or on behalf of a
reportable user. -/
def prestatoreConObbligo (t : TipoPrestatore) (scambiPerUtenteOggetto : Bool) : Bool :=
  t != .nessuno && scambiPerUtenteOggetto

/-- A transaction. -/
inductive Operazione
  | criptoFiat | criptoCripto
  | pagamentoDettaglio (valoreUSD : Nat)
  | trasferimento (versoIndirizzoNonGestito : Bool) (qualificabileScambio : Bool)
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 229 1 n
Exchange transaction: crypto–fiat or crypto–crypto. -/
def operazioneScambio : Operazione → Bool
  | .criptoFiat | .criptoCripto => true
  | _ => false

/-- @fonte tu_adempimenti 229 1 p
Transfer: movement to or from an address not maintained by the provider for
that user, which the provider cannot qualify as an exchange. -/
def trasferimento : Operazione → Bool
  | .trasferimento nonGestito qualif => nonGestito && !qualif
  | .pagamentoDettaglio _ => true
  | _ => false

/-- @fonte tu_adempimenti 229 1 o
Reportable retail payment transaction: transfer as consideration for goods
or services above the euro equivalent of USD 50,000 (here USD units). -/
def pagamentoDettaglioOggetto : Operazione → Bool
  | .pagamentoDettaglio v => v > 50000
  | _ => false

/-- @fonte tu_adempimenti 229 1 m
Reportable transaction: any exchange transaction and any transfer of
reportable crypto-assets. -/
def operazioneOggetto (c : CriptoAttivita) (o : Operazione) : Bool :=
  criptoOggettoComunicazione c && (operazioneScambio o || trasferimento o)

/-- Residence of a person. -/
structure Residenza where
  statoUE : Bool
  giurisdizioneQualificata : Bool
  /-- for partnerships and similar without tax residence: where effectively managed -/
  senzaResidenzaFiscale : Bool := false
  direzioneEffettivaUEOQualificata : Bool := false

/-- @fonte tu_adempimenti 229 1 aa
Resident in a reportable jurisdiction: an EU State or qualified non-EU
jurisdiction under its tax law (or a deceased's estate so resident);
partnerships without tax residence are resident where effectively managed. -/
def residenteGiurisdizioneOggetto (r : Residenza) : Bool :=
  if r.senzaResidenzaFiscale then r.direzioneEffettivaUEOQualificata
  else r.statoUE || r.giurisdizioneQualificata

/-- @fonte tu_adempimenti 229 1 z
@fonte tu_adempimenti 229 1 q
Reportable person: resident in a reportable jurisdiction, not an excluded
person; reportable user: a crypto user who is a reportable person. -/
def personaOggetto (r : Residenza) (escluso : Bool) : Bool := residenteGiurisdizioneOggetto r && !escluso

/-- Capacity in which a client acts (c. 3). -/
structure Cliente where
  personaFisica : Bool
  /-- acts as agent, custodian, nominee, signatory, adviser, intermediary for another -/
  agiscePerConto : Bool
  istituzioneFinanziariaOPrestatore : Bool
  /-- counterpart of a merchant in a reportable retail payment, with AML identification duty -/
  controparteEsercenteConVerificaAML : Bool := false
  dataRapporto : Data

/-- @fonte tu_adempimenti 229 1 r
@fonte tu_adempimenti 229 1 s
@fonte tu_adempimenti 229 1 u
@fonte tu_adempimenti 229 3
Crypto user: a client of the reporting provider for reportable
transactions; a person (other than a financial institution or reporting
provider) acting for another as agent, custodian etc. is not a user (the
principal is); the customer of a merchant in a reportable retail payment is
also a user if the provider must verify its identity under AML rules. -/
def utente (c : Cliente) (clienteDiretto : Bool) : Bool :=
  (clienteDiretto && !(c.agiscePerConto && !c.istituzioneFinanziariaOPrestatore)) ||
  c.controparteEsercenteConVerificaAML

/-- @fonte tu_adempimenti 229 1 t
@fonte tu_adempimenti 229 1 v
Pre-existing user: relationship established by 31 December 2025. -/
def utentePreesistente (c : Cliente) : Bool := Data.le c.dataRapporto ⟨2025, 12, 31⟩

/-- Roles in a trust or entity. -/
inductive RuoloControllo
  | disponente | trustee | protettore | beneficiario | controlloEffettivoTrust
  | posizioneEquivalente | titolareEffettivo
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 229 1 bb
Controlling persons: natural persons controlling an entity; for a trust,
settlors, trustees, protectors, beneficiaries (or classes) and any other
natural person in ultimate effective control; equivalent positions for
other arrangements; consistent with «titolare effettivo» (dir. 2015/849). -/
def personaControllo (personaFisica : Bool) (r : RuoloControllo) : Bool :=
  personaFisica && (match r with | _ => true)

/-- @fonte tu_adempimenti 229 1 cc
@fonte tu_adempimenti 229 1 dd
@fonte tu_adempimenti 229 1 ee
NIF: any number or code used by an authority to identify a taxpayer;
identification service: free electronic process by a Member State or the
Union; distributed ledger address as in MiCA. -/
structure IdentificativiCripto where
  nif : Option String
  servizioIdentificazione : Option String
  indirizzoRegistroDistribuito : Option String

/-! ### Comma 4 — entities -/

/-- Facts on an entity (c. 4 a)). -/
structure FattiEntita where
  /-- passive income / gross income of the previous year, in percent -/
  quotaRedditoPassivo : Nat
  /-- assets producing passive income, in percent -/
  quotaAttivitaPassive : Nat
  holdingNonFinanziaria : Bool
  veicoloInvestimento : Bool
  startUp : Bool
  mesiDallaCostituzione : Nat
  istituzioneFinanziariaUltimi5Anni : Bool
  inLiquidazioneORiorganizzazione : Bool
  tesoreriaGruppoNonFinanziario : Bool
  /-- 6.1)–6.5) non-profit conditions -/
  finalitaNonProfit : Bool
  esenteImposta : Bool
  senzaSociBeneficiari : Bool
  divietoDistribuzione : Bool
  devoluzioneEntePubblico : Bool

/-- @fonte tu_adempimenti 229 4 a
Active entity: 1) passive income < 50% and passive assets < 50%; 2)
non-financial holding (not an investment fund); 3) start-up within 24
months; 4) liquidating or reorganising, not an FI in the last 5 years; 5)
group treasury of a non-financial group; 6) non-profit meeting 6.1)–6.5). -/
def requisitoAttiva (e : FattiEntita) : Nat → Bool
  | 1 => e.quotaRedditoPassivo < 50 && e.quotaAttivitaPassive < 50
  | 2 => e.holdingNonFinanziaria && !e.veicoloInvestimento
  | 3 => e.startUp && e.mesiDallaCostituzione ≤ 24
  | 4 => !e.istituzioneFinanziariaUltimi5Anni && e.inLiquidazioneORiorganizzazione
  | 5 => e.tesoreriaGruppoNonFinanziario
  | 6 => e.finalitaNonProfit && e.esenteImposta && e.senzaSociBeneficiari &&
         e.divietoDistribuzione && e.devoluzioneEntePubblico
  | _ => false

def entitaAttiva (e : FattiEntita) : Bool := [1, 2, 3, 4, 5, 6].any (requisitoAttiva e)

/-- Category of a financial institution (c. 4 c)). -/
inductive TipoIF | custodia | deposito | investimento (numero : Nat) | assicurazioneSpecificata
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 229 4 d
Custodial institution: gross income from holding financial assets for
others ≥ 20% of gross income over the shorter of the three years ending 31
Dec before the determination and the life of the entity. Input: per-year
(custody income, gross income) for that window. -/
def istituzioneCustodia (anni : List (Euro × Euro)) : Bool :=
  let finestra := anni.take 3
  let r := finestra.foldl (fun s p => s + p.1) 0
  let t := finestra.foldl (fun s p => s + p.2) 0
  t > 0 && r * 100 ≥ t * 20

/-- @fonte tu_adempimenti 229 4 e
Depository institution: accepts deposits in ordinary banking or similar
business, or holds e-money or CBDC for customers. -/
def istituzioneDeposito (accettaDepositi detieneMonetaElettronicaOCBDC : Bool) : Bool :=
  accettaDepositi || detieneMonetaElettronicaOCBDC

/-- @fonte tu_adempimenti 229 4 f
@fonte tu_adempimenti 229 5
@fonte tu_adempimenti 229 6
@fonte tu_adempimenti 229 7
Investment entity: 1) principally carries on for clients trading, portfolio
management, or other investment/administration of financial assets, money
or reportable crypto (not exchange services for clients, c. 6); or 2) gross
income principally from investing/trading, managed by an FI. «Principally»:
≥ 50% of gross income over the shorter of 3 years and the entity's life
(c. 5). Excludes entities active under c. 4 a) 2)–6) (c. 7).
Returns the number of the limb met (1 or 2). -/
def entitaInvestimento (e : FattiEntita) (quotaRedditoAttivitaPertinenti : Nat)
    (attivitaPerClienti soloScambiPerClienti gestitaDaIF : Bool) : Option Nat :=
  if [2, 3, 4, 5, 6].any (requisitoAttiva e) then none
  else if quotaRedditoAttivitaPertinenti < 50 then none
  else if attivitaPerClienti && !soloScambiPerClienti then some 1
  else if gestitaDaIF then some 2
  else none

/-- @fonte tu_adempimenti 229 4 g
Specified insurance company: an insurer (or its holding) issuing cash value
insurance or annuity contracts or obliged to pay under them. -/
def assicurazioneSpecificata (assicurazioneOHolding emetteContrattiValoreORendita : Bool) : Bool :=
  assicurazioneOHolding && emetteContrattiValoreORendita

/-- @fonte tu_adempimenti 229 4 c
Financial institution: custodial, depository, investment entity or
specified insurance company. -/
def istituzioneFinanziaria (t : Option TipoIF) : Bool := t.isSome

/-- Facts for governmental status (c. 4 h)). -/
structure FattiStatale where
  governoOSuddivisione : Bool
  quotaPubblica : Nat
  parteIntegrante : Bool
  utiliAPrivati : Bool
  /-- c. 8: beneficiaries under a public programme for the general public -/
  programmaPubblicoGenerale : Bool
  /-- c. 8: commercial activity such as commercial banking for private persons -/
  attivitaCommerciale : Bool
  patrimonioAEntiStataliInScioglimento : Bool

/-- @fonte tu_adempimenti 229 8
Income does not accrue to private persons when beneficiaries are under a
public programme for the general public; it always does when the
governmental entity is used for a commercial business. -/
def redditoAPrivati (f : FattiStatale) : Bool :=
  f.attivitaCommerciale || (f.utiliAPrivati && !f.programmaPubblicoGenerale)

/-- @fonte tu_adempimenti 229 4 h
Governmental entity: government, political subdivision, wholly owned agency;
includes 1) integral parts with no income to private persons, 2)
controlled entities wholly owned, with no income to private persons and
assets to governmental entities on dissolution. -/
def entitaStatale (f : FattiStatale) : Bool :=
  f.governoOSuddivisione ||
  (f.parteIntegrante && !redditoAPrivati f) ||
  (f.quotaPubblica == 100 && !redditoAPrivati f && f.patrimonioAEntiStataliInScioglimento)

/-- @fonte tu_adempimenti 229 4 i
International organisation: intergovernmental, mainly of governments, with
a headquarters agreement, income not accruing to private persons. -/
def organizzazioneInternazionale (costituitaDaGoverni accordoSede redditoAPrivati : Bool) : Bool :=
  costituitaDaGoverni && accordoSede && !redditoAPrivati

/-- Kinds of excluded persons (c. 4 b)). -/
structure FattiEscluso where
  quotata : Bool
  collegataQuotata : Bool
  statale : Bool
  orgInternazionale : Bool
  bancaCentrale : Bool
  tipoIF : Option TipoIF

/-- @fonte tu_adempimenti 229 4 b
Excluded person: listed entity or related; governmental entity;
international organisation; central bank; financial institution other than
an investment entity of lett. f) 2). -/
def soggettoEscluso (f : FattiEscluso) : Bool :=
  f.quotata || f.collegataQuotata || f.statale || f.orgInternazionale || f.bancaCentrale ||
  (match f.tipoIF with
   | some (.investimento 2) => false
   | some _ => true
   | none => false)

/-- @fonte tu_adempimenti 229 4 l
Financial asset: securities, partnership interests, commodities, swaps,
insurance or annuity contracts, or interests therein (incl. reportable
crypto); not a direct non-debt interest in real property. -/
inductive AttivitaFinanziaria
  | valoriMobiliari | quotePersone | merciQuotate | swap | assicurazione | rendita | cripto
  deriving DecidableEq, Repr

def attivitaFinanziaria (immobileDiretto : Bool) (_ : AttivitaFinanziaria) : Bool := !immobileDiretto

/-- @fonte tu_adempimenti 229 4 m
Equity interest in a trust: held by settlors, beneficiaries with a
mandatory distribution right or eligible to a discretionary distribution,
and any natural person in ultimate effective control. -/
def quotaCapitaleTrust (disponente distribuzioneObbligatoria distribuzioneDiscrezionale
    controlloEffettivo : Bool) : Bool :=
  disponente || distribuzioneObbligatoria || distribuzioneDiscrezionale || controlloEffettivo

/-- @fonte tu_adempimenti 229 4 n
@fonte tu_adempimenti 229 4 o
@fonte tu_adempimenti 229 4 p
Insurance contract (not annuity): pays on an event involving mortality,
morbidity, accident, liability or property risk; annuity: payments for a
period by reference to life expectancy (or treated as such by the issuing
law); cash value insurance: insurance with a cash value, other than
indemnity reinsurance between insurers. -/
def assicurazioneValoreMaturato (contrattoAssicurazione riassicurazioneTraImprese : Bool)
    (valore : Euro) : Bool :=
  contrattoAssicurazione && !riassicurazioneTraImprese && valore > 0

/-- Amounts payable under a contract (c. 4 q) exclusions). -/
structure ImportiContratto where
  riscatto : Euro
  prestitoPolizza : Euro
  soloDecesso : Euro                  -- 1)
  indennitaInfortuniMalattia : Euro   -- 2)
  rimborsoPremio : Euro               -- 3)
  dividendoAssicurato : Euro          -- 4)
  premioAnticipato : Euro             -- 5)
  /-- 5) applies only if the advance premium does not exceed the next annual premium,
  for a contract whose premium is payable at least annually -/
  premioAnticipatoEntroPremioAnnuale : Bool := true

/-- @fonte tu_adempimenti 229 4 q
Cash value: the greater of the surrender amount (without surrender charges
or policy loans) and the borrowable amount; excludes amounts payable only
on death, as indemnity, premium refunds, policyholder dividends, advance
premiums (1)–5)). The surrender amount `riscatto` is the gross amount
payable on surrender; the excluded amounts included in it are taken out. -/
def importiEsclusiValoreMaturato (i : ImportiContratto) : Euro :=
  i.soloDecesso + i.indennitaInfortuniMalattia + i.rimborsoPremio + i.dividendoAssicurato +
    (if i.premioAnticipatoEntroPremioAnnuale then i.premioAnticipato else 0)

def valoreMaturato (i : ImportiContratto) : Euro :=
  max (max 0 (i.riscatto - importiEsclusiValoreMaturato i)) i.prestitoPolizza

theorem valoreMaturato_esclude_indennita :
    valoreMaturato ⟨1000, 0, 0, 400, 0, 0, 0, true⟩ = 600 := by decide

/-- @fonte tu_adempimenti 229 4 r
@fonte tu_adempimenti 229 4 s
Entity: legal person or arrangement; related entity: control (> 50% of
votes and value, direct or indirect) or common control. -/
def entitaCollegata (controllaAltra controlloComune : Bool) : Bool := controllaAltra || controlloComune

def controlloCripto (voti valore : Nat) : Bool := voti > 50 && valore > 50

/-- @fonte tu_adempimenti 229 4 t
Branch: all units, businesses or offices of a reporting provider in one
jurisdiction are a single branch. -/
def succursali (giurisdizioniUffici : List String) : List String :=
  giurisdizioniUffici.foldl (fun acc j => if acc.contains j then acc else acc ++ [j]) []

/-- @fonte tu_adempimenti 229 4 u
Customer due diligence procedures: those under dir. 2015/849, FATF
recommendations, or similar obligations of the provider. -/
inductive FonteCDD | direttiva2015_849 | gafi | analoghi
  deriving DecidableEq, Repr

/-! ### Comma 9 — jurisdictions -/

/-- @fonte tu_adempimenti 229 9 a
@fonte tu_adempimenti 229 9 b
@fonte tu_adempimenti 229 9 c
Effective qualifying agreement: with a non-EU jurisdiction, requiring
exchange equivalent to annex VI II B, as determined by a Commission
implementing act (art. 8-bis-quinquies(11)), or an Italian agreement based
on a standard considered equivalent (para. 12). Qualified non-EU
jurisdiction: one with such agreements with all Member States it lists, or
one to which Italy owes art. 236 information and listed on the MEF and
Agenzia websites. Reportable jurisdiction: EU State or qualified non-EU. -/
def accordoQualificante (equivalenteAttoEsecuzione accordoItaliaStandardEquivalente : Bool) : Bool :=
  equivalenteAttoEsecuzione || accordoItaliaStandardEquivalente

def giurisdizioneQualificata (accordiConTuttiStatiElencati obbligoItaliaArt236 inElencoMEF : Bool) : Bool :=
  accordiConTuttiStatiElencati || (obbligoItaliaArt236 && inElencoMEF)

def giurisdizioneOggetto (statoUE qualificata : Bool) : Bool := statoUE || qualificata

end Cripto
end LeanLeggi.Codice.Adempimenti.ParteB
