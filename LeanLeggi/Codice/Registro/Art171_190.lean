import LeanLeggi.Codice.Registro.Art152_170
/-!
# TU imposta di registro, special provisions: agriculture, exemptions and
reliefs (artt. 171–190)
-/
namespace LeanLeggi.Codice.Registro
open LeanLeggi.Codice

/-- Outcome of a relief: which taxes are exempt, fixed, or reduced. -/
structure Regime where
  registro : Misura
  ipotecaria : Misura
  catastale : Misura
  bollo : Misura
  successioniDonazioni : Misura := .nonDovuta
  deriving Repr

/-! ## Art. 171 — Imprenditoria giovanile agricola -/

/-- Recipient of a farm passing between ascendants and descendants. -/
structure GiovaneAgricolo where
  eta : Nat
  /-- a) already coltivatore diretto or IATP -/
  qualificaPosseduta : Bool
  /-- a) years from transfer to enrolment in social security (0 if already enrolled) -/
  anniIscrizione : Nat
  /-- b) months from transfer to acquiring the qualification -/
  mesiAcquisizioneQualifica : Option Nat
  /-- b) years after acquiring the qualification to enrol -/
  anniIscrizioneDopoQualifica : Nat
  /-- c. 2: undertakes to farm directly for at least six years -/
  impegnoSeiAnni : Bool

/-- @fonte tu_registro 171 1
Acts on the goods of a farm passing by succession or gift between ascendants
and descendants to the third degree are exempt from succession/gift,
cadastral and stamp taxes, with fixed mortgage tax only, if the recipients
are a) farmers under 40 enrolled (or enrolling within three years) or b) under
40 acquiring the status within 24 months and enrolling within two further
years. -/
def requisitiGiovaneAgricolo (g : GiovaneAgricolo) : Bool :=
  g.eta < 40 &&
    ((g.qualificaPosseduta && g.anniIscrizione ≤ 3)
      || (match g.mesiAcquisizioneQualifica with
          | some m => m ≤ 24 && g.anniIscrizioneDopoQualifica ≤ 2
          | none => false))

def regimeGiovaneAgricolo (fissaIpotecaria : Euro) : Regime :=
  { registro := .nonDovuta, ipotecaria := .fissa fissaIpotecaria, catastale := .nonDovuta,
    bollo := .nonDovuta, successioniDonazioni := .nonDovuta }

/-- @fonte tu_registro 171 2
Reliefs require undertaking to farm the land directly «per almeno sei
anni». -/
def agevolazioneGiovaneAgricolo (g : GiovaneAgricolo) (tralineaRettaEntroTerzoGrado : Bool) : Bool :=
  tralineaRettaEntroTerzoGrado && requisitiGiovaneAgricolo g && g.impegnoSeiAnni

/-! ## Art. 172 — Ampliamento delle superfici coltivate -/

/-- @fonte tu_registro 172 1
From 1 January 2024, young farmers (L. 36/2024 art. 2) who are CD or IAP and
enrolled, buying or exchanging farmland, pay registration, mortgage and
cadastral taxes at «60 per cento di quelle, ordinarie o ridotte». -/
def impostaGiovaniImprenditori (imposta : Euro) (requisiti : Bool) : Euro :=
  if requisiti then pct imposta 60 100 else imposta

/-! @nonnormativo tu_registro 172 2 financial coverage (7.07 million euro per year from 2024) -/

/-! ## Art. 173 — Piccola proprietà contadina -/

/-- @fonte tu_registro 173 1
Onerous transfers of farmland to enrolled CD and IAP (and ISMEA land
operations, and masi chiusi owners who farm them) pay fixed registration and
mortgage tax and 1 % cadastral tax; notarial fees halved; reliefs lost if
within five years the land is sold or no longer farmed. (Last period: financial
coverage.) Returns (regime, forfeited). -/
def regimePiccolaProprieta (fissa : Euro) : Regime :=
  { registro := .fissa fissa, ipotecaria := .fissa fissa, catastale := .proporzionale (1, 100),
    bollo := .nonDovuta }

def decadenzaPPC (anniDallAtto : Nat) (alienatoOCessataColtivazione : Bool) : Bool :=
  anniDallAtto < 5 && alienatoOCessataColtivazione

def onorarioNotaioPPC (onorario : Euro) : Euro := onorario / 2

/-- @fonte tu_registro 173 2
Also for natural persons under 40 who declare in the deed they will enrol as CD
or IAP «entro il termine di ventiquattro mesi». -/
def beneficiarioPPC (cdOIapIscritto : Bool) (eta : Nat) (dichiarazioneIscrizione24Mesi : Bool) : Bool :=
  cdOIapIscritto || (eta < 40 && dichiarazioneIscrizione24Mesi)

/-- @fonte tu_registro 173 3
C. 1 also applies to the spouse or direct-line relatives, already owners of
farmland and cohabiting, of persons meeting the c. 1 requirements. -/
def familiarePPC (coniugeOParenteLineaRetta proprietarioTerreni convivente familiareConRequisiti : Bool) : Bool :=
  coniugeOParenteLineaRetta && proprietarioTerreni && convivente && familiareConRequisiti

/-! ## Art. 174 — Masi chiusi -/

/-- @fonte tu_registro 174 1
Acts and measures in proceedings on masi chiusi disputes, and on taking over a
maso chiuso after succession, are exempt from stamp, registration and every
other tax and the contributo unificato. -/
def esenteMasoChiuso (controversiaOAssunzioneMaso : Bool) : Bool := controversiaOAssunzioneMaso

/-! ## Art. 175 — Personale imbarcato -/

/-- @fonte tu_registro 175 1
Enlistment contracts of crews on fishing vessels in the categories of D.P.R.
1639/1968 art. 8 are exempt from stamp and registration taxes. -/
def esenteArruolamentoPesca (naveDaPescaCategoriaArt8 : Bool) : Bool := naveDaPescaCategoriaArt8

/-! ## Art. 176 — Ricomposizione fondiaria -/

/-- @fonte tu_registro 176 1
Acts executing land-consolidation plans promoted by regions, provinces,
municipalities and mountain communities are exempt from registration,
mortgage, cadastral and stamp taxes. -/
def esenteRiordinoFondiario (pianoEntePubblico : Bool) : Bool := pianoEntePubblico

/-! ## Art. 177 — Cooperative edilizie -/

/-- Kinds of act of a housing cooperative. -/
inductive AttoCooperativa
  | costitutivoOModificativo | ammissioneORecesso | operazioneStatutaria | assegnoOCambiale
  deriving DecidableEq, Repr

/-- @fonte tu_registro 177 1
Mutual housing cooperatives and consortia (D.Lgs.C.P.S. 1577/1947 art. 26) on
the register: a) their deeds, admissions/withdrawals and statutory operations
are absolutely exempt from stamp duty, except cheques and bills;
b) incorporation and amendments registered free; c) statutory operations
subject to registration pay fixed tax once per act, attachments included.
Returns (stamp exempt, registration measure if the article sets one). -/
def regimeCooperativaEdilizia (a : AttoCooperativa) (fissa : Euro) : Bool × Option Misura :=
  match a with
  | .costitutivoOModificativo => (true, some .nonDovuta)
  | .ammissioneORecesso => (true, none)
  | .operazioneStatutaria => (true, some (.fissa fissa))
  | .assegnoOCambiale => (false, none)

/-- @fonte tu_registro 177 2
Applies from 1 January 1993 (year of effect). -/
def annoDecorrenzaCooperative : Nat := 1993

/-! ## Art. 178 — Controversie di locazione -/

/-- @fonte tu_registro 178 1
Lease disputes of value «non eccede euro 309,87»: acts exempt from stamp and
registration; lawyers' fees halved. -/
def esenteControversiaLocazione (valore : Euro) : Bool := valore ≤ 30987

/-! ## Art. 179 — Riduzione dei canoni -/

/-- @fonte tu_registro 179 1
Registration of an act that «esclusivamente» reduces the rent of a lease still
in force is exempt from registration and stamp taxes. -/
def esenteRiduzioneCanone (soloRiduzione locazioneInEssere : Bool) : Bool := soloRiduzione && locazioneInEssere

/-! ## Art. 180 — Fondi immobiliari chiusi e leasing -/

/-- @fonte tu_registro 180 1
Cadastral transfers and transcriptions for sales of business immovables (TU IVA
art. 37 c. 1 l)), even under IVA, to which closed real-estate funds are a
party: mortgage and cadastral rates (tariff allegato 2 art. 2 and art. 79 c. 1)
«sono ridotte della meta'». -/
def aliquotaFondoChiuso (a : Aliquota) (fondoChiusoParte strumentale : Bool) : Aliquota :=
  if fondoChiusoParte && strumentale then (a.1, a.2 * 2) else a

/-- @fonte tu_registro 180 2
Sales by banks and TUB art. 106 intermediaries when the lessee exercises the
purchase option, or of immovables from leases terminated for the lessee's
default: fixed registration, mortgage and cadastral taxes. -/
def leasingAMisuraFissa (cedenteBancaOIntermediario riscattoORisoluzione : Bool) : Bool :=
  cedenteBancaOIntermediario && riscattoORisoluzione

theorem metaCatastale : aliquotaFondoChiuso aliquotaCatastale true true = (10, 2000) := rfl

/-! ## Art. 181 — Obbligazioni di progetto -/

/-- @fonte tu_registro 181 1
Interest on project bonds of the companies of D.Lgs. 36/2023 art. 194 has the
tax regime of public debt securities. -/
def regimeInteressiProjectBond (emessaDaSocietaArt194 : Bool) : String :=
  if emessaDaSocietaArt194 then "titoli del debito pubblico" else "ordinario"

/-- @fonte tu_registro 181 2
Guarantees of any kind for those bond issues, and their subrogations,
substitutions, postponements, splits, cancellations, related credit
assignments and transfers, pay fixed registration, mortgage and cadastral
taxes. -/
def garanziaProjectBondFissa (relativaAEmissioneArt194 : Bool) : Bool := relativaAEmissioneArt194

/-- @fonte tu_registro 181 3
Bonds under art. 195 D.Lgs. 36/2023 may be issued also to refinance debt
incurred for the infrastructure or public-utility works the issuer holds. -/
def emissioneAmmessa (finanziamentoInfrastruttura rifinanziamento : Bool) : Bool :=
  finanziamentoInfrastruttura || rifinanziamento

/-! ## Art. 182 — Certificati camerali in inglese -/

/-- @fonte tu_registro 182 1
Chamber-of-commerce certificates, also in English, are exempt from stamp duty
«esclusivamente ai fini dell'utilizzo in uno Stato estero». -/
def certificatoCameraleEsente (usoEsclusivoAllEstero : Bool) : Bool := usoEsclusivoAllEstero

/-! ## Art. 183 — Start-up turismo -/

/-- @fonte tu_registro 183 1
Companies of D.L. 83/2014 art. 11-bis c. 2 set up by natural persons all under
40 at incorporation are exempt from registration tax, State fees and
government concession taxes. -/
def startupTurismoEsente (requisitoArt11bis : Bool) (etaSoci : List Nat) : Bool :=
  requisitoArt11bis && !etaSoci.isEmpty && etaSoci.all (· < 40)

/-! ## Art. 184 — Immobili strumentali nella cessione d'azienda -/

/-- @fonte tu_registro 184 1
Transfer of a business with continuation and same employment: business
immovables not usable otherwise without radical change pay registration,
mortgage and cadastral taxes «nella misura fissa di euro 200 ciascuna»;
ordinary taxes if within five years the activity stops or they are
transferred. Returns total tax. -/
def impostaImmobiliStrumentaliAzienda (continuazioneEOccupazione nonRiconvertibile : Bool)
    (anniPrimaDiCessazioneOTrasferimento : Option Nat) (ordinarie : Euro) : Euro :=
  if continuazioneEOccupazione && nonRiconvertibile then
    match anniPrimaDiCessazioneOTrasferimento with
    | some n => if n < 5 then ordinarie else 3 * 20000
    | none => 3 * 20000
  else ordinarie

/-! ## Art. 185 — Residenze universitarie -/

/-- @fonte tu_registro 185 1
Acts on student housing linked to proposals funded under D.L. 144/2022 art. 25
are exempt from stamp and registration taxes; the relief is lost if the works
are not carried out within the terms (besides art. 25 c. 6 forfeiture). -/
def esenteResidenzeUniversitarie (propostaAmmessa interventiRealizzatiNeiTermini decadenzaArt25c6 : Bool) : Bool :=
  propostaAmmessa && interventiRealizzatiNeiTermini && !decadenzaArt25c6

/-! ## Art. 186 — Gratuità del giudizio -/

/-- Kinds of proceedings, for art. 186. -/
inductive Procedimento186
  | lavoroOPubblicoImpiego | conciliazioneLavoro | previdenzaAssistenza
  /-- c. 2: enforcement of those judgments, and recovery of employment credits in
  insolvency procedures -/
  | esecuzioneOCreditiLavoroConcorsuali
  /-- c. 3: c.p.c. artt. 618-bis, 825, 826 -/
  | art618bis825826
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_registro 186 1
Employment, public-employment, labour conciliation and compulsory social
security disputes are exempt, without value limit, from stamp, registration
and any fee, save D.P.R. 115/2002 art. 9 c. 1-bis. -/
def esenteGiudizioLavoro : Procedimento186 → Bool
  | .altro => false
  | _ => true

/-- @fonte tu_registro 186 2
Likewise exempt: enforcement of judgments in those cases and recovery of
employment credits in insolvency procedures. -/
theorem esecuzioneEsente : esenteGiudizioLavoro .esecuzioneOCreditiLavoroConcorsuali = true := rfl

/-- @fonte tu_registro 186 3
C. 1 applies to the procedures of c.p.c. artt. 618-bis, 825 and 826. -/
theorem procedureCpc : esenteGiudizioLavoro .art618bis825826 = true := rfl

/-! ## Art. 187 — Fondi pensione -/

/-- @fonte tu_registro 187 1
Creation, transformation, spin-off and merger of pension funds pay
registration, mortgage and cadastral taxes «nella misura fissa di 200 euro per
ciascuna di esse». -/
def impostaOperazioneFondiPensione : Euro := 3 * 20000

/-! ## Art. 188 — Cambiali finanziarie -/

/-- @fonte tu_registro 188 1
Bills under L. 43/1994 art. 1-bis are exempt from stamp duty, remaining
enforceable titles. -/
def cambialeFinanziaria (art1bis : Bool) : Bool × Bool := (art1bis, true)   -- (esente, esecutiva)

/-! ## Art. 189 — Patrimonio immobiliare dei comuni -/

/-- @fonte tu_registro 189 1
Operations, acts, contributions and transfers of municipal immovables
(including D.L. 351/2001 securitizations) in favour of foundations,
securitization companies or recognized associations are exempt from
registration, stamp, mortgage, cadastral and every other indirect tax or fee. -/
def esenteValorizzazioneComunale (immobileComunale beneficiarioAmmesso : Bool) : Bool :=
  immobileComunale && beneficiarioAmmesso

/-! ## Art. 190 — Dismissione di immobili dello Stato -/

/-- @fonte tu_registro 190 1
Sales and exchanges under D.L. 203/2005 art. 11-quinquies c. 1 or otherwise
linked to the disposal of State property: art. 189 applies. -/
def esenteDismissioneStato (attoArt11quinquiesODismissione : Bool) : Bool :=
  esenteValorizzazioneComunale true attoArt11quinquiesODismissione

end LeanLeggi.Codice.Registro
