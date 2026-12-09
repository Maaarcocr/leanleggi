import LeanLeggi.Codice.Iva.Art024_033
/-!
# TU IVA (D.Lgs. 10/2026), artt. 34–38: aliquote, operazioni esenti
-/
namespace LeanLeggi.Codice.Iva
open LeanLeggi.Codice

/-! ## Art. 34 — Aliquote -/

/-- Where a good or service sits in the annexed tables. -/
inductive Tabella
  | aParteII | aParteIII | aParteIV
  /-- table B (always ordinary rate, art. 35 c. 1 e)) -/
  | b
  | nessuna
  deriving DecidableEq, Repr

/-- @fonte tu_iva 34 1
«L'aliquota dell'imposta è stabilita nella misura del 22 per cento della base
imponibile dell'operazione.» -/
def aliquotaOrdinaria : Int := 22

/-- @fonte tu_iva 34 2
Reduced rates of 4, 5 and 10 % for table A parts II, III, IV, save art. 133
(agricultural compensation scheme, outside this range). -/
def aliquota : Tabella → Int
  | .aParteII => 4
  | .aParteIII => 5
  | .aParteIV => 10
  | .b | .nessuna => aliquotaOrdinaria

theorem aliquote_ex : aliquota .aParteII = 4 ∧ aliquota .aParteIV = 10 ∧ aliquota .nessuna = 22 :=
  by decide

/-- @fonte tu_iva 34 3
Works contracts producing goods, and finance leases or hire: the rate that
would apply to the supply of the goods produced or leased. -/
def aliquotaServizioSuBeni (tabellaBeni : Tabella) : Int := aliquota tabellaBeni

/-- @fonte tu_iva 34 4
Intra-EU acquisitions: the rate of the goods, under cc. 1–3. -/
def aliquotaAcquistoIntra (tabellaBeni : Tabella) : Int := aliquota tabellaBeni

/-! ## Art. 35 — Casi particolari -/

/-- Goods of art. 35 c. 1 always at the ordinary rate. -/
inductive BeneOrdinario
  | a_sutureChirurgiche3006_10
  | b_integratoriIdroSalini
  | c_acqueMineraliBirra
  | d_alimentiCaniGatti
  | e_tabellaB
  | f_acciaiEdilizia
  deriving DecidableEq, Repr

/-- @fonte tu_iva 35 1
a)–f) «Sono assoggettate, tra le altre, all'aliquota ordinaria», d) even if
listed in table A, part II, n. 18. -/
def aliquotaBeneOrdinario (_ : BeneOrdinario) : Int := aliquotaOrdinaria

/-- Rate of a good taking art. 35 c. 1 over the tables. -/
def aliquotaEffettiva (t : Tabella) (ordinarioArt35 : Option BeneOrdinario) : Int :=
  match ordinarioArt35 with
  | some b => aliquotaBeneOrdinario b
  | none => aliquota t

/-- Facts for the racehorse list of art. 35 c. 2. -/
structure ScuderiaCorse where
  /-- racehorses owned or managed, used regularly in trot, gallop, steeplechase
  races organised by the Ministry -/
  cavalliImpiegati : Nat
  /-- applied for the list by December of year `anno` -/
  iscrittoEntroDicembre : Bool
  /-- the Ministry has verified the requirements persist -/
  requisitiPermangono : Bool

/-- @fonte tu_iva 35 2
Owners or managers of «almeno cinque cavalli da corsa» may enrol by December
in the Ministry's list; for those enrolled, in the following year IVA applies
to prize money at the ordinary rate. Returns the rate on prizes next year
(`none` = this rule does not apply). -/
def aliquotaPremiCorse (s : ScuderiaCorse) : Option Int :=
  if s.cavalliImpiegati ≥ 5 && s.iscrittoEntroDicembre && s.requisitiPermangono then
    some aliquotaOrdinaria else none

/-- @fonte tu_iva 35 3
The 4 % rate of table A, part II, n. 33 applies only under the conditions set
by ministerial decree; otherwise the ordinary rate.
@parziale the conditions themselves are in the decree -/
def aliquotaTabAII33 (condizioniDMRispettate : Bool) : Int :=
  if condizioniDMRispettate then 4 else aliquotaOrdinaria

/-- @fonte tu_iva 35 4
For the recovery works of table A part IV n. 121, the 10 % rate applies to the
«significant» goods (listed by decree) only up to the value of the service net
of those goods; the excess is at 22 %. Returns the tax on the significant goods. -/
def impostaBeniSignificativi (valorePrestazione valoreBeniSignificativi : Euro) : Euro :=
  let quotaAgevolata := min valoreBeniSignificativi (valorePrestazione - valoreBeniSignificativi)
  let quotaAgevolata := max 0 quotaAgevolata
  imposta quotaAgevolata 10 + imposta (valoreBeniSignificativi - quotaAgevolata) aliquotaOrdinaria

theorem beniSignificativi_ex : impostaBeniSignificativi 1000000 600000 = 40000 + 44000 := by decide

/-!
@nonnormativo tu_iva 35 5 pure delegation to a ministerial decree of the criteria for table A, part II, n. 24, third and fourth periods
-/

/-! ## Art. 36 — Gas naturale per usi domestici -/

/-- @fonte tu_iva 36 1
Excise and IVA rates on household gas apply per supply contract, whatever the
number of dwellings, also for «il limite di 480 metri cubi annui» of table A,
part IV, n. 107. Returns the cubic metres at the reduced rate for a contract. -/
def mcAgevolatiPerContratto (consumoAnnuoMc : Nat) (_unitaImmobiliari : Nat) : Nat :=
  min consumoAnnuoMc 480

/-! ## Art. 37 — Operazioni esenti -/

/-- @fonte tu_iva 37 1 a
Credit and finance: granting, negotiating and managing credit by the grantor,
financing, guarantees, payment deferrals, deposits, current accounts,
payments, transfers, cheques and bills, management of investment funds, pension
funds (d.lgs. 252/2005) and PEPP, BancoPosta — «ad eccezione del recupero di
crediti». -/
def esenteA (operazioneFinanziaria recuperoCrediti : Bool) : Bool :=
  operazioneFinanziaria && !recuperoCrediti

/-- @fonte tu_iva 37 1 b
Insurance, reinsurance and annuities are exempt. -/
def esenteB (assicurazione : Bool) : Bool := assicurazione

/-- @fonte tu_iva 37 1 c
Foreign legal-tender currency and foreign-currency credits, including
exchange-risk hedging, except collectors' notes and coins. -/
def esenteC (valuta daCollezione : Bool) : Bool := valuta && !daCollezione

/-- @fonte tu_iva 37 1 d
Shares, bonds, securities and other financial instruments (including forwards,
swaps and options listed), except custody, administration and individual
portfolio management. -/
def esenteD (titoliOStrumenti custodiaAmministrazioneGestione : Bool) : Bool :=
  titoliOStrumenti && !custodiaAmministrazioneGestione

/-- @fonte tu_iva 37 1 e
Tax payments made by banks for taxpayers under specific laws are exempt. -/
def esenteE (versamentoImposteBanca : Bool) : Bool := versamentoImposteBanca

/-- @fonte tu_iva 37 1 f
State lotto, lotteries, skill games and pools, totalisators and betting (d.m.
16 Nov 1955), including collection of bets; c. 5 extends it to collection by
art. 110 c. 6 TULPS machines, also between network concessionaires and their
collectors. -/
def esenteF (giocoRiservatoStato raccoltaApparecchi110c6 : Bool) : Bool :=
  giocoRiservatoStato || raccoltaApparecchi110c6

/-- @fonte tu_iva 37 1 g
Other betting, authorised casinos and authorised local lotteries are exempt. -/
def esenteG (scommesseOCasinoOSorteLocale : Bool) : Bool := scommesseOCasinoOSorteLocale

/-- Kinds of immovable for art. 37 c. 1 h)–l). -/
inductive Immobile
  | terrenoAgricoloOAzienda
  /-- land not for parking, without building designation in planning -/
  | areaNonEdificabile
  | areaParcheggio
  | fabbricatoAbitativo
  /-- social housing (d.m. 22 Apr 2008) -/
  | alloggioSociale
  /-- instrumental by nature: not usable otherwise without radical change -/
  | strumentalePerNatura
  deriving DecidableEq, Repr

/-- Facts on a building operation. -/
structure FattiImmobile where
  tipo : Immobile
  /-- the operator built it or carried out works under art. 3 c. 1 c), d), f)
  d.P.R. 380/2001 (also via contractors) -/
  impresaCostruttriceORistrutturatrice : Bool
  /-- years from completion of construction or works to the supply -/
  anniDaUltimazione : Nat
  /-- the deed states the option for taxation -/
  opzione : Bool

/-- @fonte tu_iva 37 1 h
Leases of farmland and farms, non-building non-parking land and buildings
(with appurtenances) are exempt, except, with an express option in the deed,
residential buildings let by their builder/renovator, social housing, and
instrumental buildings by nature. -/
def locazioneEsente (f : FattiImmobile) : Bool :=
  match f.tipo with
  | .areaParcheggio => false
  | .terrenoAgricoloOAzienda | .areaNonEdificabile => true
  | .fabbricatoAbitativo => !(f.impresaCostruttriceORistrutturatrice && f.opzione)
  | .alloggioSociale | .strumentalePerNatura => !f.opzione

/-- @fonte tu_iva 37 1 i
Supplies of buildings other than l) are exempt, except those by the
builder/renovator within five years of completion, or later with an express
option, and social housing with an option. -/
def cessioneAbitativaEsente (f : FattiImmobile) : Bool :=
  match f.tipo with
  | .fabbricatoAbitativo =>
      !(f.impresaCostruttriceORistrutturatrice && (f.anniDaUltimazione < 5 || f.opzione))
  | .alloggioSociale =>
      !(f.opzione || (f.impresaCostruttriceORistrutturatrice && f.anniDaUltimazione < 5))
  | _ => false

/-- @fonte tu_iva 37 1 l
Supplies of instrumental buildings by nature are exempt, except by the
builder/renovator within five years and those with an option in the deed
(by any supplier). -/
def cessioneStrumentaleEsente (f : FattiImmobile) : Bool :=
  f.tipo == .strumentalePerNatura &&
    !(f.impresaCostruttriceORistrutturatrice && f.anniDaUltimazione < 5) && !f.opzione

theorem cessione_5anni :
    cessioneAbitativaEsente ⟨.fabbricatoAbitativo, true, 4, false⟩ = false ∧
    cessioneAbitativaEsente ⟨.fabbricatoAbitativo, true, 5, false⟩ = true := by decide

/-- @fonte tu_iva 37 1 m
Agency, brokerage and intermediation on a)–g), and on gold and foreign
currency with the Banca d'Italia (art. 3 c. 6 b)), are exempt. -/
def esenteM (intermediazioneSuAG intermediazioneOroValuteBancaItalia : Bool) : Bool :=
  intermediazioneSuAG || intermediazioneOroValuteBancaItalia

/-- Forms of investment gold. -/
inductive FormaOro
  /-- bars or wafers: weight in milligrams, purity in thousandths -/
  | lingotto (pesoMg : Nat) (purezza : Nat) (pesoAccettatoMercato : Bool)
  /-- coins: purity, year minted, legal tender in country of origin,
  usual price and gold market value -/
  | moneta (purezza annoConio : Nat) (corsoLegale : Bool) (prezzo valoreOro : Euro)

/-- @fonte tu_iva 37 1 n
«oro da investimento»: 1) bars or wafers of weight accepted by the market,
«comunque superiore ad 1 grammo», purity ≥ 995/1000; 2) coins of purity ≥
900/1000, minted after 1800, legal tender in the country of origin, usually
sold at no more than 80 % above the gold value (listed or not). -/
def oroDaInvestimento : FormaOro → Bool
  | .lingotto peso pur accettato => accettato && peso > 1000 && pur ≥ 995
  | .moneta pur anno corso prezzo valore =>
      pur ≥ 900 && anno > 1800 && corso && prezzo * 100 ≤ valore * 180

/-- @fonte tu_iva 37 1 n
Supplies of investment gold (also certificates, unallocated, metal accounts),
the art. 76 c. 1 g), h) TUIR operations on it and related intermediation are
exempt, unless a producer, transformer or trader has opted for taxation
(d.P.R. 442/1997, also per supply); intermediaries may opt if the supplier did. -/
def oroEsente (oro : FormaOro) (cedenteQualificatoConOpzione : Bool) : Bool :=
  oroDaInvestimento oro && !cedenteQualificatoConOpzione

/-- A Third-sector entity qualifies for the exemptions of art. 37 c. 1 o), u),
v), ee) unless it is a social enterprise in one of the company forms of book V,
title V, of the civil code («escluse le imprese sociali costituite nelle forme
di cui al libro V, titolo V, del codice civile»). -/
def etsQualificato (ets impresaSocialeSocietaria : Bool) : Bool :=
  ets && !impresaSocialeSocietaria

/-- Recipients of free supplies under art. 37 c. 1 o). -/
inductive DestinatarioO
  | entePubblico
  /-- recognised association or foundation; `soloFinalitaElencate` = its aims
  are exclusively welfare, charity, education, instruction, study or research -/
  | associazioneOFondazioneRiconosciuta (soloFinalitaElencate : Bool)
  /-- Third-sector entity; `impresaSocialeSocietaria` as in `etsQualificato` -/
  | ets (impresaSocialeSocietaria : Bool)
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_iva 37 1 o
Free supplies (art. 5 c. 2 d)) to public bodies, recognised associations or
foundations «aventi esclusivamente finalità di assistenza, beneficenza,
educazione, istruzione, studio o ricerca scientifica», and to Third-sector
entities (not company-form social enterprises). -/
def esenteO (cessioneGratuita : Bool) (d : DestinatarioO) : Bool :=
  cessioneGratuita &&
    match d with
    | .entePubblico => true
    | .associazioneOFondazioneRiconosciuta f => f
    | .ets s => etsQualificato true s
    | .altro => false

/-- @fonte tu_iva 37 1 p
Free supplies to populations hit by declared natural disasters (l. 996/1970,
d.lgs. 1/2018). -/
def esenteP (cessioneGratuita calamitaDichiarata : Bool) : Bool :=
  cessioneGratuita && calamitaDichiarata

/-- @fonte tu_iva 37 1 q
Urban passenger transport by taxi: within one municipality or between
municipalities «non distanti tra loro oltre cinquanta chilometri». -/
def esenteQ (veicoloDaPiazza stessoComune : Bool) (distanzaKm : Nat) : Bool :=
  veicoloDaPiazza && (stessoComune || distanzaKm ≤ 50)

/-- @fonte tu_iva 37 1 r
Transport of sick or injured persons in equipped vehicles by authorised firms
and Third-sector entities. -/
def esenteR (veicoloAttrezzato autorizzatoOETS : Bool) : Bool := veicoloAttrezzato && autorizzatoOETS

/-- @fonte tu_iva 37 1 s
Universal postal service (and ancillary supplies) by the obliged providers,
except services under individually negotiated terms. -/
def esenteS (servizioUniversale soggettoObbligato negoziatoIndividualmente : Bool) : Bool :=
  servizioUniversale && soggettoObbligato && !negoziatoIndividualmente

/-- Facts on a health service. -/
structure PrestazioneSanitaria where
  /-- diagnosis, cure, rehabilitation by a supervised health profession
  (art. 99 TULS) or one listed by ministerial decree -/
  professioneSanitaria : Bool
  /-- cosmetic surgery (art. 38) -/
  chirurgiaEstetica : Bool := false
  /-- art. 38: medical certificate of therapeutic purpose -/
  attestazioneTerapeutica : Bool := false

/-- @fonte tu_iva 37 1 t
Health services of diagnosis, cure, rehabilitation by supervised professions
are exempt; also as part of a hospital stay by a non-u) provider buying them
from a third party under this exemption, up to the price paid to the third
party. Returns the exempt amount of the stay. -/
def esenteT (p : PrestazioneSanitaria) : Bool :=
  p.professioneSanitaria && (!p.chirurgiaEstetica || p.attestazioneTerapeutica)

def quotaRicoveroEsente (corrispettivoRicovero corrispettivoAlTerzo : Euro) (acquistoEsenteT : Bool)
    (erogatoreLetteraU : Bool := false) : Euro :=
  if acquistoEsenteT && !erogatoreLetteraU then min corrispettivoRicovero corrispettivoAlTerzo else 0

/-- Providers of hospitalisation and care under art. 37 c. 1 u). -/
inductive ErogatoreU
  | enteOspedaliero
  /-- clinic or nursing home; `convenzionata` = under agreement with the SSN -/
  | clinicaOCasaDiCura (convenzionata : Bool)
  /-- mutual-aid society; `personalitaGiuridica` = it has legal personality -/
  | societaMutuoSoccorso (personalitaGiuridica : Bool)
  | ets (impresaSocialeSocietaria : Bool)
  /-- spa establishment (only for «prestazioni di cura») -/
  | stabilimentoTermale
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_iva 37 1 u
Hospitalisation and care («ricovero e cura», including medicines, medical
devices and board) by hospitals, contracted clinics and nursing homes,
mutual-aid societies with legal personality, Third-sector entities (not
company-form social enterprises); and care services («prestazioni di cura»)
by spa establishments. -/
def esenteU (e : ErogatoreU) (ricoveroECura prestazioneDiCura : Bool) : Bool :=
  match e with
  | .enteOspedaliero => ricoveroECura
  | .clinicaOCasaDiCura c => c && ricoveroECura
  | .societaMutuoSoccorso p => p && ricoveroECura
  | .ets s => etsQualificato true s && ricoveroECura
  | .stabilimentoTermale => prestazioneDiCura
  | .altro => false

/-- @fonte tu_iva 37 1 v
Education and training by publicly recognised schools or Third-sector
entities, incl. board, lodging and books from annexed institutions, and private
lessons on school/university subjects; not driving lessons for B and C1
licences. c. 6 extends it to university colleges (l. 296/2006 c. 603). -/
def esenteV (prestazioneEducativaODidattica istitutoRiconosciutoPA ets impresaSocialeSocietaria
    lezionePrivataMaterieScolastiche scuolaGuidaBC1 collegioUniversitario : Bool) : Bool :=
  ((prestazioneEducativaODidattica &&
      (istitutoRiconosciutoPA || etsQualificato ets impresaSocialeSocietaria || collegioUniversitario)) ||
    lezionePrivataMaterieScolastiche) &&
    !scuolaGuidaBC1

/-- The remaining unconditional exemptions of art. 37 c. 1. -/
inductive EsenzioneSemplice
  /-- z) orphanages, nurseries, old people's homes, holiday camps, youth hostels -/
  | z_assistenzaResidenziale
  /-- aa) libraries, museums, galleries, monuments, parks, gardens, zoos -/
  | aa_musei
  /-- bb) welfare and social-security services for staff -/
  | bb_previdenzaDipendenti
  /-- cc) human organs, blood, milk and plasma -/
  | cc_organiSangue
  /-- dd) funeral services -/
  | dd_pompeFunebri
  /-- ee) socio-health care for the listed vulnerable groups by qualified bodies -/
  | ee_socioSanitarie
  /-- ff) compagnie barracellari -/
  | ff_barracelli
  /-- hh) imports of fresh fish by sea-fishing firms in ports, before delivery -/
  | hh_pescaPorti
  deriving DecidableEq, Repr

/-- @fonte tu_iva 37 1 z
Orphanages, nurseries, care homes, holiday camps, youth hostels (all.1 d.lgs.
79/2011), including food, clothes, medicines and ancillary services. -/
def esenteZ : EsenzioneSemplice := .z_assistenzaResidenziale
/-- @fonte tu_iva 37 1 aa
Libraries, record libraries, visits to museums, galleries, monuments, villas,
parks, botanical and zoological gardens. -/
def esenteAA : EsenzioneSemplice := .aa_musei
/-- @fonte tu_iva 37 1 bb
Social-security and welfare services for employees. -/
def esenteBB : EsenzioneSemplice := .bb_previdenzaDipendenti
/-- @fonte tu_iva 37 1 cc
Supplies of human organs, blood and milk and blood plasma. -/
def esenteCC : EsenzioneSemplice := .cc_organiSangue
/-- @fonte tu_iva 37 1 dd
Funeral-service supplies. -/
def esenteDD : EsenzioneSemplice := .dd_pompeFunebri

/-- @fonte tu_iva 37 1 ee
Socio-health, home or out-patient, community care for the elderly, disabled,
addicts, AIDS patients, minors, migrants, homeless, asylum seekers, prisoners,
trafficked women, by public-law bodies, recognised health institutions (art. 41
l. 833/1978), social-welfare bodies or Third-sector entities (not
company-form social enterprises). -/
def esenteEE (destinatarioElencato : Bool) (organismoDirittoPubblico istituzioneSanitariaArt41
    enteAssistenzaSociale ets impresaSocialeSocietaria : Bool) : Bool :=
  destinatarioElencato &&
    (organismoDirittoPubblico || istituzioneSanitariaArt41 || enteAssistenzaSociale ||
      etsQualificato ets impresaSocialeSocietaria)

/-- @fonte tu_iva 37 1 ff
Services of the compagnie barracellari. -/
def esenteFF : EsenzioneSemplice := .ff_barracelli

/-- @fonte tu_iva 37 1 gg
Supplies of goods bought or imported without full deduction under artt. 56,
58 and 59 are exempt. -/
def esenteGG (detrazioneTotaleSpettata : Bool) : Bool := !detrazioneTotaleSpettata

/-- @fonte tu_iva 37 1 hh
Imports into ports by sea-fishing firms of their catch, fresh or preserved for
sale, before any delivery. -/
def esenteHH (impresaPesca inPorto primaDiConsegna : Bool) : Bool :=
  impresaPesca && inPorto && primaDiConsegna

/-- @fonte tu_iva 37 2
Services by consortia (incl. consortium companies and cooperatives) to members
«costituiti tra soggetti» whose deduction percentage (art. 57, also via art.
94) was «non superiore al 10 per cento» in the previous three calendar years
(one list of three yearly percentages per member), if the fees do not exceed
the attributable costs. -/
def consorzioEsente (percentualiTriennioSoci : List (List Nat)) (corrispettivi costi : Euro) : Bool :=
  percentualiTriennioSoci.all (fun p => p.length == 3 && p.all (· ≤ 10)) && corrispettivi ≤ costi

/-- @fonte tu_iva 37 3
Supplies to a platform deemed buyer and reseller under art. 7 c. 1 a) are
exempt. -/
def esenteVersoPiattaforma (piattaformaArt7c1a : Bool) : Bool := piattaformaArt7c1a

/-- @fonte tu_iva 37 4
Payments by public bodies for staff training courses are «in ogni caso»
consideration for exempt services. -/
def corsiEntiPubbliciRegime : Regime := .esente

/-- @fonte tu_iva 37 5
The f) exemption covers bet collection by art. 110 c. 6 TULPS gaming machines,
also between network concessionaires and their third-party collectors
(applied in `esenteF`). -/
def esenteRaccoltaApparecchi (raccoltaApparecchi110c6 : Bool) : Bool := esenteF false raccoltaApparecchi110c6

/-- @fonte tu_iva 37 6
University colleges (art. 1 c. 603 l. 296/2006) get the v) exemption. -/
def esenteCollegioUniversitario : Bool := esenteV true false false false false false true

/-- @fonte tu_iva 37 7
Specific forensic-medicine services are under the ordinary regime from the
2005 tax period. -/
def regimeMedicinaLegale (periodo : Nat) (esenteAltrimenti : Bool) : Regime :=
  if periodo ≥ 2005 then .imponibile else if esenteAltrimenti then .esente else .imponibile

/-! ## Art. 38 — Chirurgia estetica -/

/-- @fonte tu_iva 38 1
From the entry into force of l. 191/2023, cosmetic surgery is exempt under 37
c. 1 t) only if a medical certificate attests its therapeutic purpose
(diagnose or cure illness, protect or restore health, also psycho-physical).
`dopoL191` = the service is after that date. -/
def chirurgiaEsteticaEsente (dopoL191 attestazione : Bool) (finalitaTerapeutica : Bool) : Bool :=
  if dopoL191 then finalitaTerapeutica && attestazione else finalitaTerapeutica

/-- @fonte tu_iva 38 2
Taxpayers' past behaviour for services before l. 191/2023 is safeguarded
(no recovery); «Non si fa luogo a rimborsi di imposta». Returns (recovery
allowed, refund allowed). -/
def salvezzaComportamenti (anterioreL191 : Bool) : Bool × Bool :=
  (!anterioreL191, false)

end LeanLeggi.Codice.Iva
