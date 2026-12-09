import LeanLeggi.Codice.ImposteRedditi.Art019_026
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 27–45
Redditi fondiari: terreni (dominicale, agrario) e fabbricati.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteA
set_option linter.constructorNameAsVariable false
open LeanLeggi.Codice

/-! ## Art. 27 — Redditi fondiari -/

/-- @fonte tu_imposte_redditi 27 1
«Sono redditi fondiari quelli inerenti ai terreni e ai fabbricati situati nel
territorio dello Stato che sono o devono essere iscritti, con attribuzione di
rendita, nel catasto dei terreni o nel catasto edilizio urbano.» -/
def fondiario (inItalia iscrittoOIscrivibileConRendita : Bool) : Bool :=
  inItalia && iscrittoOIscrivibileConRendita

/-- @fonte tu_imposte_redditi 27 2
«I redditi fondiari si distinguono in redditi dominicali dei terreni, redditi
agrari e redditi dei fabbricati.» -/
inductive TipoFondiario | dominicale | agrario | fabbricati
  deriving DecidableEq, Repr

/-! ## Art. 28 — Imputazione dei redditi fondiari -/

/-- Titles of possession. -/
inductive TitoloPossesso | proprieta | enfiteusi | usufrutto | altroDirittoReale | nessuno
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 28 1
First period: land and building income goes, whether received or not, to
whoever holds the property by ownership, emphyteusis, usufruct or other real
right (save art. 32), for the period of possession. -/
def imputabileAlPossessore (t : TitoloPossesso) : Bool := t != .nessuno

/-- @fonte tu_imposte_redditi 28 1
Second to fourth periods: unpaid residential rents do not count if the
non-payment is proved by an eviction notice for arrears or an injunction;
rents later collected are taxed under art. 23 as art. 19 c. 1 q) income;
taxes paid on rents found unpaid in the eviction-validation proceedings give
an equal tax credit. -/
def canoneConcorre (abitativo percepito sfrattoOIngiunzione : Bool) : Bool :=
  !(abitativo && !percepito && sfrattoOIngiunzione)

def creditoCanoniNonPercepiti (impostaVersataSuCanoni : Euro) (accertatoInConvalida : Bool) : Euro :=
  if accertatoInConvalida then impostaVersataSuCanoni else 0

/-- @fonte tu_imposte_redditi 28 2
Co-ownership or several real rights: each for the part matching his right. -/
def quotaDiritto (reddito : Euro) (q : Quota) : Euro := applicaQuota reddito q

/-- @fonte tu_imposte_redditi 28 3
Possession transferred during the period: each in proportion to the length
of his possession. -/
def quotaDurata (reddito : Euro) (giorniPossesso giorniAnno : Int) : Euro :=
  proRata reddito giorniPossesso giorniAnno

/-! ## Art. 29 — Reddito dominicale -/

/-- @fonte tu_imposte_redditi 29 1
The dominical income is the landowner's part of the average ordinary income
obtainable from the land through the agricultural activities of art. 34
(determined by the tariffs of art. 30). -/
def partedominicale (redditoMedioOrdinario quotaAgrario : Euro) : Euro :=
  redditoMedioOrdinario - quotaAgrario

/-- Why a plot produces no dominical/agrarian income (art. 29 c. 2). -/
structure UsoTerreno where
  pertinenzaFabbricatoUrbano : Bool
  affittoUsiNonAgricoli : Bool
  /-- held by an snc/sas or a non-resident's PE (art. 64 c. 2 c)) -/
  redditoImpresaArt64c2c : Bool

/-- @fonte tu_imposte_redditi 29 2
Not productive of dominical income: appurtenances of urban buildings, land
let for non-agricultural uses, land producing business income under art. 64
c. 2 c). -/
def produceDominicale (u : UsoTerreno) : Bool :=
  !(u.pertinenzaFabbricatoUrbano || u.affittoUsiNonAgricoli || u.redditoImpresaArt64c2c)

/-! ## Art. 30 — Determinazione del reddito dominicale -/

/-- A plot: surface (in ares or any unit the tariff uses) and tariff. -/
structure Particella where
  superficie : Int
  /-- tariff per unit of surface for its quality and class (cents) -/
  tariffa : Euro

/-- @fonte tu_imposte_redditi 30 1
«Il reddito dominicale e' determinato mediante l'applicazione di tariffe
d'estimo … per ciascuna qualita' e classe di terreno.» -/
def redditoDaTariffe (ps : List Particella) : Euro := somma (ps.map fun p => p.superficie * p.tariffa)

/-- @fonte tu_imposte_redditi 30 2
Tariffs are revised when changes in quantities and prices or in farm
organisation require it, «e comunque ogni dieci anni». -/
def revisioneDovuta (esigenza : Bool) (anniDallUltima : Nat) : Bool := esigenza || anniDallUltima ≥ 10

/-- @fonte tu_imposte_redditi 30 3
The revision is ordered by ministerial decree after the opinion of the
central census commission, of office or on request of the municipalities,
also by zone, quality and class; the offices must first hear the
municipalities. -/
def revisioneValida (decretoMinistro parereCommissioneCentrale comuniSentiti : Bool) : Bool :=
  decretoMinistro && parereCommissioneCentrale && comuniSentiti

/-- @fonte tu_imposte_redditi 30 4
Changes take effect from the year after the GU publication of the new
tariffs. -/
def decorrenzaRevisione (annoPubblicazione : Anno) : Anno := annoPubblicazione + 1

/-- @fonte tu_imposte_redditi 30 5
Greenhouses and mushroom growing, with no matching cadastral quality: the
highest tariff in force in the province. -/
def tariffaSerra (tariffaQualita : Option Euro) (tariffaMaxProvincia : Euro) : Euro :=
  tariffaQualita.getD tariffaMaxProvincia

/-- @fonte tu_imposte_redditi 30 6
Until the decree of art. 34 c. 4, crops grown in buildings of art. 34 c. 2
c): plot surface × highest provincial tariff «incrementata del 400 per
cento» (i.e. × 5). -/
def dominicaleVegetaliFabbricati (superficieParticella : Int) (tariffaMaxProvincia : Euro) : Euro :=
  superficieParticella * (tariffaMaxProvincia * 5)

/-- @fonte tu_imposte_redditi 30 7
That dominical income is not below the rendita catastale of the building. -/
def dominicaleMinimo (dominicale renditaImmobile : Euro) : Euro := max dominicale renditaImmobile

/-- @fonte tu_imposte_redditi 30 8
Aquaculture on water surfaces by non-commercial-company farmers, with no
matching quality: from the period in course at 1 Jan 2006, dominical and
agrarian income use the highest first-class arable tariff of the province
(of the facing province for sea farming). -/
def tariffaAcquacoltura (societaCommerciale : Bool) (tariffaQualita : Option Euro) (tariffaMaxSeminativo1 : Euro) : Option Euro :=
  if societaCommerciale then none else some (tariffaQualita.getD tariffaMaxSeminativo1)

/-! ## Art. 31 — Variazioni del reddito dominicale -/

/-- Events affecting land income. -/
inductive EventoColtura
  | colturaMaggioreReddito
  | colturaMinoreReddito
  /-- loss of productive capacity by exhaustion, force majeure or plant
  diseases/pests -/
  | perditaCapacitaProduttiva
  | deterioramentoIntenzionale
  | circostanzaTransitoria
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 31 1
Replacing the recorded crop with one of higher income increases the
dominical income. -/
def variazioneInAumento (e : EventoColtura) : Bool := e = .colturaMaggioreReddito

/-- @fonte tu_imposte_redditi 31 2
Decreases: a) replacement with a crop of lower income; b) loss of
productive capacity by natural exhaustion, force majeure, plant diseases or
pests, even without change of crop. -/
def variazioneInDiminuzione (e : EventoColtura) : Bool :=
  e = .colturaMinoreReddito || e = .perditaCapacitaProduttiva

/-- @fonte tu_imposte_redditi 31 3
Intentional deterioration and transient circumstances are ignored. -/
def variazioneRilevante (e : EventoColtura) : Bool :=
  e != .deterioramentoIntenzionale && e != .circostanzaTransitoria

/-- @fonte tu_imposte_redditi 31 4
Variations lead to reclassing; if no quality or class in the municipality
fits, the closest tariffs of the same crop elsewhere in comparable
conditions; for large plots or very divergent yields, new qualities and
classes. Returns the tariff applied, or `none` when a new class must be
created. -/
def tariffaRiclassamento (classeEsistente : Option Euro) (tariffaPiuProssimaAltroComune : Option Euro)
    (rilevanteEstensioneODivergenza : Bool) : Option Euro :=
  if rilevanteEstensioneODivergenza then none
  else classeEsistente <|> tariffaPiuProssimaAltroComune

/-- @fonte tu_imposte_redditi 31 5
Permanent changes across municipalities: new qualities and classes «in ogni
tempo» by ministerial decree, on request of the local commission or of
office, always after the central commission's opinion. -/
def nuoveClassiValide (decreto parereCentrale : Bool) : Bool := decreto && parereCentrale

/-! ## Art. 32 — Denuncia e decorrenza delle variazioni -/

/-- @fonte tu_imposte_redditi 32 1
Variations of art. 31 cc. 1–2 are to be reported to the Agenzia, stating the
cadastral holder and plots, with the graphic split for parts of plots. -/
def denunciaCompleta (dittaEParticelle porzioneParticella dimostrazioneGrafica : Bool) : Bool :=
  dittaEParticelle && (!porzioneParticella || dimostrazioneGrafica)

/-- @fonte tu_imposte_redditi 32 2
Increases must be reported by 31 January of the year after the facts and
take effect «da tale anno» (read: that following year).
@parziale «tale anno» could also be the year of the facts -/
def decorrenzaAumento (annoFatti : Anno) : Anno := annoFatti + 1

def termineDenunciaAumento (annoFatti : Anno) : Anno × Nat × Nat := (annoFatti + 1, 1, 31)

/-- @fonte tu_imposte_redditi 32 3
Decreases take effect from the year of the facts if reported by 31 January
of the next year; otherwise from the year of the report. -/
def decorrenzaDiminuzione (annoFatti annoDenuncia : Anno) (entro31GennaioAnnoSuccessivo : Bool) : Anno :=
  if entro31GennaioAnnoSuccessivo then annoFatti else annoDenuncia

/-- @fonte tu_imposte_redditi 32 4
Variations of art. 31 c. 5 take effect from the year after the decree's GU
publication. -/
def decorrenzaDecretoClassi (annoGU : Anno) : Anno := annoGU + 1

/-- @fonte tu_imposte_redditi 32 5
From the effective year until the change is entered in the cadastre, income
uses the average tariff of the crop actually grown (sum of class tariffs /
number of classes) and the off-tariff deductions; crops not listed locally
take the nearest municipality of the province; crops not in the province's
table take a municipality with comparable incomes. -/
def tariffaMedia (tariffeClassi : List Euro) : Euro :=
  if tariffeClassi.isEmpty then 0 else somma tariffeClassi / tariffeClassi.length

/-- @fonte tu_imposte_redditi 32 6
From 1 Jan 2007, land-use declarations to paying agencies for EU farm aid
replace the report of cc. 1–4; AGEA proposes the cadastral update; the new
incomes take effect from 1 January of the year the declaration is filed;
the Agenzia publishes a notice and results for 60 days; appeals (art. 46 c.
2 TU giustizia tributaria) within 120 days of the notice. Returns
(effective year, last day for appeal counted from the notice). -/
def aggiornamentoAGEA (annoDichiarazione : Anno) (dataComunicato : Giorno) : Anno × Giorno :=
  (annoDichiarazione, dataComunicato + 120)

def esoneroDenunciaAGEA (dichiarazioneUsoSuoloOCM : Bool) : Bool := dichiarazioneUsoSuoloOCM

/-- @fonte tu_imposte_redditi 32 7
For land monitored by AGEA (not under c. 6), the obligation of cc. 1–4 on
qualities and classes of crop is lifted and AGEA performs it, at no extra
cost to public finance. -/
def esoneroMonitoraggioAGEA (monitoratoAGEA : Bool) : Bool := monitoratoAGEA

/-! @nonnormativo tu_imposte_redditi 32 8 implementing rules of c. 7 by decree of the agriculture minister -/

/-! ## Art. 33 — Perdite per eventi naturali (dominicale) -/

/-- @fonte tu_imposte_redditi 33 1
Loss by natural events of at least 30% of the ordinary product: the
dominical income of that year is deemed nil, if the possessor reports the
event within three months (or, if the date is uncertain, at least 15 days
before the harvest) to the Agenzia, which ascertains the loss. -/
def dominicaleInesistente (perditaPercento : Nat) (denunciaTempestiva : Bool) : Bool :=
  perditaPercento ≥ 30 && denunciaTempestiva

def denunciaTempestiva (dataEvento : Option Giorno) (dataDenuncia inizioRaccolto : Giorno) : Bool :=
  match dataEvento with
  | some d => dataDenuncia ≤ d + 90
  | none => dataDenuncia ≤ inizioRaccolto - 15

/-- @fonte tu_imposte_redditi 33 2
When the event hits several plots, the Agenzia, on request of the mayors or
others in the possessors' interest and after hearing the regions, marks out
the damaged zones and ascertains the loss: a plot in a delimited zone is
covered without an individual report. -/
def coperturaZonaDelimitata (inZonaDelimitata denunciaIndividuale : Bool) : Bool :=
  inZonaDelimitata || denunciaIndividuale

/-- @fonte tu_imposte_redditi 33 3
A fondo rustico is made of plots in the same cadastral partita, contiguous
into one piece; roads, railways and watercourses do not break contiguity. -/
def fondoRustico (stessaPartita contigueSalvoStradeFerrovieAcque : Bool) : Bool :=
  stessaPartita && contigueSalvoStradeFerrovieAcque

/-! ## Art. 34 — Reddito agrario -/

/-- @fonte tu_imposte_redditi 34 1
The agrarian income is the part of the land's average ordinary income
attributable to working capital and organisation in the activities of art.
2135 c.c. -/
def parteAgraria (redditoMedioOrdinario quotaDominicale : Euro) : Euro :=
  redditoMedioOrdinario - quotaDominicale

/-- Agricultural activities of art. 34 c. 2. -/
inductive AttivitaAgricola
  /-- a) cultivation and forestry -/
  | coltivazione
  /-- b) livestock with feed at least ¼ from the land -/
  | allevamento (quotaMangimiDalTerreno : Quota)
  /-- b) plant production in fixed or mobile structures -/
  | vegetaliStrutture (superficieProduzione superficieTerreno : Int)
  /-- c) plant production in buildings of categories C/1, C/2, C/3, C/6,
  C/7, D/1, D/7, D/8, D/9, D/10 -/
  | vegetaliFabbricati (categoriaAmmessa : Bool) (superficieProduzione superficieRiferimento : Int)
  /-- d) environmental goods, within the VAT-registered sales of art. 2135
  activities -/
  | beniAmbientali (corrispettivi limiteCessioni2135 : Euro)
  /-- e) handling, processing, sale of products mainly from the farm (or
  from c) buildings), for goods listed by biennial decree -/
  | manipolazione (prevalentementeDalFondo beneInDecreto : Bool)

/-- @fonte tu_imposte_redditi 34 2
Activities producing agrarian income, a)–e), within their limits:
b) feed ≥ ¼ from the land; structures' surface ≤ twice the land; c)
admitted categories, surface ≤ twice the reference surface; d) within the
sales of art. 2135 activities; e) products mainly from the farm, goods in the
decree. -/
def entroLimitiAgrari : AttivitaAgricola → Bool
  | .coltivazione => true
  | .allevamento q => 4 * q.1 ≥ q.2
  | .vegetaliStrutture sp st => sp ≤ 2 * st
  | .vegetaliFabbricati cat sp sr => cat && sp ≤ 2 * sr
  | .beniAmbientali c lim => c ≤ lim
  | .manipolazione prev dec => prev && dec

/-! @nonnormativo tu_imposte_redditi 34 3 ministerial decree fixing livestock numbers per species within c. 2 b) -/
/-! @nonnormativo tu_imposte_redditi 34 4 ministerial decree on new classes and on declaring buildings used for plant production -/

/-- @fonte tu_imposte_redditi 34 5
Land listed in art. 29 c. 2 produces no agrarian income. -/
def produceAgrario (u : UsoTerreno) : Bool := produceDominicale u

/-! ## Art. 35 — Imputazione del reddito agrario -/

/-- @fonte tu_imposte_redditi 35 1
Land let for agricultural use: the agrarian income goes to the tenant
instead of the possessor, from the contract's effective date. Returns the
part of the year's agrarian income for (possessor, tenant). -/
def ripartizioneAgrarioAffitto (agrario : Euro) (giorniAffitto giorniAnno : Int) : Euro × Euro :=
  let aff := proRata agrario giorniAffitto giorniAnno
  (agrario - aff, aff)

/-- @fonte tu_imposte_redditi 35 2
Joint farming (save art. 5): each associate for his share, by a deed signed
by all attached to the return; if any signature or the split is missing,
equal shares are presumed. -/
def quotaAssociato (agrario : Euro) (n : Nat) (quotaAtto : Option Quota) (tuttiFirmano : Bool) : Euro :=
  match quotaAtto, tuttiFirmano with
  | some q, true => applicaQuota agrario q
  | _, _ => if n = 0 then 0 else agrario / n

/-- @fonte tu_imposte_redditi 35 3
Growing plants for third parties within art. 34 c. 2 b) limits also
produces agrarian income. -/
def contoTerziAgrario (superficieProduzione superficieTerreno : Int) : Bool :=
  entroLimitiAgrari (.vegetaliStrutture superficieProduzione superficieTerreno)

/-! ## Art. 36 — Determinazione del reddito agrario -/

/-- @fonte tu_imposte_redditi 36 1
Agrarian income from tariffs per quality and class. -/
def redditoAgrarioDaTariffe (ps : List Particella) : Euro := redditoDaTariffe ps

/-- @fonte tu_imposte_redditi 36 2
Agrarian tariffs are revised under art. 30, at the same time as dominical
ones. -/
def revisioneAgrarioDovuta (esigenza : Bool) (anniDallUltima : Nat) : Bool := revisioneDovuta esigenza anniDallUltima

/-- @fonte tu_imposte_redditi 36 3
Reclassing under artt. 31–32 also applies to agrarian income; tenants and
associates may file the reports of art. 32. -/
def legittimatoDenuncia (possessore affittuario associato : Bool) : Bool := possessore || affittuario || associato

/-- @fonte tu_imposte_redditi 36 4
Greenhouses and mushrooms: art. 30 c. 5 applies. -/
def tariffaSerraAgrario (tariffaQualita : Option Euro) (tariffaMaxProvincia : Euro) : Euro :=
  tariffaSerra tariffaQualita tariffaMaxProvincia

/-- @fonte tu_imposte_redditi 36 5
Until the art. 34 c. 4 decree, agrarian income of crops in buildings: plot
surface × highest provincial tariff increased by 400%. -/
def agrarioVegetaliFabbricati (superficieParticella : Int) (tariffaMaxProvincia : Euro) : Euro :=
  superficieParticella * (tariffaMaxProvincia * 5)

/-- @fonte tu_imposte_redditi 36 6
Until new tariffs, dominical and agrarian incomes are revalued by 80% and
70%, on the amount before the L. 724/1994 revaluation. -/
def rivalutazione724e80_70 (t : TipoFondiario) (redditoCatastale : Euro) : Euro :=
  match t with
  | .dominicale => pct redditoCatastale 180 100
  | .agrario => pct redditoCatastale 170 100
  | .fabbricati => redditoCatastale

/-- @fonte tu_imposte_redditi 36 7
From 25 March 2012 the revaluations (L. 724/1994 and c. 6) do not apply for
periods in which the land is let for agricultural use for at least five
years, with pre-emption on expiry, to farmers (CD or IAP, also companies with
a majority of such young holders) under 40; the qualification can be gained
within two years of the lease. -/
def esenteRivalutazione (anniAffitto : Nat) (prelazione : Bool) (etaAffittuario : Nat)
    (qualificaCDoIAPentroDueAnni : Bool) : Bool :=
  anniAffitto ≥ 5 && prelazione && etaAffittuario < 40 && qualificaCDoIAPentroDueAnni

/-- @fonte tu_imposte_redditi 36 8
Also for leases in course at 6 Jan 1999 renewed for at least five years to
the same kind of persons. -/
def esenteRinnovo (inCorso1999 : Bool) (anniRinnovo : Nat) (stessiSoggetti : Bool) : Bool :=
  inCorso1999 && anniRinnovo ≥ 5 && stessiSoggetti

/-- @fonte tu_imposte_redditi 36 9
For income taxes, dominical and agrarian incomes are further revalued by
30%, on the amount after the c. 6 revaluation. Combined: the amount taken
into the return. -/
def redditoTerrenoRivalutato (t : TipoFondiario) (redditoCatastale : Euro) (esente36c7 : Bool) : Euro :=
  let base := if esente36c7 then redditoCatastale else rivalutazione724e80_70 t redditoCatastale
  pct base 130 100

theorem dominicale_esempio : redditoTerrenoRivalutato .dominicale 10000 false = 23400 := by decide

/-! ## Art. 37 -/

/-- @fonte tu_imposte_redditi 37 1
In the cases of art. 33 the agrarian income is deemed nil. -/
def agrarioInesistente (perditaPercento : Nat) (denuncia : Bool) : Bool :=
  dominicaleInesistente perditaPercento denuncia

/-! ## Art. 38 — Reddito dei fabbricati -/

/-- @fonte tu_imposte_redditi 38 1
Building income is the average ordinary income obtainable from each urban
unit (computed by art. 39). -/
def redditoFabbricato (redditoMedioOrdinario : Euro) : Euro := redditoMedioOrdinario

/-- @fonte tu_imposte_redditi 38 2
Urban units: buildings and other stable constructions or parts able to
yield income on their own; the land they occupy and appurtenances are part
of them. -/
def unitaImmobiliareUrbana (costruzioneStabile redditoAutonomo : Bool) : Bool :=
  costruzioneStabile && redditoAutonomo

/-- Facts for art. 38 cc. 3–5. -/
structure FattiFabbricato where
  locato : Bool
  /-- used only for worship (cloistered monasteries included), compatible
  with artt. 8 and 19 Const., and appurtenances -/
  culto : Bool := false
  /-- permit for restoration/renovation valid and unit not used -/
  lavoriAutorizzatiNonUtilizzato : Bool := false
  /-- used for plant production of art. 34 c. 2 c) -/
  vegetaliArt34c : Bool := false

/-- @fonte tu_imposte_redditi 38 3
Not productive of income: units used only for worship, if not let; units
under a restoration or renovation permit, for the permit's validity while
not used. -/
def produttivoFabbricato (f : FattiFabbricato) : Bool :=
  !((f.culto && !f.locato) || f.lavoriAutorizzatiNonUtilizzato || (f.vegetaliArt34c && !f.locato))

/-- @fonte tu_imposte_redditi 38 4
Buildings used for plant production of art. 34 c. 2 c), if not let,
produce no building income (art. 30 cc. 6–7 apply instead): third disjunct
of `produttivoFabbricato`. -/
theorem vegetali_non_produttivi :
    produttivoFabbricato { locato := false, vegetaliArt34c := true } = false := by decide

/-- @fonte tu_imposte_redditi 38 5
A condominium owner's share of income from common property (art. 1117 n. 2
c.c.) with its own rendita does not count if not above 25.82 euro. -/
def quotaCondominialeConcorre (quota : Euro) : Bool := quota > 2582

/-- @fonte tu_imposte_redditi 38 6
Rural buildings not habitable at 7 May 2004, renovated by the farmer-owner
and let by him for at least five years: for the first lease and at most
nine years their income is included in the land's dominical and agrarian
income. -/
def inclusoNelTerreno (nonAbitabile2004 ristrutturatoDaImprenditore abitabile : Bool)
    (anniLocazione anniTrascorsi : Nat) (primoContratto : Bool) : Bool :=
  nonAbitabile2004 && ristrutturatoDaImprenditore && abitabile && anniLocazione ≥ 5
    && primoContratto && anniTrascorsi < 9

/-! ## Art. 39 — Determinazione del reddito dei fabbricati -/

/-- @fonte tu_imposte_redditi 39 1
Average ordinary income from tariffs per category and class, or by direct
estimate for special-purpose buildings. -/
def redditoMedioOrdinario (tariffaPerConsistenza : Option (Euro × Int)) (stimaDiretta : Euro) : Euro :=
  match tariffaPerConsistenza with
  | some (t, vani) => t * vani
  | none => stimaDiretta

/-- @fonte tu_imposte_redditi 39 2
Tariffs and special-building incomes are revised when permanent changes so
require, «e comunque ogni dieci anni», by ministerial decree after the
central commission's opinion, also by zone, after hearing municipalities. -/
def revisioneFabbricatiDovuta (esigenza : Bool) (anni : Nat) : Bool := esigenza || anni ≥ 10

/-- @fonte tu_imposte_redditi 39 3
Effect from the year of GU publication (or notification, for direct
estimates); from the next year if published after the month before the
one set for the advance payment. Months 1–12. -/
def decorrenzaRevisioneFabbricati (anno : Anno) (mesePubblicazione meseAcconto : Nat) : Anno :=
  if mesePubblicazione > meseAcconto - 1 then anno + 1 else anno

/-- @fonte tu_imposte_redditi 39 4
Units not yet in the cadastre: by comparison with similar recorded units. -/
def redditoNonCensito (redditoUnitaSimilare : Euro) : Euro := redditoUnitaSimilare

/-- Location/status for the rent reduction of art. 39 c. 5. -/
inductive ZonaCanone | ordinaria | veneziaCentroGiudeccaMuranoBurano | interesseStorico
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 39 5
If the rent less a flat 5% (25% in Venice centre, Giudecca, Murano, Burano;
35% for listed historic buildings) exceeds the average ordinary income, the
income is that net rent. -/
def redditoLocato (canone rendita : Euro) (z : ZonaCanone) : Euro :=
  let rid : Int := match z with
    | .ordinaria => 5 | .veneziaCentroGiudeccaMuranoBurano => 25 | .interesseStorico => 35
  max rendita (canone - pct canone rid 100)

/-- @fonte tu_imposte_redditi 39 6
Until new tariffs, urban cadastral rents are revalued by 5% «ai fini
dell'applicazione dell'IMU e di ogni altra imposta». -/
def renditaRivalutata (rendita : Euro) : Euro := pct rendita 105 100

/-- @fonte tu_imposte_redditi 39 7
In the high-tension municipalities (art. 1 D.L. 551/1988), agreed-rent
contracts (art. 2 c. 3 L. 431/1998, or art. 4 c. 3 conditions): the taxable
income «determinato ai sensi dell'articolo 36» (sic) is further cut by 30%;
for registration tax the yearly rent is taken at 70% at least. -/
def redditoCanoneConcordato (reddito : Euro) (comuneAltaTensione contrattoConcordato : Bool) : Euro :=
  if comuneAltaTensione && contrattoConcordato then pct reddito 70 100 else reddito

def baseRegistroConcordato (canoneAnnuo : Euro) : Euro := pct canoneAnnuo 70 100

/-- Contracts for art. 39 c. 8. -/
inductive ContrattoLocazione
  | concordato
  | transitorio
  /-- art. 5 c. 2 L. 431/1998 (university students) -/
  | transitorioStudenti
  /-- art. 1 c. 3 L. 431/1998 -/
  | art1c3
  | libero
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 39 8
The c. 7 reliefs do not apply to transitory-needs leases, except students'
leases (art. 5 c. 2 L. 431/1998) and those of art. 1 c. 3. -/
def agevolazioneC7Applicabile : ContrattoLocazione → Bool
  | .transitorio => false
  | .libero => false
  | _ => true

/-- @fonte tu_imposte_redditi 39 9
CIPESS updates the list of municipalities every 24 months; if beneficiaries
increase, a ministerial decree raises the percentage of c. 7 accordingly,
not for contracts made before that decree.
@parziale the new percentage is set by decree: taken as input -/
def percentualeBaseC7 (aumentoDM : Option Int) (contrattoAnteDecreto : Bool) : Int :=
  match aumentoDM with
  | some p => if contrattoAnteDecreto then 70 else p
  | none => 70

/-! ## Art. 40–43 -/

/-- @fonte tu_imposte_redditi 40 1
If for three years the actual gross income (rents, or comparable rents)
differs from the cadastral rent by at least 50% of it, the office checks
the classification (or re-estimates special buildings). -/
def verificaClassamento (redditiEffettivi : List Euro) (rendita : Euro) : Bool :=
  redditiEffettivi.length ≥ 3 &&
    (redditiEffettivi.take 3).all fun r => 2 * (r - rendita).natAbs ≥ rendita.natAbs

/-- @fonte tu_imposte_redditi 40 2
If many units of a census zone are affected, the Minister, after the
central commission's opinion, orders the revision for the whole zone. -/
def revisioneZona (numeroElevato parereCentrale : Bool) : Bool := numeroElevato && parereCentrale

/-- @fonte tu_imposte_redditi 41 1
Effect from 1 January of the year after the triennium of art. 40. -/
def decorrenzaVariazioneArt40 (ultimoAnnoTriennio : Anno) : Anno := ultimoAnnoTriennio + 1

/-- @fonte tu_imposte_redditi 42 1
New buildings count from the date they became fit for their use or were
used by the possessor, whichever first. -/
def decorrenzaNuovaCostruzione (dataIdoneita dataUtilizzo : Option Giorno) : Option Giorno :=
  match dataIdoneita, dataUtilizzo with
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- @fonte tu_imposte_redditi 43 1
Dwellings held besides the main home (or those used for a profession or
business) and used directly, also as second homes, or kept available: the
income is increased by one third. -/
def redditoNonLocata (reddito : Euro) (aggiuntiva aDisposizione : Bool) : Euro :=
  if aggiuntiva && aDisposizione then reddito + reddito / 3 else reddito

/-! ## Art. 44 — Costruzioni rurali -/

/-- Uses of a rural construction (art. 44 c. 1). -/
inductive UsoRurale
  /-- a) housing of farm workers, guards, overseers and dependent family,
  with features fit for the activity -/
  | abitazioneAddetti (caratteristicheIdonee : Bool)
  /-- b) shelter of animals of art. 34 c. 2 b) and draught animals -/
  | ricoveroAnimali
  /-- c) storing machinery, tools, supplies -/
  | custodiaMacchine
  /-- d) protecting plants, storing products, handling and processing -/
  | protezioneConservazione

/-- @fonte tu_imposte_redditi 44 1
Rural constructions and appurtenances belonging to the possessor or tenant
of the land they serve, used for a)–d), produce no building income. -/
def ruraleNonProduttiva (delPossessoreOAffittuario : Bool) : UsoRurale → Bool
  | .abitazioneAddetti c => delPossessoreOAffittuario && c
  | _ => delPossessoreOAffittuario

/-- Who lives in a rural dwelling (art. 44 c. 2 a)). -/
inductive Occupante
  /-- 1) holder of ownership or real right on the land, for farm needs -/
  | titolareTerreno
  /-- 2) tenant or other farmer of the land -/
  | affittuario
  /-- 3) dependent cohabiting family of 1)–2), or registered family helpers -/
  | familiareOCoadiuvante
  /-- 4) agricultural pensioner -/
  | pensionatoAgricolo
  /-- 5) partner/director with IAP status of an agricultural company -/
  | socioIAP
  deriving DecidableEq, Repr

/-- Facts for the rurality test of art. 44 c. 2. -/
structure FattiRuralita where
  occupante : Option Occupante
  /-- b) occupants 1), 2), 5) are farmers registered in the business register -/
  imprenditoreIscritto : Bool
  /-- c) land surface in m² -/
  superficieMq : Nat
  censitoConRedditoAgrario : Bool
  /-- c) greenhouse/mushroom/intensive crops, or mountain municipality -/
  intensivaOMontano : Bool
  /-- d) mountain municipality -/
  montano : Bool
  volumeAffariAgricolo : Euro
  /-- reddito complessivo without agricultural pensions -/
  redditoComplessivoSenzaPensioni : Euro
  /-- d) no VAT return filed: volume presumed at the art. 133 TU IVA limit -/
  presentaDichiarazioneIVA : Bool
  limiteEsoneroArt133IVA : Euro
  /-- e) A/1 or A/8 features, or luxury under D.M. 2 Aug 1969 -/
  lusso : Bool

/-- @fonte tu_imposte_redditi 44 2 a
The dwelling must be used by one of the persons 1)–5). -/
def condA (f : FattiRuralita) : Bool := f.occupante.isSome

/-- @fonte tu_imposte_redditi 44 2 b
Persons 1), 2), 5) must be farmers registered in the business register. -/
def condB (f : FattiRuralita) : Bool :=
  match f.occupante with
  | some .titolareTerreno | some .affittuario | some .socioIAP => f.imprenditoreIscritto
  | _ => true

/-- @fonte tu_imposte_redditi 44 2 c
Land at least 10,000 m² (3,000 for intensive crops or mountain
municipalities) recorded with agrarian income. -/
def condC (f : FattiRuralita) : Bool :=
  f.censitoConRedditoAgrario && f.superficieMq ≥ (if f.intensivaOMontano then 3000 else 10000)

/-- @fonte tu_imposte_redditi 44 2 d
Farm turnover above half (a quarter in mountain municipalities) of the
reddito complessivo without agricultural pensions; without a VAT return, the
turnover is presumed equal to the art. 133 TU IVA exemption limit. -/
def condD (f : FattiRuralita) : Bool :=
  let va := if f.presentaDichiarazioneIVA then f.volumeAffariAgricolo else f.limiteEsoneroArt133IVA
  if f.montano then 4 * va > f.redditoComplessivoSenzaPensioni
  else 2 * va > f.redditoComplessivoSenzaPensioni

/-- @fonte tu_imposte_redditi 44 2 e
Dwellings of A/1, A/8 type or luxury features can never be rural. -/
def condE (f : FattiRuralita) : Bool := !f.lusso

/-- @fonte tu_imposte_redditi 44 2
Rural dwelling: conditions a)–e). -/
def abitazioneRurale (f : FattiRuralita) : Bool := condA f && condB f && condC f && condD f && condE f

/-- @fonte tu_imposte_redditi 44 3
Unused constructions produce no building income if c. 2 a), c), d), e) are
met (sic: a) presupposes use) and non-use is self-certified (no electricity,
water, gas connections). -/
def costruzioneNonUtilizzata (f : FattiRuralita) (autocertificazioneNoAllacci : Bool) : Bool :=
  condA f && condC f && condD f && condE f && autocertificazioneNoAllacci

/-- Instrumental uses of art. 44 c. 4 a)–l). -/
inductive UsoStrumentale
  | a_protezionePiante | b_conservazioneProdotti | c_custodiaMacchine | d_allevamento
  | e_agriturismo
  /-- f) housing of farm employees, permanent or fixed-term for more than 100
  working days a year -/
  | f_abitazioneDipendenti (tempoIndeterminato : Bool) (giornate : Nat)
  | g_alpeggio | h_ufficio | i_manipolazione | l_masoChiuso

/-- @fonte tu_imposte_redditi 44 4
Instrumental constructions needed for art. 2135 c.c. activities are rural,
in particular for a)–l). -/
def strumentaleRurale : UsoStrumentale → Bool
  | .f_abitazioneDipendenti ti g => ti || g > 100
  | _ => true

/-! ## Art. 45 — Immobili non produttivi di reddito fondiario -/

/-- @fonte tu_imposte_redditi 45 1
Property of commercial businesses and instrumental property of professions
produces no land income. -/
def produceRedditoFondiario (relativoImpresa strumentaleProfessione : Bool) : Bool :=
  !(relativoImpresa || strumentaleProfessione)

/-- @fonte tu_imposte_redditi 45 2
Instrumental: property used exclusively for the profession or business by
its possessor; business property not convertible without radical changes,
even if unused, let or lent (save art. 74 c. 1); the property of art. 104
c. 2 last period for the time stated there. -/
def immobileStrumentale (usoEsclusivoPossessore nonConvertibileImpresa casoArt104 : Bool) : Bool :=
  usoEsclusivoPossessore || nonConvertibileImpresa || casoArt104

end LeanLeggi.Codice.ImposteRedditi.ParteA
