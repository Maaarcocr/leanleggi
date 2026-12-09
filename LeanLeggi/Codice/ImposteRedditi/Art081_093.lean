import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
import LeanLeggi.Codice.ImposteRedditi.Art094_100
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), Titolo II (IRES): artt. 81–93
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 81 — Presupposto dell'imposta -/
namespace A81

/-- @fonte tu_imposte_redditi 81 1
«Presupposto dell'imposta sul reddito delle societa' e' il possesso dei redditi
in denaro o in natura rientranti nelle categorie indicate nell'articolo 6.»
`categorieArt6` lists the categories of the items possessed (all must be
art. 6 categories by construction). -/
def presupposto (categorieArt6 : List Categoria) : Bool := !categorieArt6.isEmpty

end A81

/-! ## Art. 82 — Soggetti passivi -/
namespace A82

/-- Legal forms named in art. 82 c. 1. -/
inductive Forma
  | spa | sapa | srl | cooperativa | mutuaAssicurazione | se | sce
  | entePubblicoOPrivato | trust | oicr | oicrImmobiliare
  | societaPersone          -- società e associazioni dell'art. 5
  | altro
  deriving DecidableEq, Repr

/-- Facts about an entity for art. 82. -/
structure Ente where
  forma : Forma
  residente : Bool
  /-- oggetto esclusivo o principale commerciale (determined under cc. 4–5) -/
  oggettoCommerciale : Bool

/-- @fonte tu_imposte_redditi 82 1 a
«le societa' per azioni e in accomandita per azioni, le societa' a
responsabilita' limitata, le societa' cooperative e le societa' di mutua
assicurazione, nonche' le societa' europee … residenti» -/
def letteraA (e : Ente) : Bool :=
  e.residente && [Forma.spa, .sapa, .srl, .cooperativa, .mutuaAssicurazione, .se, .sce].contains e.forma

/-- @fonte tu_imposte_redditi 82 1 b
«gli enti pubblici e privati diversi dalle societa', nonche' i trust, residenti
… che hanno per oggetto esclusivo o principale l'esercizio di attivita'
commerciali» -/
def letteraB (e : Ente) : Bool :=
  e.residente && (e.forma == .entePubblicoOPrivato || e.forma == .trust) && e.oggettoCommerciale

/-- @fonte tu_imposte_redditi 82 1 c
«gli enti … i trust che non hanno per oggetto esclusivo o principale
l'esercizio di attivita' commerciale nonche' gli organismi di investimento
collettivo del risparmio, residenti» -/
def letteraC (e : Ente) : Bool :=
  e.residente &&
    (((e.forma == .entePubblicoOPrivato || e.forma == .trust) && !e.oggettoCommerciale)
      || e.forma == .oicr || e.forma == .oicrImmobiliare)

/-- @fonte tu_imposte_redditi 82 1 d
«le societa' e gli enti di ogni tipo, compresi i trust, con o senza personalita'
giuridica, non residenti» (c. 2: including the companies of art. 5). -/
def letteraD (e : Ente) : Bool := !e.residente

/-- Classification of an entity under art. 82 c. 1. -/
def classifica (e : Ente) : Option SoggettoIres :=
  if letteraA e then some .societaResidente
  else if letteraB e then some .enteCommerciale
  else if letteraC e then some .enteNonCommerciale
  else if letteraD e then some .nonResidente
  else none

/-- @fonte tu_imposte_redditi 82 2
«Tra gli enti diversi dalle societa' … si comprendono, oltre alle persone
giuridiche, le associazioni non riconosciute, i consorzi e le altre
organizzazioni non appartenenti ad altri soggetti passivi, nei confronti delle
quali il presupposto dell'imposta si verifica in modo unitario e autonomo.» -/
def enteDiversoDalleSocieta (personaGiuridica associazioneOConsorzioOOrganizzazione
    appartieneAdAltroSoggetto presuppostoUnitarioAutonomo : Bool) : Bool :=
  personaGiuridica ||
    (associazioneOConsorzioOOrganizzazione && !appartieneAdAltroSoggetto && presuppostoUnitarioAutonomo)

/-- @fonte tu_imposte_redditi 82 2
«Nei casi in cui i beneficiari del trust siano individuati, i redditi
conseguiti dal trust sono imputati in ogni caso ai beneficiari in proporzione
alla quota … individuata nell'atto di costituzione … ovvero, in mancanza, in
parti uguali.» Returns the income imputed to one beneficiary (none if the
beneficiaries are not identified: the trust itself is taxed). -/
def imputazioneBeneficiario (redditoTrust : Euro) (beneficiariIndividuati : Bool)
    (numeroBeneficiari : Nat) (quotaDaAtto : Option Quota) : Option Euro :=
  if !beneficiariIndividuati then none
  else match quotaDaAtto with
    | some q => some (applicaQuota redditoTrust q)
    | none => some (applicaQuota redditoTrust (1, numeroBeneficiari))

/-- Facts for the residence of companies and trusts, art. 82 c. 3. -/
structure FattiResidenzaEnte where
  bisestile : Bool
  sedeLegale : Ora → Bool
  /-- «continua e coordinata assunzione delle decisioni strategiche» in Italy -/
  direzioneEffettiva : Ora → Bool
  /-- «continuo e coordinato compimento degli atti della gestione corrente» in Italy -/
  gestioneOrdinaria : Ora → Bool
  oicr : Bool
  istituitoInItalia : Bool
  trust : Bool
  /-- trust established in a State not on the white list (art. 71 c. 4 c) TU versamenti) -/
  statoNonInListaBianca : Bool
  almenoUnDisponenteResidente : Bool
  almenoUnBeneficiarioResidente : Bool
  /-- after establishment, a resident attributes Italian real estate or real
  rights (also shares, also destination constraints) to the trust -/
  attribuzioneImmobiliareDaResidente : Bool
  provaContraria : Bool

/-- @fonte tu_imposte_redditi 82 3
«si considerano residenti le societa' e gli enti che per la maggior parte del
periodo di imposta hanno nel territorio dello Stato la sede legale o la sede di
direzione effettiva o la gestione ordinaria in via principale»; OICR are
resident «se istituiti in Italia»; trusts in non-listed States are presumed
resident (salvo prova contraria) if a settlor and a beneficiary are resident,
or if a resident later transfers real estate to them. -/
def residente (f : FattiResidenzaEnte) : Bool :=
  if f.oicr then f.istituitoInItalia
  else
    maggiorParte f.bisestile (fun h => f.sedeLegale h || f.direzioneEffettiva h || f.gestioneOrdinaria h)
    || (f.trust && f.statoNonInListaBianca &&
        presunzione ((f.almenoUnDisponenteResidente && f.almenoUnBeneficiarioResidente)
                     || f.attribuzioneImmobiliareDaResidente) f.provaContraria)

/-- Form of the entity's founding documents. -/
inductive FormaAtto | attoPubblico | scritturaAutenticata | scritturaRegistrata | nessuna
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 82 4
«L'oggetto esclusivo o principale dell'ente residente e' determinato in base
alla legge, all'atto costitutivo o allo statuto, se esistenti in forma di atto
pubblico o di scrittura privata autenticata o registrata. Per oggetto
principale si intende l'attivita' essenziale per realizzare direttamente gli
scopi primari …» -/
def attoQualificato (f : FormaAtto) : Bool := f != .nessuna

/-- @fonte tu_imposte_redditi 82 5
«In mancanza dell'atto costitutivo o dello statuto nelle predette forme,
l'oggetto principale … e' determinato in base all'attivita' effettivamente
esercitata nel territorio dello Stato; tale disposizione si applica in ogni
caso agli enti non residenti.» Returns whether the main object is commercial. -/
def oggettoPrincipaleCommerciale (residente : Bool) (forma : FormaAtto)
    (essenzialeCommercialeDaAtto attivitaEffettivaCommerciale : Bool) : Bool :=
  if residente && attoQualificato forma then essenzialeCommercialeDaAtto
  else attivitaEffettivaCommerciale

/-- Facts for the foreign-holding presumption of art. 82 cc. 6–7. -/
structure Estero where
  /-- holds control (art. 2359 c. 1 c.c.) of an art. 82 c. 1 a) or b) subject,
  checked at the closing date of the controlled foreign entity's period (c. 7) -/
  controllaSoggettoAoB : Bool
  /-- a) controlled, also indirectly, by residents; for natural persons the
  votes of the family members of art. 5 c. 5 count (c. 7) -/
  controllatoDaResidenti : Bool
  consiglieriResidenti : Nat
  consiglieriTotali : Nat
  provaContraria : Bool

/-- @fonte tu_imposte_redditi 82 6
«Salvo prova contraria, si considerano altresi' residenti … le societa' ed
enti che detengono partecipazioni di controllo … nei soggetti di cui al comma
1, lettere a) e b), se, in alternativa: a) sono controllati … da soggetti
residenti …; b) sono amministrati da un consiglio … composto in prevalenza di
consiglieri residenti» -/
def residentePresuntoHolding (e : Estero) : Bool :=
  presunzione (e.controllaSoggettoAoB &&
    (e.controllatoDaResidenti || 2 * e.consiglieriResidenti > e.consiglieriTotali)) e.provaContraria

/-- @fonte tu_imposte_redditi 82 7
«rileva la situazione esistente alla data di chiusura dell'esercizio … del
soggetto estero controllato. … per le persone fisiche si tiene conto anche dei
voti spettanti ai familiari di cui all'articolo 5, comma 5.» Votes counted for
a natural person when testing control. -/
def votiPersonaFisica (votiPropri : Nat) (votiFamiliariArt5c5 : List Nat) : Nat :=
  votiPropri + votiFamiliariArt5c5.foldl (· + ·) 0

/-- @fonte tu_imposte_redditi 82 8
«Salvo prova contraria, si considerano residenti … le societa' o enti il cui
patrimonio sia investito in misura prevalente in quote o azioni di [OICR]
immobiliari, e siano controllati direttamente o indirettamente … da soggetti
residenti in Italia.» Control under art. 2359 cc. 1–2 c.c. is an input. -/
def residentePresuntoImmobiliare (patrimonio investitoInOicrImmobiliari : Euro)
    (controllatoDaResidenti provaContraria : Bool) : Bool :=
  presunzione (2 * investitoInOicrImmobiliari > patrimonio && controllatoDaResidenti) provaContraria

/-- @fonte tu_imposte_redditi 82 9
Income of Italian OICR (other than real-estate OICR) and of the authorised
Luxembourg ones is exempt «purche' il fondo o il soggetto incaricato della
gestione sia sottoposto a forme di vigilanza prudenziale»; withholdings on
capital income are final; the withholdings of art. 48 cc. 2–4, 6, 58 and 59
TU versamenti do not apply. Returns (exempt?, withholdings final?). -/
def regimeOicr (istituitoInItalia immobiliare lussemburgoAutorizzato vigilanzaPrudenziale : Bool) :
    Bool × Bool :=
  let ammesso := (istituitoInItalia && !immobiliare) || lussemburgoAutorizzato
  (ammesso && vigilanzaPrudenziale, ammesso)

end A82

/-! ## Art. 83 — Stato ed enti pubblici -/
namespace A83

inductive EntePubblico
  | organoStato | comune | unioneComuni | consorzioEntiLocali | demanioCollettivo
  | comunitaMontana | provincia | regione
  /-- c. 3: comunità of the autonomous province of Trento (l.p. 3/2006) -/
  | comunitaTrento
  | altro
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 83 1
«Gli organi e le amministrazioni dello Stato … i comuni, le unioni di comuni, i
consorzi tra enti locali, le associazioni e gli enti gestori di demanio
collettivo, le comunita' montane, le province e le regioni non sono soggetti
all'imposta.»
@fonte tu_imposte_redditi 83 3
«Alle comunita' costituite nella provincia autonoma di Trento … si applica la
disposizione di cui al comma 1.» -/
def escluso (e : EntePubblico) : Bool := e != .altro

/-- What an entity does, for art. 83 c. 2. -/
structure Attivita where
  entePubblico : Bool
  funzioniStatali : Bool
  /-- c. 4: university training by a recognised non-state university entitled
  to award legal degrees, not set up as a commercial company -/
  formazioneUniversitariaRiconosciuta : Bool
  previdenzaAssistenzaSanita : Bool
  /-- public entity set up exclusively for that purpose (incl. ASL) -/
  istituitoEsclusivamente : Bool
  /-- private mandatory-pension body carrying on pension/welfare -/
  previdenzaObbligatoriaPrivata : Bool

/-- @fonte tu_imposte_redditi 83 2 a
«l'esercizio di funzioni statali da parte di enti pubblici» is not commercial.
@fonte tu_imposte_redditi 83 4
«si considera esercizio di funzioni statali … anche l'attivita' di formazione
universitaria posta in essere dalle universita' non statali legalmente
riconosciute …» -/
def funzioneStatale (a : Attivita) : Bool :=
  (a.entePubblico && a.funzioniStatali) || a.formazioneUniversitariaRiconosciuta

/-- @fonte tu_imposte_redditi 83 2 b
«l'esercizio di attivita' previdenziali, assistenziali e sanitarie da parte di
enti pubblici istituiti esclusivamente a tal fine … nonche' … attivita'
previdenziali e assistenziali da parte di enti privati di previdenza
obbligatoria» is not commercial. -/
def nonCommerciale (a : Attivita) : Bool :=
  funzioneStatale a
  || (a.entePubblico && a.istituitoEsclusivamente && a.previdenzaAssistenzaSanita)
  || a.previdenzaObbligatoriaPrivata

/-- @fonte tu_imposte_redditi 83 5
«Alle istituzioni riordinate in aziende di servizi di cui all'articolo 5 del
decreto legislativo … n. 207, si applicano le disposizioni fiscali di cui al
comma 2». An ASP is treated as a public entity set up for welfare. -/
def aziendaServiziPersona (previdenzaAssistenzaSanita : Bool) : Attivita :=
  { entePubblico := true, funzioniStatali := false, formazioneUniversitariaRiconosciuta := false,
    previdenzaAssistenzaSanita, istituitoEsclusivamente := true, previdenzaObbligatoriaPrivata := false }

end A83

/-! ## Art. 84 — Base imponibile -/
namespace A84

/-- Which rules determine the net income (pointer to the parts of the title). -/
inductive Regole
  | capoIISezioneI           -- a) and b): reddito d'impresa
  | capoIV_entiNonCommerciali   -- c)
  | capiIeV_nonResidenti     -- d)
  | parteIITitoloIIICapoII   -- optional regime of c. 2
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 84 1
«L'imposta si applica sul reddito complessivo netto, determinato secondo le
disposizioni del presente titolo, capo II, sezione I, per … lettere a) e b),
del capo IV … per gli enti non commerciali di cui alla lettera c) e dei capi I
e V … per le societa' e gli enti non residenti di cui alla lettera d).» -/
def regole : SoggettoIres → Regole
  | .societaResidente | .enteCommerciale => .capoIISezioneI
  | .enteNonCommerciale => .capoIV_entiNonCommerciali
  | .nonResidente => .capiIeV_nonResidenti

/-- @fonte tu_imposte_redditi 84 2
«Le societa' residenti di cui all'articolo 82, comma 1, lettera a), e quelle
non residenti di cui alla lettera d) possono determinare il reddito secondo le
disposizioni della parte II, titolo III, capo II.» -/
def regoleConOpzione (s : SoggettoIres) (opzione : Bool) : Regole :=
  if opzione && (s == .societaResidente || s == .nonResidente) then .parteIITitoloIIICapoII
  else regole s

end A84

/-! ## Art. 85 — Periodo d'imposta -/
namespace A85

/-- @fonte tu_imposte_redditi 85 1
«L'imposta e' dovuta per periodi di imposta, a ciascuno dei quali corrisponde
una obbligazione tributaria autonoma salvo quanto stabilito negli articoli 89 e
93.» The only links between periods: the excess carried forward (art. 89) and
the losses carried forward (art. 93). -/
structure CollegamentoPeriodi where
  eccedenzaRiportataArt89 : Euro
  perditeRiportateArt93 : Euro

/-- @fonte tu_imposte_redditi 85 2
«Il periodo di imposta e' costituito dall'esercizio … determinato dalla legge o
dall'atto costitutivo. Se la durata … non e' determinata … o e' determinata in
due o piu' anni, il periodo di imposta e' costituito dall'anno solare.»
`mesiEsercizio` = length fixed by law or deed; returns the period length in
months (12 = calendar year). -/
def durataPeriodo (mesiEsercizio : Option Nat) : Nat :=
  match mesiEsercizio with
  | some m => if m < 24 then m else 12
  | none => 12

theorem durataPeriodo_biennale : durataPeriodo (some 24) = 12 := by decide

end A85

/-! ## Art. 86 — Aliquota dell'imposta -/
namespace A86

/-- @fonte tu_imposte_redditi 86 1
«L'imposta e' commisurata al reddito complessivo netto con l'aliquota del 24
per cento.» -/
def imposta (redditoNetto : Euro) : Euro := pct (max 0 redditoNetto) 24 100

/-- @fonte tu_imposte_redditi 86 2
For financial intermediaries (except SGR of common funds and SIM under the
TUF) and the Banca d'Italia, «l'aliquota … e' applicata con una addizionale di
3,5 punti percentuali». Returns the surcharge. -/
def addizionale (intermediarioFinanziario sgrOSim bancaItalia : Bool) (reddito : Euro) : Euro :=
  if (intermediarioFinanziario && !sgrOSim) || bancaItalia then pct (max 0 reddito) 35 1000 else 0

/-- @fonte tu_imposte_redditi 86 3
Group-taxation (art. 126) members and transparent investees (art. 124) apply
the surcharge «autonomamente» to their own income and pay it; transparent
partners apply it «senza tener conto del reddito imputato dalla societa'
partecipata». Returns the base of the surcharge. -/
def baseAddizionale (redditoProprio redditoImputatoTrasparenza : Euro) (partecipanteTrasparenza : Bool) : Euro :=
  if partecipanteTrasparenza then redditoProprio - redditoImputatoTrasparenza else redditoProprio

theorem imposta_esempio : imposta 100000 = 24000 := by decide
theorem addizionale_esempio : addizionale true false false 100000 = 3500 := by decide

end A86

/-! ## Art. 87 — Detrazione d'imposta per oneri -/
namespace A87

/-- @fonte tu_imposte_redditi 87 1
«Dall'imposta lorda si detrae fino a concorrenza del suo ammontare un importo
pari al 19 per cento dell'onere di cui all'articolo 14, comma 1, lettera u)»
(donations to amateur sports clubs, capped at 1,500 euro by art. 14).
@fonte tu_imposte_redditi 87 2
Same, 19 % of the charge of art. 14 c. 1 dd) (gifts to the fund for the
amortisation of government bonds). Returns the tax after the deduction. -/
def detrazione (impostaLorda onereArt14u onereArt14dd : Euro) : Euro :=
  let d := pct onereArt14u 19 100 + pct onereArt14dd 19 100
  impostaLorda - min impostaLorda d

end A87

/-! ## Art. 88 — Scomputo degli acconti -/
namespace A88

/-- @fonte tu_imposte_redditi 88 1
«I versamenti eseguiti dal contribuente in acconto dell'imposta e le ritenute
alla fonte a titolo di acconto si scomputano dall'imposta a norma
dell'articolo 24, salvo il disposto del comma 2.» -/
def impostaNetta (imposta acconti ritenuteAcconto : Euro) : Euro := imposta - acconti - ritenuteAcconto

/-- @fonte tu_imposte_redditi 88 2
Withholdings of art. 48 cc. 1–2 TU versamenti and art. 1 d.l. 546/1981 «si
scomputano nel periodo di imposta nel quale i redditi cui afferiscono
concorrono a formare il reddito complessivo ancorche' non siano stati
percepiti … L'importo da scomputare e' calcolato in proporzione all'ammontare
degli interessi e altri proventi che concorrono a formare il reddito.» -/
def ritenutaScomputabile (ritenutaTotale proventiTotali proventiNelPeriodo : Euro) : Euro :=
  if proventiTotali = 0 then 0 else ritenutaTotale * proventiNelPeriodo / proventiTotali

end A88

/-! ## Art. 89 — Riporto o rimborso delle eccedenze -/
namespace A89

inductive Scelta | riporto | rimborso | compensazione
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 89 1
If foreign-tax credits, withholdings and advance payments exceed the tax due,
the taxpayer may at his choice carry the excess to the next period, claim a
refund in the return, or offset it (art. 3 TU versamenti). Returns the excess
(0 if none). -/
def eccedenza (creditiEsteri ritenute acconti impostaDovuta : Euro) : Euro :=
  max 0 (creditiEsteri + ritenute + acconti - impostaDovuta)

/-- Destination of the excess: (carried forward, refunded, offset). -/
def destinazione (ecc : Euro) : Scelta → Euro × Euro × Euro
  | .riporto => (ecc, 0, 0)
  | .rimborso => (0, ecc, 0)
  | .compensazione => (0, 0, ecc)

end A89

/-! ## Art. 90 — Reddito complessivo -/
namespace A90

/-- @fonte tu_imposte_redditi 90 1
«Il reddito complessivo delle societa' e degli enti commerciali di cui
all'articolo 82, comma 1, lettere a) e b), da qualsiasi fonte provenga, e'
considerato reddito d'impresa … fatto salvo quanto stabilito all'articolo 66,
comma 6.» -/
def categoria (s : SoggettoIres) (c : Categoria) : Categoria :=
  if s == .societaResidente || s == .enteCommerciale then .impresa else c

/-- How the income of an art. 82 c. 1 a)–b) subject is determined. -/
inductive Determinazione
  /-- «secondo le disposizioni di questa sezione» (artt. 90–123) -/
  | sezioneI
  /-- art. 66 rules (art. 66 c. 6: subjects that opted under art. 287 c. 1) -/
  | art66
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 90 1
«… ed e' determinato secondo le disposizioni di questa sezione fatto salvo
quanto stabilito all'articolo 66, comma 6»: art. 66 c. 6 extends art. 66 to
«i soggetti che hanno esercitato l'opzione di cui all'articolo 287, comma 1»
(società agricole: srl and cooperatives among the art. 82 c. 1 a) subjects).
`none` for subjects outside lettere a) and b). -/
def determinazione (s : SoggettoIres) (opzioneArt287c1 : Bool) : Option Determinazione :=
  if s == .societaResidente then some (if opzioneArt287c1 then .art66 else .sezioneI)
  else if s == .enteCommerciale then some .sezioneI
  else none

end A90

/-! ## Art. 91 — Cessioni obbligatorie di partecipazioni sociali -/
namespace A91

/-- Civil-law titles of a compulsory sale of own or parent shares, art. 91. -/
inductive Titolo
  /-- art. 2357 c. 4 c.c.: own shares bought beyond the limits -/
  | cc2357c4
  /-- art. 2357-bis c. 2 c.c. -/
  | cc2357bisC2
  /-- art. 2359-ter c.c.: parent shares held by a subsidiary -/
  | cc2359ter
  /-- art. 121 d.lgs. 58/1998 (cross-holdings in listed companies) -/
  | tuf121
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 91 1
«Alle plusvalenze imponibili relative alle azioni o quote alienate a norma
degli articoli 2357, quarto comma, 2357-bis, secondo comma, e 2359-ter, del
codice civile e a norma dell'articolo 121 del decreto legislativo 24 febbraio
1998, n. 58, si applicano le disposizioni dell'articolo 95, comma 4.» -/
def rinvioArt95c4 (t : Titolo) : Bool := t != .altro

/-- @fonte tu_imposte_redditi 91 1
Taxation of the gain over the periods: art. 95 c. 4 as it now reads allows
spreading only for going concerns and athletes' rights, so a share is an
«ordinaria» gain, taxed in full in the year of sale (see
`AnomalieB.art91_rinvio_senza_rateizzazione`). -/
def ripartizione (_t : Titolo) (plusvalenza : Euro) (anniPossesso rate : Nat) (scelta : Bool) : List Euro :=
  A95.ripartizione .ordinaria plusvalenza anniPossesso rate scelta (1, 1)

end A91

/-! ## Art. 92 — Determinazione del reddito complessivo -/
namespace A92

/-- Accounting framework of the company. -/
inductive Bilancio | ias | codiceCivile | microImpresa
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 92 1
«Il reddito complessivo e' determinato apportando all'utile o alla perdita
risultante dal conto economico … le variazioni in aumento o in diminuzione».
-/
def redditoComplessivo (utileContoEconomico variazioniAumento variazioniDiminuzione : Euro) : Euro :=
  utileContoEconomico + variazioniAumento - variazioniDiminuzione

/-- @fonte tu_imposte_redditi 92 1
«In caso di attivita' che fruiscono di regimi di parziale o totale
detassazione del reddito, le relative perdite fiscali assumono rilevanza nella
stessa misura in cui assumerebbero rilevanza i risultati positivi.»
`quotaImponibile` = taxable fraction of a positive result. -/
def perditaRilevante (perdita : Euro) (quotaImponibile : Quota) : Euro := applicaQuota perdita quotaImponibile

/-- @fonte tu_imposte_redditi 92 1
IAS adopters and civil-code preparers other than micro-enterprises that did
not opt for ordinary or abridged accounts follow «anche in deroga …, i
criteri di qualificazione, imputazione temporale e classificazione in
bilancio previsti dai rispettivi principi contabili» (derivazione rafforzata).
`micro` with `optatoOrdinario` counts as civil-code preparer. -/
def derivazioneRafforzata (b : Bilancio) (optatoOrdinario : Bool) : Bool :=
  match b with
  | .ias | .codiceCivile => true
  | .microImpresa => optatoOrdinario

/-- @fonte tu_imposte_redditi 92 2
Civil-code preparers (not micro-enterprises without the option) apply, as far
as compatible, the implementing rules of artt. 164 c. 1 and 165 c. 1. -/
def applicaDecretiAttuativi (b : Bilancio) (optatoOrdinario : Bool) : Bool :=
  b == .codiceCivile || (b == .microImpresa && optatoOrdinario)

/-- @fonte tu_imposte_redditi 92 3
For companies under mandatory statutory audit, correction of non-material
accounting errors is relevant if made by the approval of the accounts of the
year after the error year «e, comunque, entro la data di inizio di accessi,
ispezioni, verifiche …» of which they had formal knowledge. Dates as days. -/
def correzioneRilevante (revisioneObbligatoria erroreRilevante : Bool)
    (dataCorrezione approvazioneBilancioSuccessivo : Giorno) (inizioControllo : Option Giorno) : Bool :=
  revisioneObbligatoria && !erroreRilevante && dataCorrezione ≤ approvazioneBilancioSuccessivo &&
    (match inizioControllo with | some d => dataCorrezione < d | none => true)

end A92

/-! ## Art. 93 — Riporto delle perdite -/
namespace A93

/-- @fonte tu_imposte_redditi 93 1
A loss «puo' essere computata in diminuzione del reddito dei periodi d'imposta
successivi in misura non superiore all'80 per cento del reddito imponibile di
ciascuno di essi e per l'intero importo che trova capienza in tale ammontare».
For subjects with an exempt-profit regime, the loss is carried only for the
part exceeding the exempt profit of previous years; it is reduced by exempt
income (other than art. 96) exceeding the costs disallowed under art. 118
c. 10. Returns the carry-forward loss of the period. -/
def perditaRiportabile (perdita utileEsentePregresso proventiEsenti componentiNonDedotti118c10 : Euro) : Euro :=
  max 0 (perdita - utileEsentePregresso - max 0 (proventiEsenti - componentiNonDedotti118c10))

/-- @fonte tu_imposte_redditi 93 1
The 80 % limit. Returns (used, residual). The last sentence (the difference
can be used so that the tax is offset by credits, withholdings and excesses)
is captured by `utilizzoPerCrediti`. -/
def utilizzo (perditaPregressa reddito : Euro) : Euro × Euro :=
  let u := min perditaPregressa (pct (max 0 reddito) 80 100)
  (u, perditaPregressa - u)

/-- @fonte tu_imposte_redditi 93 1
«Detta differenza potra' tuttavia essere computata … in misura tale che
l'imposta corrispondente al reddito imponibile risulti compensata da eventuali
crediti di imposta, ritenute …, versamenti in acconto, e dalle eccedenze di
cui all'articolo 89.» Taxable income that must remain so that its 24 % tax
equals the credits; the difference may be deducted up to the rest. -/
def utilizzoPerCrediti (differenza reddito crediti : Euro) : Euro :=
  let redditoDaLasciare := crediti * 100 / 24
  min differenza (max 0 (reddito - redditoDaLasciare))

/-- @fonte tu_imposte_redditi 93 2
Losses of the first three periods from incorporation are carried forward
«entro il limite del reddito imponibile» (no 80 % cap) if they relate to a new
productive activity. `periodo` = 1 for the first period. -/
def utilizzoStartUp (periodo : Nat) (nuovaAttivita : Bool) (perditaPregressa reddito : Euro) : Euro × Euro :=
  if 1 ≤ periodo && periodo ≤ 3 && nuovaAttivita then
    let u := min perditaPregressa (max 0 reddito); (u, perditaPregressa - u)
  else utilizzo perditaPregressa reddito

theorem utilizzo_80 : utilizzo 1000 1000 = (800, 200) := by decide
theorem startUp_100 : utilizzoStartUp 2 true 1000 1000 = (1000, 0) := by decide

/-- Facts for the anti-trading rules, art. 93 cc. 3–5. -/
structure Cambio where
  /-- a majority of the votes in the ordinary meeting transferred or acquired
  by third parties, also temporarily -/
  maggioranzaTrasferita : Bool
  /-- change of sector or product line, or acquisition of a business or
  branch, in the period of the transfer or in the two before or after -/
  modificaAttivitaEntroDuePeriodi : Bool
  /-- c. 4 vitality test: revenues of the core business in the loss year -/
  ricavi : Euro
  /-- average of the two previous years -/
  mediaRicavi : Euro
  costoLavoro : Euro
  mediaCostoLavoro : Euro

/-- @fonte tu_imposte_redditi 93 3
«Le disposizioni del comma 1 non si applicano se le partecipazioni
complessivamente rappresentanti la maggioranza dei diritti di voto … vengono
trasferite … e, inoltre, viene modificata l'attivita' principale» (change of
sector, branch acquisition, in the period of transfer or «nei due successivi
o anteriori»). -/
def limitazione (c : Cambio) : Bool := c.maggioranzaTrasferita && c.modificaAttivitaEntroDuePeriodi

/-- @fonte tu_imposte_redditi 93 3
Losses affected: those at the end of the period before the transfer, or those
at the end of the period of the transfer if it happens «dopo la prima meta'
del medesimo periodo». Returns the losses at the reference date. -/
def perditeInteressate (perditeFinePeriodoPrecedente perditeFinePeriodoCorrente : Euro)
    (giornoTrasferimento durataPeriodo : Nat) : Euro :=
  if 2 * giornoTrasferimento > durataPeriodo then perditeFinePeriodoCorrente
  else perditeFinePeriodoPrecedente

/-- @fonte tu_imposte_redditi 93 4
Comma 3 does not apply if revenues and payroll costs are both «superiore al 40
per cento di quello risultante dalla media degli ultimi due esercizi
anteriori». -/
def vitalita (c : Cambio) : Bool :=
  100 * c.ricavi > 40 * c.mediaRicavi && 100 * c.costoLavoro > 40 * c.mediaCostoLavoro

/-- @fonte tu_imposte_redditi 93 5
If the vitality test passes, losses carry forward up to the economic value of
net equity per a sworn appraisal, less twice the contributions and payments of
the last 24 months (excluding public grants); without the appraisal, up to the
book equity, without counting those contributions. Returns the cap. -/
def limitePatrimonio (valoreEconomicoPerizia : Option Euro) (patrimonioContabile conferimenti24Mesi : Euro) : Euro :=
  match valoreEconomicoPerizia with
  | some v => max 0 (v - 2 * conferimenti24Mesi)
  | none => max 0 (patrimonioContabile - conferimenti24Mesi)

/-- Losses that survive a change of control (cc. 3–5). -/
def perditeAmmesse (c : Cambio) (perdite : Euro) (perizia : Option Euro) (pnContabile conf24 : Euro) : Euro :=
  if !limitazione c then perdite
  else if vitalita c then min perdite (limitePatrimonio perizia pnContabile conf24)
  else 0

/-- @fonte tu_imposte_redditi 93 6
Cc. 3–5 also apply to the carry-forward of excess interest expense (art. 105
c. 5) and of the excess ACE (art. 5 d.lgs. 216/2023). -/
def eccedenzeAmmesse (c : Cambio) (eccedenzaInteressi eccedenzaAce : Euro) (perizia : Option Euro)
    (pnContabile conf24 : Euro) : Euro × Euro :=
  (perditeAmmesse c eccedenzaInteressi perizia pnContabile conf24,
   perditeAmmesse c eccedenzaAce perizia pnContabile conf24)

end A93

end LeanLeggi.Codice.ImposteRedditi.ParteB
