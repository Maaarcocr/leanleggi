import LeanLeggi.Codice.ImposteRedditi.Art348_360
import LeanLeggi.Codice.ImposteRedditi.Art183_186
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), allegato B
«Definizioni rilevanti ai fini dell'imposizione minima globale» (previsto
dall'articolo 308): the 62 definitions (nn. 1–58, 37-bis, 37-ter, 49-bis,
51-bis) of the Pillar Two title, artt. 308–360.

Each definition is a predicate or function over the facts it names; facts
that the definition takes from elsewhere (accounting statements, foreign law,
the OECD Inclusive Framework) are inputs. After the definitions, the
`raccordo` section applies them to the article encodings that took the
defined notion as a Boolean or a parameter (artt. 186, 309, 311, 312, 316,
322, 323, 325, 326, 327, 330, 331, 333, 339-bis).

Note on numbering: the articles cite the permanent establishment as «allegato
B, numero 52» (artt. 312 c. 3, 325 cc. 1–3), but in the annex n. 52 is the CFC
regime and the permanent establishment is n. 53; n. 15 cites the real-estate
vehicle as «numero 56)», which is n. 58. See `AnomalieAllegati`.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteD.AllegatoB
open LeanLeggi.Codice
open LeanLeggi.Codice.ImposteRedditi.ParteD

/-! ## Index of the definitions -/

/-- An entry of the annex: its number, the defined term, and how many
lettere (a), b), …) its first list has (0 if none). -/
structure Voce where
  numero : String
  termine : String
  lettere : Nat
  deriving DecidableEq, Repr

/-- The numbered entries of allegato B with their defined terms (used to check
the cross-references of the articles, see `AnomalieAllegati`). -/
def voci : List Voce :=
  [ ⟨"1", "aliquota minima d'imposta", 0⟩, ⟨"2", "altri crediti d'imposta", 0⟩,
    ⟨"3", "bilancio consolidato", 4⟩, ⟨"4", "casa madre", 0⟩, ⟨"5", "controllante", 0⟩,
    ⟨"6", "controllante capogruppo", 2⟩, ⟨"7", "credito d'imposta negoziabile", 5⟩,
    ⟨"8", "credito d'imposta non negoziabile", 0⟩, ⟨"9", "credito d'imposta rimborsabile non qualificato", 0⟩,
    ⟨"10", "credito d'imposta rimborsabile qualificato", 2⟩, ⟨"11", "credito d'imposta trasferibile", 0⟩,
    ⟨"12", "distorsione competitiva rilevante", 0⟩, ⟨"13", "entita'", 0⟩,
    ⟨"14", "entita' a controllo congiunto", 3⟩, ⟨"15", "entita' assicurativa di investimento", 0⟩,
    ⟨"16", "entita' designata", 0⟩, ⟨"17", "entita' d'investimento", 3⟩,
    ⟨"18", "entita' di servizi pensionistici", 0⟩, ⟨"19", "entita' statale", 4⟩,
    ⟨"20", "entita' sussidiaria a controllo congiunto", 2⟩, ⟨"21", "entita' trasparente", 2⟩,
    ⟨"22", "esercizio", 0⟩, ⟨"23", "fondo d'investimento", 7⟩, ⟨"24", "fondo pensione", 2⟩,
    ⟨"25", "gruppo", 2⟩, ⟨"26", "gruppo a controllo congiunto", 0⟩, ⟨"27", "gruppo multinazionale", 0⟩,
    ⟨"28", "gruppo nazionale", 0⟩, ⟨"29", "imposizione integrativa", 0⟩,
    ⟨"30", "imposta accreditabile non rilevante", 2⟩, ⟨"31", "imposta minima integrativa equivalente", 2⟩,
    ⟨"32", "imposta minima nazionale equivalente", 2⟩, ⟨"33", "imposta minima suppletiva equivalente", 2⟩,
    ⟨"34", "imposte rilevanti semplificate", 3⟩, ⟨"35", "impresa", 2⟩,
    ⟨"36", "impresa a bassa imposizione", 2⟩, ⟨"37", "impresa dichiarante", 0⟩,
    ⟨"37-bis", "incentivo fiscale qualificato", 0⟩, ⟨"37-ter", "limite massimo basato sulla sostanza", 0⟩,
    ⟨"38", "impresa proprietaria", 0⟩, ⟨"39", "organizzazione internazionale", 3⟩,
    ⟨"40", "organizzazione senza scopo di lucro", 6⟩, ⟨"41", "Paese", 0⟩,
    ⟨"42", "Paese a bassa imposizione", 0⟩, ⟨"43", "partecipazione", 0⟩,
    ⟨"44", "partecipazione di controllo", 0⟩, ⟨"45", "partecipante intermedia", 0⟩,
    ⟨"46", "partecipante parzialmente posseduta", 0⟩, ⟨"47", "principio contabile autorizzato", 0⟩,
    ⟨"48", "principio contabile conforme", 0⟩, ⟨"49", "redditi passivi", 6⟩,
    ⟨"49-bis", "regime coesistente qualificato", 0⟩, ⟨"50", "reddito o perdita rilevante", 0⟩,
    ⟨"51", "regime di imposizione sull'utile distribuito", 3⟩,
    ⟨"51-bis", "regime qualificato della controllante capogruppo", 0⟩,
    ⟨"52", "regime fiscale delle societa' controllate estere", 0⟩, ⟨"53", "stabile organizzazione", 4⟩,
    ⟨"54", "l'utile da attivita' accessorie al trasporto marittimo internazionale", 0⟩,
    ⟨"55", "utile da trasporto marittimo internazionale", 0⟩,
    ⟨"56", "valore contabile netto dei beni tangibili", 0⟩, ⟨"57", "veicolo di cartolarizzazione", 3⟩,
    ⟨"58", "veicolo di investimento immobiliare", 0⟩ ]

/-- The entry with a given number. -/
def voce (n : String) : Option Voce := voci.find? (·.numero == n)

/-! ## n. 1 — Minimum rate -/

/-- @fonte tu_imposte_redditi all.B 1
«aliquota minima d'imposta»: «il quindici per cento (15%)». -/
def aliquotaMinima : Rapporto := ⟨15, 100⟩

/-- @fonte tu_imposte_redditi 308 1
«Ai fini del presente titolo si applicano le definizioni contenute
nell'allegato B.» The definitions of this file govern artt. 308–360; in
particular the minimum rate of the title (`aliquotaMinimaP2`; the article
encodings also write it out as 15/100, e.g. artt. 318 c. 1, 330, 334 c. 2,
336 c. 2, 348) is the one of n. 1. -/
theorem aliquotaMinima_titolo : aliquotaMinimaP2 = aliquotaMinima := rfl

/-- `r` is below the minimum rate (positive denominators). -/
def sottoMinima (r : Rapporto) : Bool := r.lt aliquotaMinima

/-! ## nn. 13, 4, 6, 5 — Entities and parents -/

/-- Facts on a person or body for n. 13. -/
structure FattiEntita where
  personaGiuridica : Bool := false
  personaFisica : Bool := false
  /-- keeps its own accounts -/
  scrittureContabiliProprie : Bool := false
  /-- the State, a central or local political or administrative subdivision,
  or a body performing state functions -/
  statoOSuddivisioneOFunzioniStatali : Bool := false
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 13
«entita'»: «qualsiasi persona giuridica o qualsiasi soggetto, diverso da una
persona fisica, che predispone proprie scritture contabili. Questo termine non
include lo Stato o una sua suddivisione politica o amministrativa centrale,
locale o ente che svolge funzioni statali». -/
def entita (f : FattiEntita) : Bool :=
  (f.personaGiuridica || (!f.personaFisica && f.scrittureContabiliProprie)) && !f.statoOSuddivisioneOFunzioniStatali

/-- @fonte tu_imposte_redditi all.B 4
«casa madre»: «un'entita' che include nel proprio bilancio il valore
dell'utile o perdita contabile netta di una stabile organizzazione». -/
def casaMadre (eEntita includeUtileStabileOrganizzazione : Bool) : Bool :=
  eEntita && includeUtileStabileOrganizzazione

/-- @fonte tu_imposte_redditi all.B 6
«controllante capogruppo»: «a) una entita' che detiene, direttamente o
indirettamente, una partecipazione di controllo in qualsiasi altra entita' e
che non e' detenuta, direttamente o indirettamente, da un'altra entita' con una
partecipazione di controllo in essa; o b) la casa madre di un gruppo quale
definito al numero 25), lettera b)». -/
def controllanteCapogruppo (eEntita detieneControlloInAltraEntita controllataDaAltraEntita
    casaMadreGruppoLetteraB : Bool) : Bool :=
  (eEntita && detieneControlloInAltraEntita && !controllataDaAltraEntita) || casaMadreGruppoLetteraB

/-- @fonte tu_imposte_redditi all.B 5
«controllante»: «una controllante capogruppo che non e' un'entita' esclusa,
una partecipante intermedia o una partecipante parzialmente posseduta». -/
def controllante (capogruppo esclusa intermedia parzialmentePosseduta : Bool) : Bool :=
  (capogruppo && !esclusa) || intermedia || parzialmentePosseduta

/-! ## nn. 2, 7–11 — Tax credits -/

/-- A tax credit, as granted by the law of a country. -/
structure CreditoImposta where
  nominale : Euro
  /-- refundable in whole or in part -/
  rimborsabile : Bool := false
  /-- the part designed to be paid in cash or cash equivalents within four
  years of the date on which the entity is entitled to it (n. 10) -/
  quotaPagabileEntro4Anni : Euro := 0
  /-- amount creditable or refundable by virtue of a qualifying or
  non-qualifying imputation tax (n. 10, last period) -/
  daImpostaAccreditabile : Euro := 0
  /-- n. 11: can be transferred under the civil and tax law of the granting country -/
  cedibile : Bool := false
  /-- n. 2: usable by the original holder to offset its own covered taxes -/
  compensabileConImposteRilevanti : Bool := true
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 2
«altri crediti d'imposta»: «crediti di imposta non rimborsabili e non
trasferibili che possono essere utilizzati dal titolare originario per
compensare i propri debiti per imposte rilevanti». -/
def altroCreditoImposta (c : CreditoImposta) : Bool :=
  !c.rimborsabile && !c.cedibile && c.compensabileConImposteRilevanti

/-- @fonte tu_imposte_redditi all.B 10
«credito d'imposta rimborsabile qualificato»: a) a refundable credit
«concepito in modo tale da dover essere pagato in contanti o equivalente a
contanti … entro quattro anni»; b) if partly refundable, «la parte … che e'
pagabile in contanti … entro quattro anni». It «non include alcun ammontare
di imposta accreditabile o rimborsabile in virtu' di un'imposta accreditabile
rilevante o … non rilevante». Returns the qualified amount (the whole credit
in case a)). -/
def quotaRimborsabileQualificata (c : CreditoImposta) : Euro :=
  if c.rimborsabile then max 0 (min c.nominale c.quotaPagabileEntro4Anni - c.daImpostaAccreditabile) else 0

/-- @fonte tu_imposte_redditi all.B 9
«credito d'imposta rimborsabile non qualificato»: «un credito d'imposta che
non e' un credito d'imposta rimborsabile qualificato, ma che e' rimborsabile
in tutto o in parte». Returns the non-qualified refundable amount. -/
def quotaRimborsabileNonQualificata (c : CreditoImposta) : Euro :=
  if c.rimborsabile then c.nominale - quotaRimborsabileQualificata c else 0

/-- @fonte tu_imposte_redditi all.B 11
«credito d'imposta trasferibile»: «un credito d'imposta che puo' essere
oggetto di una o piu' cessioni in base alla normativa civilistica e fiscale
del Paese che ha istituito il credito»; transferable credits are either
marketable (n. 7) or non-marketable (n. 8). -/
def creditoTrasferibile (c : CreditoImposta) : Bool := c.cedibile

/-- Holder of a transferable credit (n. 7). -/
inductive Titolare
  /-- the entity to which it was originally granted -/
  | originario
  /-- a later holder -/
  | successivo
  deriving DecidableEq, Repr

/-- Relation between two parties for n. 7 d). -/
structure RelazioneSoggetti where
  /-- highest profit share (percent) held, directly or indirectly, by one in
  the other, or by a common third party in each of the two -/
  quotaUtiliMassimaPct : Nat
  /-- same, for voting rights (relevant for companies) -/
  quotaVotiMassimaPct : Nat
  societa : Bool
  /-- one controls the other, also de facto, or both are controlled by a third -/
  controlloAncheDiFatto : Bool
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 7
d) 1) «soggetti terzi»: those in which one holds, directly or indirectly,
«meno del 50 per cento del diritto agli utili e, nei casi di societa', anche
dei diritti di voto» in the other, or in which a third holds less than 50 %
in both. -/
def soggettiTerzi (r : RelazioneSoggetti) : Bool :=
  r.quotaUtiliMassimaPct < 50 && (!r.societa || r.quotaVotiMassimaPct < 50)

/-- @fonte tu_imposte_redditi all.B 7
d) 2) «parti correlate»: «i soggetti diversi dai soggetti terzi ed in ogni
caso i soggetti nei quali uno ha il controllo, anche di fatto, dell'altro o
sono entrambi sotto il controllo di un terzo soggetto». -/
def partiCorrelate (r : RelazioneSoggetti) : Bool := !soggettiTerzi r || r.controlloAncheDiFatto

/-- @fonte tu_imposte_redditi all.B 7
e) 2) the discount rate is the yield of a government bond of the granting
country «avente una durata analoga al periodo minimo di utilizzo del credito
di imposta, con il limite massino di durata quinquennale»: duration in years
of the reference bond. -/
def durataTitoloRiferimento (periodoMinimoUtilizzoAnni : Nat) : Nat := min periodoMinimoUtilizzoAnni 5

/-- @fonte tu_imposte_redditi all.B 7
e) 1) the value is «pari al suo valore nominale ovvero alla porzione dello
stesso non ancora utilizzata»; e) 3) the cash flows are, for each year, «pari
all'ammontare massimo del valore del credito di imposta che in detto periodo
puo' essere utilizzato in compensazione». Flows of a residual value given
the yearly maxima (year 1 first): each year uses the lesser of the maximum
and what is left. -/
def flussiCredito (valoreResiduo : Euro) (massimiAnnui : List Euro) : List (Nat × Euro) :=
  let (_, _, acc) := massimiAnnui.foldl (fun (st : Euro × Nat × List (Nat × Euro)) m =>
    let (resto, t, acc) := st
    let f := max 0 (min resto m)
    (resto - f, t + 1, acc ++ [(t + 1, f)])) (valoreResiduo, 0, [])
  acc

/-- @fonte tu_imposte_redditi all.B 7
e) the net present value of the flows (year index, amount) at the rate of
e) 2) (num/den per year), each flow discounted for its own number of years. -/
def valoreAttualeNetto (tasso : Rapporto) (flussi : List (Nat × Euro)) : Euro :=
  flussi.foldl (fun acc (t, f) =>
    let d := (tasso.den + tasso.num) ^ t
    acc + (if d = 0 then 0 else f * tasso.den ^ t / d)) 0

/-- @fonte tu_imposte_redditi all.B 7
c) the reference value «e' pari all'80 per cento del valore attuale netto
del credito di imposta»: `prezzo` is not below it. -/
def nonInferioreAl80PctVan (prezzo van : Euro) : Bool := 100 * prezzo ≥ 80 * van

/-- Facts for the two conditions of n. 7. -/
structure CondizioniNegoziabilita where
  titolare : Titolare
  /-- a) 1): the law of the granting country allows transfer to a third party
  in the grant year or by the end of the fifteenth month after it -/
  cedibileATerziEntro15Mesi : Bool := false
  /-- a) 2): the law allows further transfers to third parties in the year of
  transfer to the later holder -/
  ulterioriCessioniNelloStessoEsercizio : Bool := false
  /-- a) 2): with no stricter legal constraints than for the original holder -/
  vincoliNonPiuStringenti : Bool := false
  /-- b) 1): transfer to a third party: months after the end of the year in
  which the conditions were met, and price -/
  cessioneATerzo : Option (Nat × Euro) := none
  /-- b) 1): if not transferred or transferred to a related party: price of
  similar transactions between third parties in the window, if any -/
  prezzoTransazioniSimilari : Option Euro := none
  /-- b) 2): price paid to a third party by the later holder -/
  acquistoDaTerzo : Option Euro := none
  /-- c), e): net present value of the credit -/
  valoreAttualeNetto : Euro
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 7
a) «la condizione legale»: 1) original holder: the law «ne prevede la
cedibilita' a favore di un soggetto terzo nell'esercizio … o entro la fine
del quindicesimo mese successivo»; 2) later holder: further transfers to
third parties are allowed in the same year, «a condizione che la cessione non
sia assoggettata a vincoli legali piu' stringenti». -/
def condizioneLegale (n : CondizioniNegoziabilita) : Bool :=
  match n.titolare with
  | .originario => n.cedibileATerziEntro15Mesi
  | .successivo => n.ulterioriCessioniNelloStessoEsercizio && n.vincoliNonPiuStringenti

/-- @fonte tu_imposte_redditi all.B 7
b) «la condizione di mercato»: 1) original holder: transferred to a third
party by the end of the fifteenth month at a price not below c), or, «se non
ceduto o ceduto a favore di parti correlate», similar third-party market
transactions at not below c) in that window; 2) later holder: bought from a
third party at not below c). -/
def condizioneMercato (n : CondizioniNegoziabilita) : Bool :=
  match n.titolare with
  | .originario =>
    match n.cessioneATerzo with
    | some (mesi, prezzo) => mesi ≤ 15 && nonInferioreAl80PctVan prezzo n.valoreAttualeNetto
    | none =>
      match n.prezzoTransazioniSimilari with
      | some p => nonInferioreAl80PctVan p n.valoreAttualeNetto
      | none => false
  | .successivo =>
    match n.acquistoDaTerzo with
    | some p => nonInferioreAl80PctVan p n.valoreAttualeNetto
    | none => false

/-- @fonte tu_imposte_redditi all.B 7
«credito d'imposta negoziabile»: «un credito d'imposta trasferibile … che
rispetta le seguenti due condizioni che debbono essere valutate separatamente
in capo al … titolare originario ed in capo al … titolare successivo». -/
def creditoNegoziabile (c : CreditoImposta) (n : CondizioniNegoziabilita) : Bool :=
  creditoTrasferibile c && condizioneLegale n && condizioneMercato n

/-- @fonte tu_imposte_redditi all.B 8
«credito d'imposta non negoziabile»: «un credito d'imposta trasferibile che
non soddisfa una o piu' condizioni per essere definito credito d'imposta
negoziabile». -/
def creditoNonNegoziabile (c : CreditoImposta) (n : CondizioniNegoziabilita) : Bool :=
  creditoTrasferibile c && !creditoNegoziabile c n

theorem credito_qualificato_parziale :
    quotaRimborsabileQualificata { nominale := 1000, rimborsabile := true, quotaPagabileEntro4Anni := 600 } = 600 ∧
    quotaRimborsabileNonQualificata { nominale := 1000, rimborsabile := true, quotaPagabileEntro4Anni := 600 } = 400 := by
  decide

/-- Sold by the originator at month 15 for 80 out of an NPV of 100: marketable;
at 79, not. -/
theorem negoziabile_80pct :
    creditoNegoziabile { nominale := 120, cedibile := true }
      { titolare := .originario, cedibileATerziEntro15Mesi := true, cessioneATerzo := some (15, 80),
        valoreAttualeNetto := 100 } = true ∧
    creditoNonNegoziabile { nominale := 120, cedibile := true }
      { titolare := .originario, cedibileATerziEntro15Mesi := true, cessioneATerzo := some (15, 79),
        valoreAttualeNetto := 100 } = true := by
  decide

/-- 1000 usable at most 500 a year, at 10 %: 500/1.1 + 500/1.21 = 454 + 413. -/
theorem van_esempio : valoreAttualeNetto ⟨10, 100⟩ (flussiCredito 1000 [500, 500, 500]) = 867 := by decide

/-! ## nn. 47, 48, 3, 12 — Accounting standards and consolidated statements -/

/-- The GAAP jurisdictions named in n. 48 (others: `altra`). -/
inductive GiurisdizioneGaap
  | australia | brasile | canada | statoMembroUE | statoMembroSEE | hongKong | giappone | messico
  | nuovaZelanda | cina | india | corea | russia | singapore | svizzera | regnoUnito | statiUniti
  | altra (id : Nat)
  deriving DecidableEq, Repr

/-- A set of accounting standards. -/
inductive PrincipioContabile
  /-- IFRS, or IFRS as adopted by the Union under reg. (CE) 1606/2002 -/
  | ifrs
  /-- generally accepted accounting principles of a jurisdiction -/
  | gaap (g : GiurisdizioneGaap)
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 48
«principio contabile conforme»: «i principi contabili internazionali (IFRS o
IFRS adottati dall'Unione …) e i principi contabili generalmente accettati di
Australia, Brasile, Canada, Stati membri dell'Unione europea, Stati membri
dello Spazio economico europeo, Hong Kong (Cina), Giappone, Messico, Nuova
Zelanda, Repubblica popolare cinese, Repubblica dell'India, Repubblica di
Corea, Russia, Singapore, Svizzera, Regno Unito e Stati Uniti d'America». -/
def principioConforme : PrincipioContabile → Bool
  | .ifrs => true
  | .gaap (.altra _) => false
  | .gaap _ => true

/-- @fonte tu_imposte_redditi all.B 47
«principio contabile autorizzato»: for an entity, «i principi contabili
generalmente accettati approvati da un organismo contabile autorizzato nel
Paese in cui e' localizzata l'impresa»; the authorized body is the one
«avente autorita' giuridica in un Paese per prescrivere, stabilire o
accettare principi contabili a fini di rendicontazione finanziaria». -/
def principioAutorizzato (gaapDelPaeseDiLocalizzazione approvatoDaOrganismoConAutoritaGiuridica : Bool) : Bool :=
  gaapDelPaeseDiLocalizzazione && approvatoDaOrganismoConAutoritaGiuridica

/-- The kind of consolidated statement under n. 3. -/
inductive TipoBilancioConsolidato
  /-- a) drawn up under an accepted standard, line by line as a single economic unit -/
  | letteraA
  /-- b) for a group of n. 25 b), drawn up under an accepted standard -/
  | letteraB
  /-- c) the UPE's a)/b) statement not under an accepted standard, adjusted to
  prevent material competitive distortions -/
  | letteraC
  /-- d) the statement the UPE would have had to draw up -/
  | letteraD
  deriving DecidableEq, Repr

/-- Facts on the statement the UPE actually draws up. -/
structure FattiBilancio where
  /-- a statement is actually drawn up -/
  redatto : Bool
  /-- under an accepted standard (n. 48) -/
  principioConforme : Bool
  /-- the group is one of n. 25 b) (an entity with PEs) -/
  gruppoLetteraB : Bool := false
  /-- assets, liabilities, income, expenses and cash flows of the entity and
  of those in which it holds a controlling interest are presented as those of
  a single economic unit -/
  unicoSoggettoEconomico : Bool := false
  /-- c): adjusted afterwards to prevent material competitive distortions -/
  rettificatoPerDistorsioni : Bool := false
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 3
«bilancio consolidato»: a) the statement under an accepted standard where the
entity and those it controls «sono indicati come quelli di un unico soggetto
economico»; b) for groups of n. 25 b), the statement under an accepted
standard; c) the a)/b) statement of the UPE «che non e' redatto secondo un
principio contabile conforme e che e' stato successivamente rettificato per
evitare distorsioni competitive rilevanti»; d) otherwise, the statement the
UPE would have drawn up if obliged, under authorized standards (accepted, or
others adjusted for material distortions). -/
def tipoBilancioConsolidato (f : FattiBilancio) : TipoBilancioConsolidato :=
  if !f.redatto then .letteraD
  else if f.principioConforme then
    if f.gruppoLetteraB then .letteraB else if f.unicoSoggettoEconomico then .letteraA else .letteraD
  else if f.rettificatoPerDistorsioni && (f.gruppoLetteraB || f.unicoSoggettoEconomico) then .letteraC
  else .letteraD

/-- 75 million euro, in cents. -/
def euro75Milioni : Euro := 7500000000

/-- @fonte tu_imposte_redditi all.B 12
«distorsione competitiva rilevante»: the application of a GAAP (or of one of
its procedures) that in a year causes «una variazione complessiva nella
contabilizzazione di componenti reddituali superiore a 75 milioni di euro
rispetto all'importo che sarebbe stato determinato applicando i principi
contabili internazionali». `variazione` = amount under the GAAP − amount
under IFRS (either sign). -/
def distorsioneCompetitivaRilevante (variazione : Euro) : Bool :=
  variazione > euro75Milioni || variazione < -euro75Milioni

theorem distorsione_soglia :
    distorsioneCompetitivaRilevante euro75Milioni = false ∧
    distorsioneCompetitivaRilevante (euro75Milioni + 1) = true ∧
    distorsioneCompetitivaRilevante (-euro75Milioni - 1) = true := by decide

/-! ## nn. 14, 20, 26 — Joint ventures -/

/-- Facts on an entity for n. 14. -/
structure FattiControlloCongiunto where
  /-- its results are accounted for under the equity method in the UPE's consolidated statement -/
  metodoPatrimonioNetto : Bool
  /-- UPE's direct or indirect ownership interest, percent -/
  quotaCapogruppoPct : Nat
  /-- a) it is the UPE of a group applying the Directive or the OECD rules -/
  capogruppoDiGruppoSoggetto : Bool := false
  /-- b) an excluded entity (art. 311) -/
  esclusa : Bool := false
  /-- c) held directly by an excluded entity of a group and: -/
  detenutaDirettamenteDaEsclusa : Bool := false
  /-- c) 1) operates (almost) exclusively to hold assets or invest funds for its investors -/
  soloDetenzioneOInvestimento : Bool := false
  /-- c) 2) carries on activities ancillary to those of an excluded entity -/
  attivitaAccessorieAEsclusa : Bool := false
  /-- c) 3) its income is excluded under art. 323 c. 2 b) and c) -/
  redditoEscluso323 : Bool := false
  /-- «4)» held by a group composed only of excluded entities -/
  detenutaDaGruppoDiSoleEscluse : Bool := false
  /-- «5)» a joint-venture subsidiary -/
  sussidiariaControlloCongiunto : Bool := false
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 14
«entita' a controllo congiunto»: an entity accounted for «con il metodo del
patrimonio netto nel bilancio consolidato della controllante capogruppo a
condizione che quest'ultima detenga in essa, direttamente o indirettamente,
una partecipazione pari o superiore al 50 per cento», excluding a) the UPE of
a group applying the Directive or OECD rules, b) an excluded entity, c) an
entity held directly by an excluded entity that 1) only holds assets or
invests for its investors, 2) carries on activities ancillary to an excluded
entity, or 3) whose income is excluded under art. 323 c. 2 b), c); and
(numbered «4)», «5)» under c) but read as further exclusions, see
`AnomalieAllegati`) an entity held by a group of only excluded entities and a
JV subsidiary. -/
def entitaControlloCongiunto (f : FattiControlloCongiunto) : Bool :=
  f.metodoPatrimonioNetto && f.quotaCapogruppoPct ≥ 50
  && !f.capogruppoDiGruppoSoggetto && !f.esclusa
  && !(f.detenutaDirettamenteDaEsclusa && (f.soloDetenzioneOInvestimento || f.attivitaAccessorieAEsclusa || f.redditoEscluso323))
  && !f.detenutaDaGruppoDiSoleEscluse && !f.sussidiariaControlloCongiunto

/-- @fonte tu_imposte_redditi all.B 20
«entita' sussidiaria a controllo congiunto»: a) an entity consolidated «voce
per voce nel bilancio consolidato di una entita' a controllo congiunto» under
accepted standards (or that would be, had the JV been obliged to consolidate);
b) a PE whose main entity is a JV or an a) entity, as a separate JV
subsidiary. -/
def sussidiariaControlloCongiunto (consolidataVoceVoceDaJV soCasaMadreJVOSussidiaria : Bool) : Bool :=
  consolidataVoceVoceDaJV || soCasaMadreJVOSussidiaria

/-- @fonte tu_imposte_redditi all.B 26
«gruppo a controllo congiunto»: «una entita' a controllo congiunto di cui al
numero 14) e le sue entita' sussidiarie a controllo congiunto di cui al
numero 20)». Membership: the JV itself, or a JV subsidiary of that JV. -/
def membroGruppoControlloCongiunto (eLaJV sussidiariaDiQuellaJV : Bool) : Bool :=
  eLaJV || sussidiariaDiQuellaJV

/-! ## nn. 23, 58, 15, 17, 18, 24, 19, 39, 40 — Funds and excluded entities -/

/-- Facts for n. 23 a)–g). -/
structure FattiFondo where
  aggregaAttivitaPluralitaInvestitoriNonCollegati : Bool  -- a)
  politicaInvestimentoDefinita : Bool                    -- b)
  riduceCostiORipartisceRischio : Bool                   -- c)
  finalitaRedditiOProtezione : Bool                      -- d)
  rendimentoInBaseAlConferimento : Bool                  -- e)
  regolamentato : Bool                                   -- f)
  gestoreProfessionale : Bool                            -- g)
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 23
«fondo d'investimento»: an entity or legal arrangement meeting «tutte le
seguenti condizioni»: a) pools assets of many investors, some unconnected;
b) invests under a defined policy; c) lets investors cut transaction,
research and analysis costs or spread risk; d) mainly generates investment
income or gains or protects against events; e) investors are entitled to a
return based on their contribution; f) the fund or its manager is subject
to the investment-fund regulation (AML and investor protection); g) managed
by professional fund managers on behalf of the investors. -/
def fondoInvestimento (f : FattiFondo) : Bool :=
  f.aggregaAttivitaPluralitaInvestitoriNonCollegati && f.politicaInvestimentoDefinita
  && f.riduceCostiORipartisceRischio && f.finalitaRedditiOProtezione
  && f.rendimentoInBaseAlConferimento && f.regolamentato && f.gestoreProfessionale

/-- @fonte tu_imposte_redditi all.B 58
«veicolo di investimento immobiliare»: an entity whose assets are mainly real
estate and whose equity is widely held, where the taxation of its income
gives, «entro il periodo di imposta successivo, un unico livello di
imposizione» at the entity or its owners. -/
def veicoloInvestimentoImmobiliare (prevalentementeImmobili ampiamenteDiffusa unicoLivelloEntroPeriodoSuccessivo : Bool) : Bool :=
  prevalentementeImmobili && ampiamenteDiffusa && unicoLivelloEntroPeriodoSuccessivo

/-- @fonte tu_imposte_redditi all.B 15
«entita' assicurativa di investimento»: an entity that would meet n. 23 or
the real-estate vehicle definition («di cui al numero 56)», i.e. n. 58), «se
non fosse costituita in relazione a passivita' derivanti da un contratto
assicurativo o di rendita e non fosse interamente posseduta da una o piu'
imprese assicurative dello stesso gruppo soggette a regolamentazione».
`soddisferebbeFondoOVeicolo` = n. 23 or n. 58 would hold but for those two
facts. -/
def entitaAssicurativaInvestimento (soddisferebbeFondoOVeicolo costituitaPerPassivitaAssicurative
    interamentePossedutaDaAssicurazioniRegolamentate : Bool) : Bool :=
  soddisferebbeFondoOVeicolo && costituitaPerPassivitaAssicurative && interamentePossedutaDaAssicurazioniRegolamentate

/-- Facts for n. 17. -/
structure FattiEntitaInvestimento where
  /-- a) an investment fund (n. 23) or real-estate vehicle (n. 58) -/
  fondoOVeicolo : Bool
  /-- b) percent of capital held directly by a) entities or through them -/
  capitaleDetenutoDaAPct : Nat := 0
  /-- b) holds (almost) exclusively assets or invests funds for its investors -/
  soloDetenzioneOInvestimento : Bool := false
  /-- c) percent of value held by a) entities -/
  valoreDetenutoDaAPct : Nat := 0
  /-- c) its income is substantially dividends or gains excluded under art. 323 c. 2 b), c) -/
  redditoSoloDividendiEsclusi : Bool := false
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 17
«entita' d'investimento»: a) an investment fund or real-estate vehicle; b) an
entity «il cui capitale e' detenuto per almeno il 95 per cento» by a) entities
that (almost) exclusively holds assets or invests for its investors; c) an
entity «il cui valore e' detenuto per almeno l'85 per cento» by an a) entity
whose income is substantially excluded dividends or gains. -/
def entitaInvestimento (f : FattiEntitaInvestimento) : Bool :=
  f.fondoOVeicolo
  || (f.capitaleDetenutoDaAPct ≥ 95 && f.soloDetenzioneOInvestimento)
  || (f.valoreDetenutoDaAPct ≥ 85 && f.redditoSoloDividendiEsclusi)

/-- @fonte tu_imposte_redditi all.B 18
«entita' di servizi pensionistici»: an entity established and operated
(almost) exclusively to invest funds for the n. 24 a) entities or for
activities ancillary to their regulated activities, «a condizione che …
faccia parte dello stesso gruppo» as those entities. -/
def entitaServiziPensionistici (investePerFondiPensioneOAccessoria stessoGruppo : Bool) : Bool :=
  investePerFondiPensioneOAccessoria && stessoGruppo

/-- @fonte tu_imposte_redditi all.B 24
«fondo pensione»: a) an entity established and operated (almost)
exclusively to administer or provide pension benefits to individuals, if
1) regulated as such by that country, or 2) the benefits are secured by
national rules and funded by a pool of assets held through a trust; b) a
pension services entity (n. 18). -/
def fondoPensione (gestitaPerPrestazioniPensionistiche regolamentata garantitaEFinanziataTrust
    entitaServiziPensionistici : Bool) : Bool :=
  (gestitaPerPrestazioniPensionistiche && (regolamentata || garantitaEFinanziataTrust)) || entitaServiziPensionistici

/-- Facts for n. 19. -/
structure FattiEntitaStatale where
  /-- a) part of a State or wholly state-owned (including subdivisions and local authorities) -/
  parteOProprietaStatale : Bool
  /-- b) carries on a trade or business -/
  attivitaCommerciale : Bool
  /-- b) 1) main purpose: a governmental function -/
  funzioneStatale : Bool
  /-- b) 2) main purpose: managing or investing the State's assets -/
  gestioneBeniStato : Bool
  /-- c) accountable to the State, with an annual report -/
  relazioneAnnualeAlloStato : Bool
  /-- d) assets vest in the State on dissolution and net earnings go only to it -/
  beniEUtiliAlloStato : Bool
  /-- central bank (included by the last period) -/
  bancaCentrale : Bool := false
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 19
«entita' statale»: meets «tutti i seguenti criteri»: a) part of a State or
wholly state-owned; b) no trade or business, with main purpose 1) a state
function or 2) managing or investing state assets; c) accountable to the
State with an annual report; d) assets and net earnings go to the State.
«Tra le entita' statali sono incluse le Banche centrali.» -/
def entitaStatale (f : FattiEntitaStatale) : Bool :=
  f.bancaCentrale ||
  (f.parteOProprietaStatale && !f.attivitaCommerciale && (f.funzioneStatale || f.gestioneBeniStato)
    && f.relazioneAnnualeAlloStato && f.beniEUtiliAlloStato)

/-- @fonte tu_imposte_redditi all.B 39
«organizzazione internazionale»: an intergovernmental (or supranational)
organization, or a wholly owned agency of it, that a) «e' composto
principalmente da governi», b) has a headquarters agreement with its host
country, c) whose income cannot by law or statute inure to private persons. -/
def organizzazioneInternazionale (compostaDaGoverni accordoDiSede redditoNonAPrivati : Bool) : Bool :=
  compostaDaGoverni && accordoDiSede && redditoNonAPrivati

/-- Facts for n. 40. -/
structure FattiSenzaScopoDiLucro where
  /-- a) 1) exclusively religious, charitable, scientific, artistic, cultural,
  sporting, educational or similar purposes -/
  finalitaIdeali : Bool
  /-- a) 2) professional organization, business league, chamber of commerce,
  labour, agricultural or horticultural organization, civic league or
  organization for social welfare -/
  organizzazioneProfessionaleOCivica : Bool
  /-- b) substantially all income from a) activities is exempt in its country -/
  redditoEsente : Bool
  /-- c) has shareholders or members with a proprietary interest -/
  sociConDiritti : Bool
  /-- d) income or assets go to private persons or non-charitable entities
  other than 1) in its charitable purposes, 2) as reasonable compensation,
  3) as fair market value of property bought -/
  distribuzioneVietata : Bool
  /-- e) on dissolution all assets go to another non-profit or to the State -/
  devoluzioneANonProfitOStato : Bool
  /-- f) carries on a trade or business not directly related to its purposes -/
  attivitaCommercialeNonCollegata : Bool
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 40
«organizzazione senza scopo di lucro»: meets «tutti i seguenti criteri»:
a) established and operated in its country 1) exclusively for ideal purposes
or 2) as a professional, business or civic organization; b) substantially
all a) income exempt; c) no shareholders with rights to its income or
assets; d) no distribution to private or non-charitable persons save
1)–3); e) on dissolution all assets go to a non-profit or the State;
f) no unrelated trade or business. -/
def organizzazioneSenzaScopoDiLucro (f : FattiSenzaScopoDiLucro) : Bool :=
  (f.finalitaIdeali || f.organizzazioneProfessionaleOCivica) && f.redditoEsente && !f.sociConDiritti
  && !f.distribuzioneVietata && f.devoluzioneANonProfitOStato && !f.attivitaCommercialeNonCollegata

/-! ## nn. 21, 22 — Flow-through entities, fiscal year -/

/-- Facts for n. 21. -/
structure FattiTrasparenza where
  /-- treated as fiscally transparent in its country of creation -/
  trasparenteNelPaeseCostituzione : Bool := false
  /-- tax-resident and subject to a covered tax on its income in another country -/
  residenteEAssoggettataAltrove : Bool := false
  /-- transparent in the country where the owner is located -/
  trasparenteNelPaeseDelPartecipante : Bool := false
  /-- last period: not tax-resident and not subject to a covered tax or a
  QDMTT by place of management, creation or similar criteria -/
  nonResidenteNeAssoggettata : Bool := false
  /-- last period a): owners located in a country treating it as transparent -/
  partecipantiInPaeseCheLaConsideraTrasparente : Bool := false
  /-- last period b): its place of business is not in its country of creation -/
  sedeAttivitaFuoriPaeseCostituzione : Bool := false
  /-- last period c): items attributable to a PE -/
  attribuibileAStabileOrganizzazione : Bool := false
  deriving DecidableEq, Repr

/-- The two kinds of flow-through entity of n. 21. -/
inductive QualificaTrasparente | fiscalmenteTrasparente | ibridaInversa
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 21
Last period: an entity «che non e' residente ai fini fiscali e non e'
assoggettata a un'imposta rilevante o a un'imposta minima nazionale
equivalente» is a fiscally transparent entity to the extent that a) its
owners are in a country treating it as transparent, b) its place of
business is not in its country of creation, c) its items are not
attributable to a PE.
@parziale «nella misura in cui» (an entity may be transparent for some items or owners and not others) is reduced to one yes/no per entity–owner pair -/
def trasparentePerPresunzione (f : FattiTrasparenza) : Bool :=
  f.nonResidenteNeAssoggettata && f.partecipantiInPaeseCheLaConsideraTrasparente
  && f.sedeAttivitaFuoriPaeseCostituzione && !f.attribuibileAStabileOrganizzazione

/-- @fonte tu_imposte_redditi all.B 21
«entita' trasparente»: transparent in its country of creation, «a meno che
non sia residente a fini fiscali e assoggettata a un'imposta rilevante … in
un altro Paese»; it is a) «entita' fiscalmente trasparente» to the extent it
is transparent in the owner's country, b) «entita' ibrida inversa» to the
extent it is not; plus the deemed case of the last period.
@parziale «nella misura in cui» (an entity may be transparent for some items or owners and not others) is reduced to one yes/no per entity–owner pair -/
def qualificaTrasparente (f : FattiTrasparenza) : Option QualificaTrasparente :=
  if trasparentePerPresunzione f then some .fiscalmenteTrasparente
  else if f.trasparenteNelPaeseCostituzione && !f.residenteEAssoggettataAltrove then
    some (if f.trasparenteNelPaeseDelPartecipante then .fiscalmenteTrasparente else .ibridaInversa)
  else none

/-- @fonte tu_imposte_redditi all.B 21
«Qualora la partecipazione … sia detenuta indirettamente tramite una catena di
entita' fiscalmente trasparenti, e' considerata come se fosse detenuta tramite
una struttura fiscalmente trasparente.» `catena` = whether each intermediate
holder is fiscally transparent.
@parziale «nella misura in cui» (an entity may be transparent for some items or owners and not others) is reduced to one yes/no per entity–owner pair -/
def tramiteStrutturaTrasparente (catena : List Bool) : Bool := !catena.isEmpty && catena.all id

/-- @fonte tu_imposte_redditi all.B 22
«esercizio»: «il periodo di rendicontazione contabile in relazione al quale
la controllante capogruppo … redige il proprio bilancio consolidato»; if it
does not, «il periodo corrispondente all'anno solare». Returns (first day,
last day). -/
def esercizio (periodoConsolidato : Option (Data × Data)) (anno : Nat) : Data × Data :=
  periodoConsolidato.getD (⟨anno, 1, 1⟩, ⟨anno, 12, 31⟩)

/-! ## nn. 25, 27, 28, 35, 38, 16, 37 — Groups and constituent entities -/

/-- @fonte tu_imposte_redditi all.B 25
«gruppo»: a) the entities linked by ownership or control «che sono incluse
nel bilancio consolidato della controllante capogruppo, nonche' ogni impresa
che ne e' esclusa unicamente a causa delle sue dimensioni, del principio di
rilevanza o perche' detenuta per la vendita»: membership of an entity. -/
def membroGruppoA (collegataPerProprietaOControllo inclusaNelConsolidato
    esclusaSoloPerDimensioniRilevanzaOVendita : Bool) : Bool :=
  collegataPerProprietaOControllo && (inclusaNelConsolidato || esclusaSoloPerDimensioniRilevanzaOVendita)

/-- @fonte tu_imposte_redditi all.B 25
b) «una entita' che ha una o piu' stabili organizzazioni, a condizione che
non faccia parte di un altro gruppo quale definito alla lettera a)». -/
def gruppoLetteraB (eEntita : Bool) (numeroStabiliOrganizzazioni : Nat) (inGruppoA : Bool) : Bool :=
  eEntita && numeroStabiliOrganizzazioni ≥ 1 && !inGruppoA

/-- @fonte tu_imposte_redditi all.B 27
«gruppo multinazionale»: «qualsiasi gruppo comprendente almeno una entita' o
una stabile organizzazione che non e' localizzata nel Paese della
controllante capogruppo». `localizzazioni` = locations of all its entities
and PEs. -/
def gruppoMultinazionale (paeseCapogruppo : Localizzazione) (localizzazioni : List Localizzazione) : Bool :=
  localizzazioni.any (· != paeseCapogruppo)

/-- @fonte tu_imposte_redditi all.B 28
«gruppo nazionale»: «qualsiasi gruppo le cui imprese sono tutte localizzate
nel territorio dello Stato». -/
def gruppoNazionale (localizzazioni : List Localizzazione) : Bool :=
  localizzazioni.all (· == some .italia)

/-- @fonte tu_imposte_redditi all.B 35
«impresa»: a) «qualsiasi entita' che fa parte di un gruppo multinazionale o
nazionale»; b) «qualsiasi stabile organizzazione di una casa madre che fa
parte di un gruppo multinazionale di cui alla lettera a)». -/
def impresa (entitaDelGruppo stabileOrganizzazioneDiCasaMadreDelGruppo gruppoMultinaz : Bool) : Bool :=
  entitaDelGruppo || (stabileOrganizzazioneDiCasaMadreDelGruppo && gruppoMultinaz)

/-- @fonte tu_imposte_redditi all.B 38
«impresa proprietaria»: «una impresa che detiene, direttamente o
indirettamente, una partecipazione in un'altra impresa dello stesso gruppo». -/
def impresaProprietaria (eImpresa detienePartecipazioneInImpresaDelGruppo : Bool) : Bool :=
  eImpresa && detienePartecipazioneInImpresaDelGruppo

/-- @fonte tu_imposte_redditi all.B 16
«entita' designata»: «l'impresa, diversa dalla controllante capogruppo, che e'
stata designata dal gruppo … ad adempiere agli obblighi di comunicazione di
cui all'articolo 351». -/
def entitaDesignata (eImpresa capogruppo designataPer351 : Bool) : Bool :=
  eImpresa && !capogruppo && designataPer351

/-- @fonte tu_imposte_redditi all.B 37
«impresa dichiarante»: «impresa che presenta la comunicazione sulle imposte
di cui all'articolo 309 secondo quanto disposto nell'articolo 351». -/
def impresaDichiarante (eImpresa presentaComunicazione351 : Bool) : Bool :=
  eImpresa && presentaComunicazione351

/-! ## nn. 43–46 — Ownership interests and parents -/

/-- @fonte tu_imposte_redditi all.B 43
«partecipazione»: an equity interest (under the consolidated standards) that
carries rights to profits, capital or reserves; «In caso di partecipazione
indirettamente detenuta, il suo valore deve essere calcolato tenendo in
considerazione l'effetto demoltiplicativo»: the indirect interest along a
chain is the product of the interests. -/
def partecipazioneIndiretta (catena : List Rapporto) : Rapporto :=
  catena.foldl (fun acc r => ⟨acc.num * r.num, acc.den * r.den⟩) ⟨1, 1⟩

/-- @fonte tu_imposte_redditi all.B 44
«partecipazione di controllo»: an interest whereby the holder must
consolidate the entity line by line under an accepted or authorized
standard, or would have to if the UPE were obliged to draw up consolidated
accounts; «si assume che una impresa detenga le partecipazioni di controllo
delle sue stabili organizzazioni». -/
def partecipazioneDiControllo (consolidamentoVoceVoce consolidamentoIpotetico eStabileOrganizzazioneDelTitolare : Bool) : Bool :=
  consolidamentoVoceVoce || consolidamentoIpotetico || eStabileOrganizzazioneDelTitolare

/-- Roles that exclude an entity from nn. 45–46. -/
structure RuoliImpresa where
  capogruppo : Bool := false
  stabileOrganizzazione : Bool := false
  entitaInvestimento : Bool := false
  entitaAssicurativaInvestimento : Bool := false
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 46
«partecipante parzialmente posseduta»: an entity other than the UPE, a PE, an
investment or insurance investment entity, that holds an interest in another
group entity, «i cui diritti agli utili sono detenuti, direttamente o
indirettamente, per piu' del 20 per cento da soggetti terzi» (persons or
entities outside the group). -/
def partecipanteParzialmentePosseduta (r : RuoliImpresa) (detienePartecipazioneNelGruppo : Bool)
    (quotaUtiliTerzi : Rapporto) : Bool :=
  !r.capogruppo && !r.stabileOrganizzazione && !r.entitaInvestimento && !r.entitaAssicurativaInvestimento
  && detienePartecipazioneNelGruppo && (⟨20, 100⟩ : Rapporto).lt quotaUtiliTerzi

/-- @fonte tu_imposte_redditi all.B 45
«partecipante intermedia»: an entity that holds an interest in another group
entity «e che non si configura come controllante capogruppo, partecipante
parzialmente posseduta, stabile organizzazione, entita' d'investimento o
entita' assicurativa d'investimento». -/
def partecipanteIntermedia (r : RuoliImpresa) (detienePartecipazioneNelGruppo : Bool)
    (quotaUtiliTerzi : Rapporto) : Bool :=
  detienePartecipazioneNelGruppo && !r.capogruppo && !r.stabileOrganizzazione && !r.entitaInvestimento
  && !r.entitaAssicurativaInvestimento
  && !partecipanteParzialmentePosseduta r detienePartecipazioneNelGruppo quotaUtiliTerzi

theorem pope_soglia_20 :
    partecipanteParzialmentePosseduta {} true ⟨20, 100⟩ = false ∧
    partecipanteParzialmentePosseduta {} true ⟨21, 100⟩ = true ∧
    partecipanteIntermedia {} true ⟨20, 100⟩ = true := by decide

/-! ## nn. 29, 36, 41, 42, 50 — Low taxation and qualifying income -/

/-- Kinds of jurisdiction. -/
inductive TipoGiurisdizione
  | statoMembroUE | statoTerzo | territorioTerzoConAutonomiaImpositiva | territorioSenzaAutonomiaImpositiva
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 41
«Paese»: «identifica uno Stato membro dell'Unione europea o uno Stato terzo o
un territorio terzo con autonomia impositiva». -/
def ePaese : TipoGiurisdizione → Bool
  | .territorioSenzaAutonomiaImpositiva => false
  | _ => true

/-- @fonte tu_imposte_redditi all.B 42
«Paese a bassa imposizione»: a country «in cui il gruppo … abbia, in
qualsiasi esercizio, un reddito rilevante e sia assoggettato a un'aliquota
d'imposizione effettiva inferiore all'aliquota minima d'imposta». Per year,
on the country's entity values (art. 333). -/
def paeseBassaImposizione (xs : List ValoriImpresa) : Bool :=
  match aliquotaEffettiva xs with
  | some etr => sottoMinima etr
  | none => false

/-- @fonte tu_imposte_redditi all.B 36
«impresa a bassa imposizione»: a) a group entity «localizzata in un Paese a
bassa imposizione»; b) a stateless entity that «ha un reddito rilevante e
un'aliquota d'imposizione effettiva inferiore all'aliquota minima». For a
located entity `valori` are its country's values, for a stateless one its own
(art. 333 c. 5). -/
def impresaBassaImposizione (impresaDelGruppo : Bool) (valori : List ValoriImpresa) : Bool :=
  impresaDelGruppo && paeseBassaImposizione valori

/-- @fonte tu_imposte_redditi all.B 29
«imposizione integrativa»: «la maggiore imposta calcolata in relazione ad un
Paese o ad un'impresa a norma dell'articolo 334»: the country top-up of art.
334 cc. 1–4 (`imposizioneIntegrativaPaese`). The entity top-up, i.e. the
share of the country top-up allocated to an entity by art. 334 c. 7, is
`imposizioneIntegrativaImpresaAllB`. -/
def imposizioneIntegrativa (etr : Option Rapporto) (redditoNetto riduzioneSostanza addizionale qdmtt : Euro)
    (contestazione : ContestazioneQdmtt) : Euro :=
  imposizioneIntegrativaPaese etr redditoNetto riduzioneSostanza addizionale qdmtt contestazione

/-- @fonte tu_imposte_redditi all.B 29
«imposizione integrativa» calculated «in relazione … ad un'impresa»: the
share of the country top-up of art. 334 allocated to the entity in
proportion to its qualifying income (art. 334 c. 7). -/
def imposizioneIntegrativaImpresaAllB (etr : Option Rapporto) (redditoNetto riduzioneSostanza addizionale qdmtt : Euro)
    (contestazione : ContestazioneQdmtt) (redditoImpresa sommaRedditiPositivi : Euro) : Euro :=
  imposizioneIntegrativaImpresa (imposizioneIntegrativa etr redditoNetto riduzioneSostanza addizionale qdmtt contestazione)
    redditoImpresa sommaRedditiPositivi

/-- Outcome of n. 50. -/
inductive EsitoRilevante | redditoRilevante | perditaRilevante
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 50
«reddito o perdita rilevante»: the net accounting result «rettificato
conformemente alle regole di cui alla parte III, titolo I, capi III, VI e
VII» (art. 322 and following); «Per «perdita rilevante» si intende un importo
negativo o pari a zero e per «reddito rilevante» s'intende un importo
positivo». -/
def esitoRilevante (importo : Euro) : EsitoRilevante :=
  if importo > 0 then .redditoRilevante else .perditaRilevante

theorem zero_e_perdita : esitoRilevante 0 = .perditaRilevante := by decide

theorem paese_10pct_basso : paeseBassaImposizione [{ redditoRilevante := 1000, imposteRettificate := 100 }] = true := by
  decide

theorem paese_15pct_non_basso : paeseBassaImposizione [{ redditoRilevante := 1000, imposteRettificate := 150 }] = false := by
  decide

/-! ## nn. 30–34 — Imputation taxes and equivalent rules -/

/-- Beneficial owners listed in n. 30 d). -/
inductive BeneficiarioDividendo
  | entitaStatale | organizzazioneInternazionale | senzaScopoDiLucro | fondoPensione
  /-- investment entity not part of a group -/
  | entitaInvestimentoFuoriGruppo
  | assicurazioneVita
  | personaFisica
  | altro
  deriving DecidableEq, Repr

/-- Facts on a tax accrued or paid by an entity, for n. 30. -/
structure FattiImpostaAccreditabile where
  /-- a covered tax (art. 327) -/
  impostaRilevante : Bool
  /-- refundable to the beneficial owner of a dividend distributed by the
  entity (for a PE's tax: by the main entity) in respect of that dividend -/
  rimborsabileAlBeneficiario : Bool := false
  /-- or usable by the beneficial owner as a credit against a tax other than on that dividend -/
  creditoSuAltroDebito : Bool := false
  /-- refundable to the distributing company -/
  rimborsabileAllaSocieta : Bool := false
  /-- a) refund or credit granted by a country other than the one that levied the covered taxes -/
  concessoDaAltroPaese : Bool := false
  beneficiario : BeneficiarioDividendo := .altro
  /-- b) nominal rate on the dividend at the beneficial owner -/
  aliquotaNominaleBeneficiario : Rapporto := ⟨0, 1⟩
  /-- c) individual resident in the levying country, taxed at not less than the ordinary rate -/
  personaFisicaResidenteAliquotaOrdinaria : Bool := false
  /-- d) resident in the levying country: non-profit or pension fund created and
  managed there (1)), investment entity created and regulated there (2)),
  life insurer located there (3)) -/
  residenteNelPaese : Bool := false
  /-- d) life insurer: dividend received for its pension-fund business and taxed like a pension fund's -/
  assicurazioneComeFondoPensione : Bool := false
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 30
«imposta accreditabile rilevante»: a covered tax refundable or creditable to
the beneficial owner of the dividend «nella misura in cui il rimborso e'
esigibile o il credito e' concesso: a) da un Paese diverso …; b) a un
beneficiario … assoggettato a imposizione a un tasso nominale pari o
superiore all'aliquota minima …; c) a una persona fisica … fiscalmente
residente … assoggettata … a un tasso nominale pari o superiore all'aliquota
d'imposta ordinaria …; o d) a un'entita' statale, a un'organizzazione
internazionale, a un'organizzazione senza scopo di lucro residente, a un fondo
pensione residente, a un'entita' d'investimento residente che non fa parte
di un gruppo …, o a una societa' di assicurazione sulla vita residente» (for
its pension-fund business). -/
def impostaAccreditabileRilevante (f : FattiImpostaAccreditabile) : Bool :=
  let d := match f.beneficiario with
    | .entitaStatale | .organizzazioneInternazionale => true
    | .senzaScopoDiLucro | .fondoPensione | .entitaInvestimentoFuoriGruppo => f.residenteNelPaese
    | .assicurazioneVita => f.residenteNelPaese && f.assicurazioneComeFondoPensione
    | _ => false
  f.impostaRilevante && f.rimborsabileAlBeneficiario
  && (f.concessoDaAltroPaese || !sottoMinima f.aliquotaNominaleBeneficiario
      || (f.beneficiario == .personaFisica && f.personaFisicaResidenteAliquotaOrdinaria) || d)

/-- @fonte tu_imposte_redditi all.B 30
«imposta accreditabile non rilevante»: «qualsiasi imposta, diversa da
un'imposta accreditabile rilevante, maturata o versata da un'impresa, che
e': a) rimborsabile al beneficiario effettivo di un dividendo … o
utilizzabile come credito … a fronte di un debito d'imposta, diverso di un
debito d'imposta relativo a tale dividendo; o b) rimborsabile alla societa'
che distribuisce un dividendo». -/
def impostaAccreditabileNonRilevante (f : FattiImpostaAccreditabile) : Bool :=
  !impostaAccreditabileRilevante f
  && (f.rimborsabileAlBeneficiario || f.creditoSuAltroDebito || f.rimborsabileAllaSocieta)

/-- Facts on a foreign set of rules for nn. 31–33. -/
structure FattiRegolaEstera where
  attuataNelDirittoInterno : Bool
  /-- the country grants benefits related to those rules -/
  beneficiConnessi : Bool
  /-- a): equivalent to the Directive (EU) 2022/2523 or, for third countries, to the OECD rules -/
  conformeDirettivaORegoleOCSE : Bool
  /-- b): administered consistently with them -/
  amministrataCoerentemente : Bool
  deriving DecidableEq, Repr

/-- Common shape of nn. 31–33. -/
def regolaQualificata (f : FattiRegolaEstera) : Bool :=
  f.attuataNelDirittoInterno && !f.beneficiConnessi && f.conformeDirettivaORegoleOCSE && f.amministrataCoerentemente

/-- @fonte tu_imposte_redditi all.B 31
«imposta minima integrativa equivalente»: rules in a country's domestic law,
«a condizione che tale Paese non attribuisca benefici connessi a tali
regole», that a) are equivalent to the Directive or the OECD rules under
which the parent computes and pays its top-up for low-taxed group entities,
b) are administered consistently with them. -/
def impostaMinimaIntegrativaEquivalente (f : FattiRegolaEstera) : Bool := regolaQualificata f

/-- @fonte tu_imposte_redditi all.B 32
«imposta minima nazionale equivalente»: a top-up tax in domestic law, without
related benefits, that a) determines the qualifying income of the entities
there under the Directive / OECD rules and applies the minimum rate to their
excess profits, b) is applied and administered consistently. -/
def impostaMinimaNazionaleEquivalente (f : FattiRegolaEstera) : Bool := regolaQualificata f

/-- @fonte tu_imposte_redditi all.B 32
Last period: for the QDMTT equivalent, income and excess profit «puo' essere
calcolato secondo un principio contabile conforme o autorizzato, con gli
aggiustamenti per rimuovere distorsioni competitive rilevanti, diverso da
quello utilizzato» in the consolidated statement. -/
def principioQdmttEquivalenteAmmesso (conforme autorizzato distorsioniRimosse : Bool) : Bool :=
  conforme || (autorizzato && distorsioniRimosse)

/-- @fonte tu_imposte_redditi all.B 33
«imposta minima suppletiva equivalente»: rules in domestic law, without
related benefits, that a) are equivalent to the Directive / OECD rules under
which a country collects its share of a group's top-up not charged under the
IIR, b) are administered consistently. -/
def impostaMinimaSuppletivaEquivalente (f : FattiRegolaEstera) : Bool := regolaQualificata f

/-- Kinds of «rendiconti finanziari qualificati» (n. 34). -/
inductive RendicontoQualificato
  /-- a) the accounts used for the UPE's consolidated statement -/
  | perConsolidato
  /-- b) separate accounts under accepted or authorized standards, if the
  information is prepared under them and reliable -/
  | separatoAffidabile
  /-- c) for an entity not consolidated line by line for size or materiality,
  the accounts used for the group's CbC report -/
  | perRendicontazionePaesePerPaese
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 34
Which accounts are «rendiconti finanziari qualificati». -/
def rendicontoQualificato (perConsolidato separatoConformeOAutorizzato affidabile
    nonConsolidataPerDimensioni usatoPerCbCR : Bool) : Option RendicontoQualificato :=
  if perConsolidato then some .perConsolidato
  else if separatoConformeOAutorizzato && affidabile then some .separatoAffidabile
  else if nonConsolidataPerDimensioni && usatoPerCbCR then some .perRendicontazionePaesePerPaese
  else none

/-- @fonte tu_imposte_redditi all.B 34
«imposte rilevanti semplificate»: «le imposte sul reddito del Paese riportate
nella voce imposte dei rendiconti finanziari qualificati del gruppo, al netto
degli importi che non rappresentano imposte rilevanti e degli importi relativi
alle posizioni fiscali incerte». -/
def imposteRilevantiSemplificate (imposteVoceImposte nonRilevanti posizioniIncerte : Euro) : Euro :=
  imposteVoceImposte - nonRilevanti - posizioniIncerte

/-! ## nn. 37-bis, 37-ter, 49-bis, 51-bis — Side-by-side package (art. 339-bis) -/

/-- @fonte tu_imposte_redditi all.B 37-bis
«incentivo fiscale qualificato»: «un incentivo fiscale basato sui costi
sostenuti o sul livello di produzione effettuata in un Paese, che riduce
l'importo delle imposte rilevanti, concesso con riferimento a oneri che
concorrono alla formazione del reddito rilevante». -/
def incentivoFiscaleQualificato (basatoSuCostiOProduzioneNelPaese riduceImposteRilevanti
    perOneriNelRedditoRilevante : Bool) : Bool :=
  basatoSuCostiOProduzioneNelPaese && riduceImposteRilevanti && perOneriNelRedditoRilevante

/-- @fonte tu_imposte_redditi all.B 37-ter
«limite massimo basato sulla sostanza»: per country, «pari al 5,5 per cento
dell'importo maggiore tra le spese salariali ammissibili dei dipendenti
ammissibili … e gli ammortamenti, compresi quelli connessi allo sfruttamento
di risorse naturali, … in relazione alle immobilizzazioni materiali
ammissibili»; «In alternativa, a seguito di opzione quinquennale, … pari
all'1 per cento del valore contabile delle immobilizzazioni materiali
ammissibili …, esclusi terreni e altri beni non ammortizzabili».
`valoreContabileAmmortizzabili` already excludes land and other
non-depreciable assets. -/
def limiteMassimoSostanza (opzioneQuinquennale : Bool) (speseSalariali ammortamenti valoreContabileAmmortizzabili : Euro) : Euro :=
  if opzioneQuinquennale then pct valoreContabileAmmortizzabili 1 100
  else pct (max speseSalariali ammortamenti) 55 1000

theorem limite_sostanza_esempio :
    limiteMassimoSostanza false 1000000 2000000 0 = 110000 ∧
    limiteMassimoSostanza true 1000000 2000000 5000000 = 50000 := by decide

/-- @fonte tu_imposte_redditi all.B 49-bis
«regime coesistente qualificato»: «il sistema fiscale nazionale e mondiale di
un Paese che soddisfa i requisiti concordati dal Quadro Inclusivo sul BEPS». -/
def regimeCoesistenteQualificato (sistemaNazionaleEMondiale requisitiQuadroInclusivo : Bool) : Bool :=
  sistemaNazionaleEMondiale && requisitiQuadroInclusivo

/-- @fonte tu_imposte_redditi all.B 51-bis
«regime qualificato della controllante capogruppo»: «il sistema fiscale
nazionale adottato dal Paese di localizzazione della controllante capogruppo
che soddisfa i requisiti concordati dal Quadro Inclusivo sul BEPS». -/
def regimeQualificatoCapogruppo (sistemaNazionaleDelPaeseUpe requisitiQuadroInclusivo : Bool) : Bool :=
  sistemaNazionaleDelPaeseUpe && requisitiQuadroInclusivo

/-! ## nn. 49, 51, 52 — Passive income, distribution tax, CFC -/

/-- A positive income item, for n. 49. -/
inductive ComponentePositivo
  | dividendi            -- a)
  | interessi            -- b)
  | canoniLocazione      -- c) rents for movable or immovable property
  | canoniProprietaIntellettuale -- d)
  | rendite              -- e)
  /-- f) gain on the disposal of property or rights; whether that property
  generated a)–e) income -/
  | plusvalenza (beneGeneratoreDiRedditiPassivi : Bool)
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 49
«redditi passivi»: items included in qualifying income «a condizione che gli
stessi siano assoggettati ad imposizione in capo ad una impresa proprietaria
ai sensi delle disposizioni di un regime delle imprese controllate estere o
per effetto del regime di trasparenza fiscale applicato con riferimento ad
una entita' ibrida»: a) dividends, b) interest, c) rents, d) IP royalties,
e) annuities, f) gains on property generating a)–e) income. -/
def redditoPassivo (c : ComponentePositivo) (nelRedditoRilevante tassatoPressoProprietarioCfcOIbrida : Bool) : Bool :=
  let categoria := match c with
    | .altro => false
    | .plusvalenza g => g
    | _ => true
  categoria && nelRedditoRilevante && tassatoPressoProprietarioCfcOIbrida

/-- Facts on a distribution tax regime (n. 51). -/
structure FattiRegimeUtileDistribuito where
  /-- a) taxes profits only when (deemed) distributed or on certain non-business expenses -/
  impostaSoloSuDistribuzioni : Bool
  /-- b) its rate -/
  aliquota : Rapporto
  /-- c) date since which it has been in force -/
  inVigoreDal : Data
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 51
«regime di imposizione sull'utile distribuito»: a CIT regime that a) taxes
profits only on (deemed) distribution or certain non-business expenses,
b) «applica un'imposta ad un'aliquota pari o superiore all'aliquota minima
d'imposta», c) «era in vigore il 1° luglio 2021 o prima di tale data». -/
def regimeUtileDistribuito (f : FattiRegimeUtileDistribuito) : Bool :=
  f.impostaSoloSuDistribuzioni && !sottoMinima f.aliquota && Data.le f.inVigoreDal ⟨2021, 7, 1⟩

theorem regime_distribuito_data :
    regimeUtileDistribuito ⟨true, ⟨20, 100⟩, ⟨2021, 7, 1⟩⟩ = true ∧
    regimeUtileDistribuito ⟨true, ⟨20, 100⟩, ⟨2021, 7, 2⟩⟩ = false := by decide

/-- Source of a CFC regime (n. 52). -/
inductive FonteRegimeCfc
  | articolo186
  /-- art. 7 of Directive (UE) 2016/1164 -/
  | articolo7Atad
  /-- analogous rules of other countries -/
  | regoleAnaloghe
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 52
«regime fiscale delle societa' controllate estere»: art. 186, art. 7 of
Directive (UE) 2016/1164, or analogous rules, «diverse da quelle relative
all'imposta minima integrativa o dell'imposta minima integrativa
equivalente», under which a direct or indirect shareholder of a foreign
entity (or the main entity of an exempt PE) is taxed on its share of, or all,
the income «indipendentemente dal fatto che tali redditi siano
distribuiti». -/
def regimeCfc (fonte : FonteRegimeCfc) (regolaIIR tassazioneIndipendenteDaDistribuzione : Bool) : Bool :=
  match fonte with
  | .articolo186 | .articolo7Atad => true
  | .regoleAnaloghe => !regolaIIR && tassazioneIndipendenteDaDistribuzione

/-! ## n. 53 — Permanent establishment -/

/-- Facts on a place of business for n. 53. -/
structure FattiSedeAffari where
  /-- a place of business, or a deemed one -/
  sedeDAffari : Bool
  paese : Paese
  /-- a double tax treaty applies -/
  convenzioneApplicabile : Bool := false
  /-- a) treated as a PE under the treaty -/
  soSecondoConvenzione : Bool := false
  /-- a) the country taxes the income attributable to it under a provision
  like art. 7 of the OECD Model -/
  attribuzioneArt7 : Bool := false
  /-- the country has a corporate income tax system -/
  paeseConImpostaSuiRedditi : Bool := true
  /-- b) domestic law taxes its net income like residents' income -/
  tassazioneNettaComeResidenti : Bool := false
  /-- c) would be a PE under the OECD Model with taxing rights under art. 7 -/
  soSecondoModelloOCSE : Bool := false
  /-- d) business carried on outside the main entity's country -/
  attivitaFuoriPaeseCasaMadre : Bool := false
  /-- d) the main entity's country exempts the income attributable to it -/
  esenteNelPaeseCasaMadre : Bool := false
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 53
«stabile organizzazione»: a) a place of business treated as a PE under an
applicable treaty, if the country taxes the attributable income under an
art. 7-like provision; b) without a treaty, a place of business whose net
income the country taxes «con modalita' similari a quelle applicabili per
l'imposizione dei redditi dei propri residenti»; c) if the country has no
income tax, a place of business that would be a PE under the OECD Model; d)
a place of business not under a)–c) through which business is carried on
outside the main entity's country, if that country exempts the income.
Returns the kind (with its location), `none` if not a PE. -/
def tipoStabileOrganizzazione (f : FattiSedeAffari) : Option TipoStabileOrganizzazione :=
  let d : Option TipoStabileOrganizzazione :=
    if f.attivitaFuoriPaeseCasaMadre && f.esenteNelPaeseCasaMadre then some .esente else none
  if !f.sedeDAffari then none
  else if f.convenzioneApplicabile && f.soSecondoConvenzione && f.attribuzioneArt7 then some (.convenzionale f.paese)
  else if !f.convenzioneApplicabile && f.paeseConImpostaSuiRedditi && f.tassazioneNettaComeResidenti then
    some (.presenzaCommerciale f.paese)
  else if !f.paeseConImpostaSuiRedditi && f.soSecondoModelloOCSE then some (.senzaImposta f.paese)
  else d

/-! ## nn. 54, 55 — International shipping -/

/-- Activities of a shipping entity. -/
inductive AttivitaMarittima
  /-- 55 1) transport by own, chartered or otherwise available ship -/
  | trasportoNaveDisponibile
  /-- 55 2) transport by slot-charter -/
  | trasportoSpaziPredeterminati
  /-- 55 3) charter of a crewed and equipped ship -/
  | noleggioArmato
  /-- 55 4) bareboat charter to another group entity in international shipping -/
  | noleggioScafoNudoInfragruppo (alTrasportatoreInternazionaleDelGruppo : Bool)
  /-- 55 5) participation in a pool, joint business or international operating agency -/
  | partecipazionePool
  /-- 55 6) sale of a ship used in international traffic -/
  | alienazioneNave (mesiDetenzione : Nat) (classificataImmobilizzazione : Bool)
  /-- 54 1) bareboat charter to a non-group shipping entity, contract length in months -/
  | noleggioScafoNudoATerzi (mesiDurata : Nat)
  /-- 54 2) sale of tickets of other shipping entities for the domestic leg -/
  | venditaBigliettiTrattaInterna
  /-- 54 3) short-term lease and storage of containers, detention charges -/
  | containerBreveTermine
  /-- 54 4) engineering, maintenance, cargo handling, catering, customer services to other shipping entities -/
  | serviziAdAltreImpreseMarittime
  /-- 54 5) ancillary investments integral to the international transport business -/
  | investimentiAccessori
  | altra
  deriving DecidableEq, Repr

/-- The two kinds of shipping income. -/
inductive CategoriaMarittima | trasporto | accessoria
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 55
«utile da trasporto marittimo internazionale»: net income from 1)–6),
«a condizione che il trasporto non sia effettuato esclusivamente tra
localita' situate all'interno del territorio del medesimo Paese»; 4) only to
a group entity carrying on international shipping; 6) only for a ship
«detenuta dall'impresa per almeno 1 anno e correttamente classificata in
bilancio come immobilizzazione materiale».
@fonte tu_imposte_redditi all.B 54
«utile da attivita' accessorie al trasporto marittimo internazionale»: net
income from 1)–5) carried on in connection with international transport of
persons or goods by ship; 1) only if «la durata del contratto di noleggio
non sia superiore a tre anni». -/
def categoriaMarittima (a : AttivitaMarittima) (soloTraLocalitaDelloStessoPaese connessaAlTrasportoInternazionale : Bool) :
    Option CategoriaMarittima :=
  let trasp (ok : Bool) : Option CategoriaMarittima :=
    if ok && !soloTraLocalitaDelloStessoPaese then some .trasporto else none
  let acc (ok : Bool) : Option CategoriaMarittima :=
    if ok && connessaAlTrasportoInternazionale then some .accessoria else none
  match a with
  | .trasportoNaveDisponibile | .trasportoSpaziPredeterminati | .noleggioArmato | .partecipazionePool => trasp true
  | .noleggioScafoNudoInfragruppo g => trasp g
  | .alienazioneNave m imm => trasp (m ≥ 12 && imm)
  | .noleggioScafoNudoATerzi m => acc (m ≤ 36)
  | .venditaBigliettiTrattaInterna | .containerBreveTermine | .serviziAdAltreImpreseMarittime
  | .investimentiAccessori => acc true
  | .altra => none

/-- Net income of an entity's activities split into (shipping, ancillary). Each
item: activity, purely domestic, connected with international transport,
net income. -/
def utiliMarittimi (xs : List (AttivitaMarittima × Bool × Bool × Euro)) : Euro × Euro :=
  xs.foldl (fun (t, a) (att, dom, conn, u) =>
    match categoriaMarittima att dom conn with
    | some .trasporto => (t + u, a)
    | some .accessoria => (t, a + u)
    | none => (t, a)) (0, 0)

theorem noleggio_tre_anni :
    categoriaMarittima (.noleggioScafoNudoATerzi 36) false true = some .accessoria ∧
    categoriaMarittima (.noleggioScafoNudoATerzi 37) false true = none := by decide

/-! ## n. 56 — Net book value of tangible assets -/

/-- @fonte tu_imposte_redditi all.B 56
«valore contabile netto dei beni tangibili»: «la media aritmetica semplice
del valore contabile dei beni tangibili, al netto di ammortamenti e
svalutazioni, registrato all'inizio ed alla fine dell'esercizio». -/
def valoreContabileNettoBeniTangibili (valoreNettoInizio valoreNettoFine : Euro) : Euro :=
  (valoreNettoInizio + valoreNettoFine) / 2

/-! ## n. 57 — Securitisation vehicle -/

/-- Kinds of cash retained by a securitisation entity (n. 57 c)). -/
inductive TrattenutaLiquidita
  /-- 1) for distributing a profit negligible against the year's revenues -/
  | utileTrascurabile
  /-- 2.1) provision for future payments required by the arrangement -/
  | accantonamentoPagamentiFuturi
  /-- 2.2) maintaining or improving its credit standing -/
  | meritoCreditizio
  deriving DecidableEq, Repr

/-- Facts for n. 57. -/
structure FattiCartolarizzazione where
  /-- the arrangement pools and repackages assets for investors outside the
  group, legally separating identified pools of assets -/
  accordoSeparaAttivitaPerInvestitoriEsterni : Bool
  /-- the arrangement limits the investors' exposure to the insolvency of the
  holding entity through binding documentation signed by the creditors -/
  accordoLimitaEsposizione : Bool
  /-- a) only activities facilitating securitisation arrangements -/
  soloAttivitaAgevolative : Bool
  /-- b) grants security over its assets to its (or another vehicle's) creditors -/
  garanzieAiCreditori : Bool
  /-- c) pays all cash to creditors at least yearly, save the retentions listed -/
  versaLiquiditaAlmenoAnnualmente : Bool
  trattenute : List TrattenutaLiquidita := []
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.B 57
«veicolo di cartolarizzazione»: an entity in a securitisation arrangement
(pooling and repackaging assets for non-group investors, legally separated,
limiting the investors' insolvency exposure) that a) only facilitates such
arrangements, b) gives security over its assets to its creditors, c) pays
all its cash to its creditors at least yearly, «a eccezione alternativamente
di: 1) disponibilita' liquide … per far fronte all'eventuale distribuzione
agli azionisti … di un ammontare di utile che sia trascurabile …; 2)
disponibilita' liquide ragionevolmente richieste … per … 2.1) … pagamenti
futuri …; 2.2) mantenere o migliorare il merito creditizio». The retentions
are either all of kind 1) or all of kind 2). -/
def veicoloCartolarizzazione (f : FattiCartolarizzazione) : Bool :=
  let alternativa := f.trattenute.all (· == .utileTrascurabile) || f.trattenute.all (· != .utileTrascurabile)
  f.accordoSeparaAttivitaPerInvestitoriEsterni && f.accordoLimitaEsposizione
  && f.soloAttivitaAgevolative && f.garanzieAiCreditori && f.versaLiquiditaAlmenoAnnualmente && alternativa

/-! ## Raccordo: the articles that use the definitions -/

/-- Art. 309 c. 1 b) (UTPR only for multinational groups) with n. 27. -/
def possibileDebitoreAllB (t : ImpostaP2) (controllanteInItalia impresaInItalia : Bool)
    (paeseCapogruppo : Localizzazione) (localizzazioni : List Localizzazione) : Bool :=
  possibileDebitore t controllanteInItalia impresaInItalia (gruppoMultinazionale paeseCapogruppo localizzazioni)

/-- The qualifications of n. 19, 39, 40, 24, 23, 58 of an entity, for art. 311
c. 1 a). -/
structure ProfiloEsclusione where
  statale : Option FattiEntitaStatale := none
  /-- n. 39 a), b), c) -/
  internazionale : Option (Bool × Bool × Bool) := none
  senzaScopoDiLucro : Option FattiSenzaScopoDiLucro := none
  /-- n. 24: managed for pensions, regulated, guaranteed and trust-funded, pension services entity -/
  pensione : Option (Bool × Bool × Bool × Bool) := none
  fondo : Option FattiFondo := none
  /-- n. 58 conditions -/
  veicoloImmobiliare : Option (Bool × Bool × Bool) := none
  controllanteCapogruppo : Bool := false

/-- Art. 311 c. 1 a) with nn. 19, 39, 40, 24, 23 and 58: which kind of
excluded entity the entity qualifies as, if any. -/
def tipoEntitaEsclusaAllB (p : ProfiloEsclusione) : Option TipoEntitaEsclusa :=
  if (p.statale.map entitaStatale).getD false then some .statale
  else if (p.internazionale.map fun (a, b, c) => organizzazioneInternazionale a b c).getD false then
    some .organizzazioneInternazionale
  else if (p.senzaScopoDiLucro.map organizzazioneSenzaScopoDiLucro).getD false then some .senzaScopoDiLucro
  else if (p.pensione.map fun (a, b, c, d) => fondoPensione a b c d).getD false then some .fondoPensione
  else if p.controllanteCapogruppo &&
      ((p.fondo.map fondoInvestimento).getD false
        || (p.veicoloImmobiliare.map fun (a, b, c) => veicoloInvestimentoImmobiliare a b c).getD false) then
    some .fondoOVeicoloImmobiliareCapogruppo
  else none

/-- Art. 311 c. 1 with the annex qualifications (c. 1 a)) and the remaining facts. -/
def entitaEsclusaAllB (p : ProfiloEsclusione) (f : FattiEsclusione) : Bool :=
  entitaEsclusa { f with tipoA := tipoEntitaEsclusaAllB p }

theorem banca_centrale_esclusa :
    entitaEsclusaAllB { statale := some ⟨false, true, false, false, false, false, true⟩ }
      ⟨none, 0, false, false, false, false⟩ = true := by decide

/-- Art. 312 c. 3 with n. 53: location of a PE (`none` if the place of
business is not a PE). -/
def localizzazioneStabileOrganizzazioneAllB (f : FattiSedeAffari) : Option Localizzazione :=
  (tipoStabileOrganizzazione f).map localizzazioneStabileOrganizzazione

/-- Art. 325 cc. 1–3 with n. 53: adjusted result of a PE (`none` if not a PE). -/
def utilePERettificatoAllB (f : FattiSedeAffari) (attribuibili componentiEsenti costiNonDedotti : Euro) : Option Euro :=
  (tipoStabileOrganizzazione f).map fun t => utilePERettificato t attribuibili componentiEsenti costiNonDedotti

theorem so_esente_apolide :
    localizzazioneStabileOrganizzazioneAllB
      { sedeDAffari := true, paese := .estero 1, attivitaFuoriPaeseCasaMadre := true,
        esenteNelPaeseCasaMadre := true } = some none := by decide

/-- Art. 322 c. 4 with n. 3: basis of the deemed consolidated statement. -/
def baseConsolidatoAllB (f : FattiBilancio) (usaConformi : Bool) : BaseConsolidato :=
  baseConsolidato (tipoBilancioConsolidato f != .letteraD) usaConformi

/-- Art. 322 c. 3 with n. 3 c): the UPE must remove material competitive
distortions when its statement is the c) one. -/
def obbligoRimozioneDistorsioniAllB (f : FattiBilancio) : Bool := tipoBilancioConsolidato f == .letteraC

/-- Art. 322 cc. 3, 5 with n. 12: standard to apply given the variation the
GAAP causes against IFRS. -/
def principioDaApplicareAllB {α : Type} (variazione : Euro) (principioUsato principiIfrs : α) : α :=
  principioDaApplicare (distorsioneCompetitivaRilevante variazione) principioUsato principiIfrs

/-- Art. 323 c. 6 with nn. 7–10: amount of a tax credit in the original
holder's qualifying income in the year of accrual: marketable credits at
nominal value, otherwise the qualified refundable part (non-qualified,
non-marketable and other credits do not count). -/
def creditoNelRedditoAllB (c : CreditoImposta) (n : CondizioniNegoziabilita)
    (legatoAImmobilizzazione : Bool) (quotaContabileEsercizio : Euro) : Euro :=
  if creditoNegoziabile c n then creditoNelReddito .negoziabile legatoAImmobilizzazione c.nominale quotaContabileEsercizio
  else creditoNelReddito .rimborsabileQualificato legatoAImmobilizzazione (quotaRimborsabileQualificata c) quotaContabileEsercizio

/-- Art. 326 c. 5 with n. 21: allocation of a flow-through entity's residual
result. -/
def destinazioneTrasparenteAllB (tramitePE capogruppo : Bool) (f : FattiTrasparenza) : DestinazioneTrasparente :=
  let q := qualificaTrasparente f
  destinazioneTrasparente tramitePE ((capogruppo && q == some .fiscalmenteTrasparente) || q == some .ibridaInversa)

/-- Art. 327 c. 2 d) with n. 30: a tax recorded as `t` is reclassified as a
non-qualifying imputation tax when n. 30 says so; whether it is covered. -/
def impostaRilevanteAllB (t : TipoImposta) (f : FattiImpostaAccreditabile) : Bool :=
  impostaRilevante (if impostaAccreditabileNonRilevante f then .accreditabileNonRilevante else t)

/-- Art. 330 c. 1 with n. 51: the deemed-loss DTA election is barred where a
distribution tax regime applies. -/
def opzionePerditaAmmessaAllB (regime : Option FattiRegimeUtileDistribuito) (primaComunicazione : Bool) : Bool :=
  opzionePerditaAmmessa ((regime.map regimeUtileDistribuito).getD false) primaComunicazione

/-- Art. 331 c. 6 with n. 49: push-down of CFC / hybrid taxes, the passive
income being the n. 49 items (item, in qualifying income, taxed at the owner
under a CFC or hybrid regime, amount). -/
def allocazioneRedditiPassiviAllB (imposte : Euro) (componenti : List (ComponentePositivo × Bool × Bool × Euro))
    (aliquotaIntegrativaSenza : Rapporto) : Euro × Euro :=
  let passivi := ((componenti.filter fun (c, r, t, _) => redditoPassivo c r t).map fun (_, _, _, x) => x).foldl (· + ·) 0
  allocazioneRedditiPassivi imposte passivi aliquotaIntegrativaSenza

/-- Art. 333 c. 4 and art. 348 c. 7 with nn. 15, 17: the values of an entity,
flagged as investment or insurance investment entity per the annex. -/
def valoriImpresaAllB (redditoRilevante imposteRettificate : Euro) (inv : FattiEntitaInvestimento)
    (assicurativa : Bool × Bool × Bool) (minoritaria : Bool) : ValoriImpresa :=
  let (a, b, c) := assicurativa
  { redditoRilevante, imposteRettificate, minoritaria,
    entitaInvestimento := entitaInvestimento inv || entitaAssicurativaInvestimento a b c }

/-- Art. 316 c. 4 with nn. 36, 42: the Italian parent's own top-up counts when
it is itself low-taxed, i.e. Italy is a low-tax country for the group. -/
def iirImpreseItalianeAllB (r : RuoloControllante) (p : PrecedenzaIIR) (valoriItalia : List ValoriImpresa)
    (imposizioneIntegrativaPropria : Euro) (imprese : List ImpresaBassaImposizione) : Euro :=
  iirImpreseItaliane r p (impresaBassaImposizione true valoriItalia) imposizioneIntegrativaPropria imprese

/-- Artt. 313–315 with nn. 5, 6, 45, 46: role of an Italian parent. -/
def ruoloControllanteAllB (r : RuoliImpresa) (detienePartecipazione : Bool) (quotaUtiliTerzi : Rapporto)
    (esclusa capogruppoEsclusa : Bool) : Option RuoloControllante :=
  if r.capogruppo then (if esclusa then none else some .capogruppo)
  else if partecipanteParzialmentePosseduta r detienePartecipazione quotaUtiliTerzi then some .parzialmentePosseduta
  else if partecipanteIntermedia r detienePartecipazione quotaUtiliTerzi then
    some (if capogruppoEsclusa then .intermediaCapogruppoEsclusa else .intermediaCapogruppoEstera)
  else none

/-- Art. 339-bis cc. 2–3 with nn. 49-bis, 51-bis. -/
def azzeramento339bisAllB (inizio : Data) (opzioneC2 : Bool) (coesistente : Bool × Bool)
    (opzioneC3 : Bool) (qualificato : Bool × Bool) : Bool × Bool :=
  azzeramento339bis inizio opzioneC2 (regimeCoesistenteQualificato coesistente.1 coesistente.2)
    opzioneC3 (regimeQualificatoCapogruppo qualificato.1 qualificato.2)

/-- Art. 339-bis c. 5 with n. 37-ter: adjusted covered taxes increased by the
lower of the incentive used and the substance-based cap. -/
def imposteConIncentivoAllB (imposteRettificate incentivoUtilizzato : Euro) (opzioneQuinquennale : Bool)
    (speseSalariali ammortamenti valoreContabileAmmortizzabili : Euro) : Euro :=
  imposteConIncentivo imposteRettificate incentivoUtilizzato
    (limiteMassimoSostanza opzioneQuinquennale speseSalariali ammortamenti valoreContabileAmmortizzabili)

theorem incentivo_limitato :
    imposteConIncentivoAllB 100 500 false 2000 1000 0 = 210 := by decide

/-- Art. 186 cc. 5, 12 with n. 32: the foreign top-up counts in the CFC's taxes
only if it is a qualified domestic minimum top-up tax; it is allocated by the
local criterion or else by the CFC's share of the relevant income. -/
def qdmttEquivalenteCfc (f : FattiRegolaEstera) (criterioLocale : Option Euro)
    (qdmttDovuta redditoRilevanteCfc sommaRedditiRilevanti : Euro) : Euro :=
  if !impostaMinimaNazionaleEquivalente f then 0
  else criterioLocale.getD
    (if sommaRedditiRilevanti = 0 then 0 else qdmttDovuta * redditoRilevanteCfc / sommaRedditiRilevanti)

/-- Art. 321 c. 5 with n. 56: net book value of tangible assets of a country. -/
def beniTangibiliUtprAllB (valoreNettoInizio valoreNettoFine : Euro) : Euro :=
  valoreContabileNettoBeniTangibili valoreNettoInizio valoreNettoFine

/-- The thresholds of n. 17 b), c) coincide with those of art. 311 c. 1 b), c). -/
theorem soglie_investimento_come_311 :
    esclusaB ⟨none, 95, true, false, false, false⟩ = true ∧ esclusaB ⟨none, 94, true, false, false, false⟩ = false ∧
    entitaInvestimento { fondoOVeicolo := false, capitaleDetenutoDaAPct := 95, soloDetenzioneOInvestimento := true } = true ∧
    entitaInvestimento { fondoOVeicolo := false, capitaleDetenutoDaAPct := 94, soloDetenzioneOInvestimento := true } = false := by
  decide

end LeanLeggi.Codice.ImposteRedditi.ParteD.AllegatoB
