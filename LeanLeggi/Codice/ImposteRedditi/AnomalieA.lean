import LeanLeggi.Codice.ImposteRedditi.Art076_080
/-!
# Anomalies in TU imposte sui redditi, artt. 1–80

Each theorem states, over the encodings of `Art01_10` … `Art076_080`, an
anomaly of the text (Normattiva, vigenza 9 Dec 2026). The docstrings quote the
provisions involved. Leads from `ANOMALIE.md` and new findings of the review.
-/
namespace LeanLeggi.Codice.ImposteRedditi.AnomalieA
set_option linter.constructorNameAsVariable false
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.ParteA

/-! ## Art. 19 c. 1 q) → art. 14 c. 1 d) -/

/-- Subject matter of each period of art. 14 c. 1 d), in the order of the
text. -/
inductive TemaPeriodo14d
  | franchigia            -- 1 «le spese sanitarie, per la parte che eccede euro 129,11»
  | definizione           -- 2 «Dette spese sono costituite esclusivamente …»
  | medicinali            -- 3 «… certificata da fattura o da scontrino fiscale …»
  | mezziDisabili         -- 4 «… si assumono integralmente»
  | veicoliDisabili       -- 5 «Tra i mezzi necessari per la locomozione … i motoveicoli e gli autoveicoli»
  | cambioAutomatico      -- 6 «Tra i veicoli adattati alla guida … solo cambio automatico»
  | nonVedenti            -- 7
  | sordi                 -- 8
  | limiteVeicolo         -- 9 «una sola volta in un periodo di quattro anni … 18.075,99»
  | rateVeicolo           -- 10
  | rateAltreSpese        -- 11
  | rimborsiPremiPropri   -- 12 «Si considerano rimaste a carico … premi … da lui versati»
  | rimborsiPremiAltrui   -- 13 «… pur essendo versati da altri, concorrono a formare il suo reddito»
  deriving DecidableEq, Repr

def periodi14_1_d : List TemaPeriodo14d :=
  [.franchigia, .definizione, .medicinali, .mezziDisabili, .veicoliDisabili, .cambioAutomatico,
   .nonVedenti, .sordi, .limiteVeicolo, .rateVeicolo, .rateAltreSpese,
   .rimborsiPremiPropri, .rimborsiPremiAltrui]

/-- The period is about refunded expenses. -/
def riguardaSpeseRimborsate : TemaPeriodo14d → Bool
  | .rimborsiPremiPropri | .rimborsiPremiAltrui => true
  | _ => false

/-- Lead 19 c. 1 q), confirmed. Art. 19 c. 1 q): «La presente disposizione non
si applica alle spese rimborsate di cui all'articolo 14, comma 1, lettera d),
quinto e sesto periodo.» Art. 14 c. 1 d), fifth and sixth periods: «Tra i
mezzi necessari per la locomozione … si comprendono i motoveicoli e gli
autoveicoli …»; «Tra i veicoli adattati alla guida sono compresi anche quelli
dotati di solo cambio automatico …». The refunded expenses are in the twelfth
and thirteenth periods («Si considerano rimaste a carico del contribuente
anche le spese rimborsate …»). -/
theorem anomalia_19_1_q_periodi_errati :
    periodi14_1_d.length = 13 ∧
    (periodi14_1_d[4]?).map riguardaSpeseRimborsate = some false ∧
    (periodi14_1_d[5]?).map riguardaSpeseRimborsate = some false ∧
    (periodi14_1_d[11]?).map riguardaSpeseRimborsate = some true ∧
    (periodi14_1_d[12]?).map riguardaSpeseRimborsate = some true := by decide

/-! ## Art. 39 c. 7 → art. 36 -/

/-- What each «Determinazione del reddito …» article of capo II determines
(headings of artt. 30, 36, 39). -/
def determinaReddito : Nat → Option TipoFondiario
  | 30 => some .dominicale
  | 36 => some .agrario
  | 39 => some .fabbricati
  | _ => none

/-- Lead 39 c. 7, confirmed. Art. 39 c. 7: «il reddito imponibile derivante al
proprietario dai contratti stipulati o rinnovati ai sensi dell'articolo 2,
comma 3, della legge 9 dicembre 1998, n. 431 … determinato ai sensi
dell'articolo 36, e' ulteriormente ridotto del 30 per cento». Art. 36 c. 1:
«Il reddito agrario e' determinato mediante l'applicazione di tariffe
d'estimo …». The income from letting a dwelling is a building income,
determined by art. 39 (c. 5). -/
theorem anomalia_39_7_rinvio_reddito_agrario :
    determinaReddito 36 = some .agrario ∧ determinaReddito 36 ≠ some .fabbricati ∧
    determinaReddito 39 = some .fabbricati := by decide

/-! ## Art. 44 c. 1 d) and art. 80 c. 3 → art. 34 c. 2 c) -/

/-- Letter of art. 34 c. 2 under which each agricultural activity falls. -/
def letteraArt34c2 : AttivitaAgricola → Char
  | .coltivazione => 'a'
  | .allevamento _ => 'b'
  | .vegetaliStrutture _ _ => 'b'
  | .vegetaliFabbricati _ _ _ => 'c'
  | .beniAmbientali _ _ => 'd'
  | .manipolazione _ _ => 'e'

/-- The activity is handling, processing, storing or selling of products. -/
def eManipolazione : AttivitaAgricola → Bool
  | .manipolazione _ _ => true
  | _ => false

/-- Lead 44 c. 1 d), confirmed. Art. 44 c. 1 d): rural buildings «destinate …
alla protezione delle piante, alla conservazione dei prodotti agricoli e alle
attivita' di manipolazione e trasformazione di cui all'articolo 34, comma 2,
lettera c)». Art. 34 c. 2 c): «le attivita' dirette alla produzione di
vegetali tramite l'utilizzo di immobili oggetto di censimento al catasto dei
fabbricati …»; handling and processing are in letter e): «le attivita' … dirette
alla manipolazione, conservazione, trasformazione …». No activity of letter c)
is handling or processing.

New anomaly 80 c. 3, same reference: «per le operazioni di cui all'articolo
76, comma 1, lettera s), poste in essere dai soggetti che svolgono le
attivita' di cui all'articolo 34, eccedenti i limiti di cui al comma 2,
lettera c, del predetto articolo, si applicano le percentuali di redditivita'
di cui all'articolo 66, commi 2 e 3» — art. 66 cc. 2–3 concern handling of
products and services (letter e) and art. 2135 c. 3 c.c.), not plant
production in buildings (letter c), whose excess is governed by art. 66 c. 1. -/
theorem anomalia_44_1_d_e_80_3_lettera_c_non_manipolazione :
    ∀ a : AttivitaAgricola, letteraArt34c2 a = 'c' → eManipolazione a = false := by
  intro a h
  cases a <;> simp_all [letteraArt34c2, eManipolazione]

/-! ## Art. 44 c. 3 → art. 44 c. 2 a) -/

/-- Lead 44 c. 3, confirmed. Art. 44 c. 3: «Non si considerano produttive di
reddito di fabbricati le costruzioni non utilizzate, purche' risultino
soddisfatte le condizioni previste del comma 2, lettere a), c), d) ed e).»
Art. 44 c. 2 a): «il fabbricato deve essere utilizzato quale abitazione» by
one of the persons 1)–5). A construction that nobody uses as a dwelling
fails condition a), so c. 3 can never apply to an unused construction. -/
theorem anomalia_44_3_non_utilizzate_mai_rurali :
    ∀ (f : FattiRuralita) (autocert : Bool),
      f.occupante = none → costruzioneNonUtilizzata f autocert = false := by
  intro f autocert h
  simp [costruzioneNonUtilizzata, condA, h]

/-! ## Art. 53 c. 4 -/

/-- Amount limits set by each period of art. 53 c. 4, in the order of the text
(cents; `[]` = the period sets no limit). -/
def limitiPeriodi53c4 : List (List Euro) :=
  [ [],                 -- 1 «… si applicano le disposizioni … dell'articolo 9»
    [],                 -- 2 «In deroga al primo periodo, il valore dei beni … prezzo mediamente praticato»
    [25823, 100000],    -- 3 «… non superiore … a euro 258,23 …; per i periodi d'imposta 2025, 2026 e 2027 … entro il limite complessivo di euro 1.000»
    [200000],           -- 4 «Il limite di cui al primo periodo e' elevato a euro 2.000 …»
    [] ]                -- 5 «I datori di lavoro provvedono … previa informativa …»

/-- Lead 53 c. 4, confirmed. Art. 53 c. 4, fourth period: «Il limite di cui al
primo periodo e' elevato a euro 2.000 per i lavoratori dipendenti con figli»;
the first period («Ai fini della determinazione in denaro dei valori di cui
al comma 1 … si applicano le disposizioni relative alla determinazione del
valore normale … contenute nell'articolo 9») sets no limit: the limits (258.23
and, for 2025–2027, 1,000 euro) are in the third period. The encoding raises
the 1,000-euro limit, which is the only reading that gives the period effect. -/
theorem anomalia_53_4_primo_periodo_senza_limite :
    limitiPeriodi53c4[0]? = some [] ∧ limitiPeriodi53c4[2]? = some [25823, 100000] ∧
    fringeBenefitImponibile 2026 150000 0 true = 0 ∧
    fringeBenefitImponibile 2026 150000 0 false = 150000 := by decide

/-! ## Art. 13 c. 5 (new) -/

/-- Literal reading of art. 13 c. 5, where «e negli articoli 55, 75 e 76,
comma 1, lettere s) e t)» continues «a esclusione di quelli derivanti dagli
assegni periodici indicati nell'articolo 10, comma 1, lettera c) …». -/
def fonteDetrazioneAltriLetterale : FonteC5 → Bool
  | .assimilato l assegno => !assegno && l ∈ [.f, .g, .i, .l, .n]
  | _ => false

/-- New anomaly, art. 13 c. 5: «Se alla formazione del reddito complessivo
concorrono uno o piu' redditi di cui all'articolo 52, comma 1, lettere f), g),
i), l) e n), a esclusione di quelli derivanti dagli assegni periodici
indicati nell'articolo 10, comma 1, lettera c), fra gli oneri deducibili, e
negli articoli 55, 75 e 76, comma 1, lettere s) e t), spetta una
detrazione …». Read literally, «negli articoli 55, 75 e 76» depends on
«indicati» and joins the exclusion, so self-employment (art. 55), minor
businesses (art. 75) and occasional activities (art. 76 s), t)) get no
detrazione; the source rule (TUIR art. 13 c. 5) lists them among the
incomes that give it, as the encoding `fonteDetrazioneAltri` does. The two
readings differ. -/
theorem anomalia_13_5_due_letture :
    fonteDetrazioneAltri .lavoroAutonomoArt55 = true ∧
    fonteDetrazioneAltriLetterale .lavoroAutonomoArt55 = false ∧
    fonteDetrazioneAltri .impreseMinoriArt75 ≠ fonteDetrazioneAltriLetterale .impreseMinoriArt75 := by
  decide

/-! ## Art. 14 c. 1 b) (new) -/

/-- Terms, in months, by which art. 14 c. 1 b) requires the unit to become the
main home: one year from purchase; one year from release for let units;
two years from purchase for renovations. -/
def terminiAdibizione14b : List Nat := [12, 12, 24]

/-- New anomaly, art. 14 c. 1 b), last period: «Per i contratti di mutuo
stipulati nel corso dell'anno 1993 il termine di sei mesi entro il quale
l'unita' immobiliare deve essere adibita ad abitazione principale decorre
dalla data dell'8 dicembre 1993». The letter sets no six-month term: the
first period says «da adibire ad abitazione principale entro un anno
dall'acquisto stesso» (and one year from release, two years for
renovations). -/
theorem anomalia_14_1_b_termine_sei_mesi_inesistente : 6 ∉ terminiAdibizione14b := by decide

end LeanLeggi.Codice.ImposteRedditi.AnomalieA
