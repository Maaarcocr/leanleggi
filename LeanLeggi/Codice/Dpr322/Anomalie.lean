import LeanLeggi.Codice.Dpr322.Art08_09
import LeanLeggi.Corpus
/-!
# Anomalies in D.P.R. 322/1998 against the testi unici

Each theorem states, over the encodings of `Codice/Dpr322` and the structural
model of the corpus (`LeanLeggi.Corpus`), an anomaly of the consolidated text
(Normattiva, vigenza 9 Dec 2026). The docstrings quote the provisions
involved. References of D.P.R. 322/1998 to provisions of the acts the testi
unici replaced reach the testi unici only through their general clauses
(TU redditi art. 376 c. 2, TU adempimenti art. 367 c. 3, TU sanzioni art. 101
c. 3, TU versamenti art. 241 c. 2, TU IVA art. 170 c. 3: «il riferimento si
intende alle corrispondenti disposizioni del presente testo unico»).
-/
namespace LeanLeggi.Codice.Dpr322.Anomalie
open LeanLeggi LeanLeggi.Corpus LeanLeggi.Codice.Dpr322

/-! ## Art. 4 c. 6-quinquies — the reductions point at the wrong periods -/

/-- Art. 4 c. 6-quinquies, periods 1, 3, 4, 8 and 9 as in force:
(1) CUs are transmitted «entro il 16 marzo dell'anno successivo»; (3) «Nel
2025 le certificazioni … contenenti esclusivamente redditi che derivano da
prestazioni di lavoro autonomo … sono trasmesse … entro il 31 marzo»; (4)
«Dal 2026 le certificazioni … di lavoro autonomo … ovvero provvigioni … sono
trasmesse … entro il 30 aprile»; (8) a wrong CU is not sanctioned «se la
trasmissione della corretta certificazione e' effettuata entro i cinque
giorni successivi alla scadenza indicata nel primo periodo»; (9) «Se la
certificazione e' correttamente trasmessa entro sessanta giorni dai termini
previsti nel primo e nel terzo periodo, la sanzione e' ridotta a un terzo».

The 2025 amendment turned the third period into a one-year rule («Nel 2025»)
and put the new 30 April term in a fourth period, but left periods 8 and 9
pointing at the first and third. From 2026 the third-period term is spent,
and a professional's or agent's CU, due 30 April, can only use the window
counted from 16 March: 60 days from 16 March end on 15 May, fifteen days
after its own deadline. A CU sent on 1 June 2027 (32 days late) pays the full
100 euro, while an ordinary CU 32 days late (17 April) pays one third; a
wrong professional CU corrected two days after 30 April gets the one-third
reduction, where an ordinary one corrected two days after 16 March pays
nothing. -/
theorem cu_riduzioni_periodi_sbagliati :
    termineTrasmissioneCU .soloLavoroAutonomoProfessionale 2026 = ⟨2027, 4, 30⟩ ∧
    sanzioneCU 2026 (.tardivaOErrata false ⟨2027, 6, 1⟩) = (10000, false) ∧
    sanzioneCU 2026 (.tardivaOErrata false ⟨2027, 4, 17⟩) = (3333, true) ∧
    sanzioneCU 2026 (.tardivaOErrata true ⟨2027, 5, 2⟩) = (3333, true) ∧
    sanzioneCU 2026 (.tardivaOErrata true ⟨2027, 3, 18⟩) = (0, false) := by decide

/-- The third-period term exists only for sums paid in 2024 (transmitted in
2025): for every later year the professional CU deadline is 30 April, a date
that periods 8 and 9 never name. -/
theorem cu_terzo_periodo_esaurito (anno : Nat) (h : 2025 ≤ anno) :
    termineTrasmissioneCU .soloLavoroAutonomoProfessionale anno = ⟨anno + 1, 4, 30⟩ := by
  have h1 : (anno + 1 == 2025) = false := by simp; omega
  have h2 : (anno + 1 ≥ 2026) = True := by simp; omega
  simp [termineTrasmissioneCU, h1, h2]

/-! ## Art. 5 c. 4, fifth period — a return for a tax abolished in 1998 -/

/-- Art. 5 c. 4, fifth period: «Per ciascuno degli immobili di cui
all'articolo 183, comma 4, secondo periodo, del testo unico il curatore o il
commissario liquidatore, nel termine di un mese dalla vendita, deve
presentare … apposita dichiarazione ai fini dell'imposta locale sui redditi,
previo versamento … del relativo importo, determinato a norma dell'articolo
25 del testo unico.» TUIR art. 183 c. 4 (still in the corpus) reads «L'imposta
locale sui redditi afferente il reddito di impresa relativo al periodo di
durata del procedimento …»: ILOR, abolished from 1998 by D.Lgs. 446/1997. The
TUIR article is repealed by TU redditi art. 376 c. 1 e) («articoli da 1 a
191»), and its counterpart, TU redditi art. 181 («Liquidazione giudiziale e
liquidazione coatta»), has only commi 1–3: the reference has no target and
the return no tax. -/
theorem dichiarazioneIlor_inapplicabile :
    check corpus ⟨⟨"dpr_322_1998", "5", "4"⟩, "tu_imposte_redditi", "181", some "4", .testualeEsterno⟩
      = some .commaInesistente ∧
    (Tuir.articolo? "183").map (·.commi.map (·.num)) = some ["1", "2", "3", "4", "5"] ∧
    (TuImposteRedditi.articolo? "181").map (·.commi.map (·.num)) = some ["1", "2", "3"] := by decide

/-! ## Art. 5-bis c. 3 — the demerger designation rule is not in c. 14 -/

/-- Art. 5-bis c. 3: «In caso di scissione totale la societa' designata a
norma del comma 14 dell'articolo 123-bis del testo unico delle imposte sui
redditi … deve presentare la dichiarazione». Art. 123-bis TUIR no longer
exists as such (the corpus keeps only the note «IL D.LGS. 12 DICEMBRE 2003,
N.344 HA DISPOSTO LA TOTALE MODIFICA …», one placeholder comma); its content
is TUIR art. 173, now TU redditi art. 173. There the designation is in c. 12
(«trasferiti, in caso di scissione totale, alla societa' beneficiaria
appositamente designata nell'atto di scissione») with the fallback of c. 13
(«Se la designazione e' omessa, si considera designata la beneficiaria
nominata per prima»), while c. 14 only obliges the demerged or designated
company to say where the books are kept. -/
theorem scissione_comma14_non_designa :
    check corpus ⟨⟨"dpr_322_1998", "5-bis", "3"⟩, "tuir", "123-bis", some "14", .testualeEsterno⟩
      = some .commaInesistente ∧
    ((TuImposteRedditi.articolo? "173").map fun a => ["12", "13", "14"].all fun n => (a.comma? n).isSome)
      = some true := by decide

/-! ## Art. 9 real cc. 8–10 vs TU adempimenti art. 367 — two owners for the
same references -/

/-- Membership of an article number in «articoli da 1 a 16» (plain numbers;
TU adempimenti art. 367 c. 1 h)). -/
def inIntervallo1_16 (n : String) : Bool :=
  ["1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12", "13", "14", "15", "16"].contains n

/-- Art. 9 real c. 8 («si intende abrogato l'articolo 7 del decreto del
Presidente della Repubblica 29 settembre 1973, n. 600») and real c. 9 (DPR
600/1973 «gli articoli 8, 9, 10 e 12 … si intendono abrogati») repealed the
return provisions of DPR 600/1973 in 1998–99, and real c. 10 redirects every
reference to them: «I riferimenti alle disposizioni indicate nei commi
precedenti, contenuti in ogni atto normativo, si intendono fatti alle
disposizioni del presente regolamento.» TU adempimenti art. 367 c. 1 h)
repeals again «articoli da 1 a 16 … del decreto del Presidente della
Repubblica del 29 settembre 1973, n. 600», and its c. 3 sends references to
«disposizioni espressamente abrogate dal comma 1» to «le corrispondenti
disposizioni del presente testo unico». A reference to DPR 600 art. 9 (the
old filing deadlines) is now claimed by both rules; the TU has no
corresponding article (its art. 75 only says that D.P.R. 322/1998 «continua
ad applicarsi»). -/
theorem doppia_abrogazione_dpr600 :
    ["7", "8", "9", "10", "12"].all (fun n =>
      inIntervallo1_16 n &&
      ((Accertamento.articolo? n).map (·.vig) == some .abrogato) &&
      rinvioAlRegolamento ⟨"accertamento", n⟩) = true := by decide

/-! ## Art. 9 real c. 7 — a rule that cannot apply after 1998 -/

/-- The joint return of spouses (L. 114/1977 art. 17 first comma) was
repealed by art. 9 real c. 6 «con effetto dalla data di entrata in vigore del
presente regolamento» (autumn 1998): the last joint return is the one for
1997, filed in 1998. -/
def dichiarazioneCongiuntaAmmessa (annoImposta : Nat) : Bool := annoImposta ≤ 1997

/-- Art. 9 real c. 7 (JSON c. 8): no sanctions or interest on a short advance
«Qualora sia presentata dai coniugi dichiarazione separata essendo stata
presentata per l'anno precedente dichiarazione congiunta». For every tax year
from 1999 on, and so for every year in which the testi unici apply, the
previous year could not have had a joint return, and the rule never
applies. -/
theorem coniugi_regola_esaurita (anno : Nat) (h : 1999 ≤ anno) (separata insufficiente conforme : Bool) :
    esclusioneSanzioniAccontoConiugi separata (dichiarazioneCongiuntaAmmessa (anno - 1)) insufficiente conforme
      = false := by
  have hc : dichiarazioneCongiuntaAmmessa (anno - 1) = false := by
    simp [dichiarazioneCongiuntaAmmessa]; omega
  simp [esclusioneSanzioniAccontoConiugi, hc]

/-! ## Art. 3 c. 2 — «articolo 87» of the TUIR is the participation exemption -/

/-- `occorre ago pagliaio`: `ago` occurs as a contiguous substring. -/
def occorre (ago pagliaio : List Char) : Bool :=
  match pagliaio with
  | [] => ago.isEmpty
  | c :: rest => ago.isPrefixOf (c :: rest) || occorre ago rest

/-- TUIR art. 87 c. 1, opening words, as in force. -/
def tuir87c1 : String :=
  "Non concorrono alla formazione del reddito imponibile in quanto esenti nella misura del 95 per cento le plusvalenze"

/-- TUIR art. 73 c. 1, opening words, as in force. -/
def tuir73c1 : String := "Sono soggetti all'imposta sul reddito delle societa': a) le societa' per azioni"

set_option maxRecDepth 10000 in
/-- Art. 3 c. 2 obliges to telematic filing «i soggetti di cui all'articolo
87, comma 1, lettere a) e b), del testo unico delle imposte sui redditi,
approvato con decreto del Presidente della Repubblica 22 dicembre 1986, n.
917». That was the list of IRPEG subjects before D.Lgs. 344/2003 renumbered
the TUIR; since 2004 art. 87 is «Plusvalenze esenti» and its c. 1 lettere a)
and b) are holding-period and balance-sheet conditions on participations,
while the subjects are in art. 73 c. 1 (now TU redditi art. 82 c. 1). Read
through TU redditi art. 376 c. 2, the reference lands on the participation
exemption (TU redditi art. 96), which names no taxpayer. -/
theorem art87_non_elenca_soggetti :
    occorre "soggetti".toList tuir87c1.toList = false ∧
    occorre "plusvalenze".toList tuir87c1.toList = true ∧
    occorre "Sono soggetti all'imposta sul reddito delle societa'".toList tuir73c1.toList = true := by decide

end LeanLeggi.Codice.Dpr322.Anomalie
