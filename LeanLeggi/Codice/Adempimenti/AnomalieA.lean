import LeanLeggi.Codice.Adempimenti.Art120_129
/-!
# TU adempimenti e accertamento, artt. 1–180: anomalies proved over the encodings

Each theorem states a defect of the text (Normattiva, vigenza 9 Dec 2026) as a
property of the Lean encodings or of the references the text makes. The
docstrings quote the provisions involved.

Leads in `ANOMALIE.md` for this range that are confirmed but are text
artefacts, not properties of any rule (so not stated here):
* art. 103 is missing (the numbering jumps from 102 to 104; no provision of
  the act refers to it);
* art. 150 c. 1 ends «dell'articolo 144, comma » and the next comma opens «I
  soggetti di cui al primo periodo»: the «2.» of the reference was taken as
  the number of comma 2, so JSON commi 2 and 3 are really the second period of
  c. 1 and c. 2.
-/
namespace LeanLeggi.Codice.Adempimenti.AnomalieA
open LeanLeggi.Codice LeanLeggi.Codice.Adempimenti

/-- Art. 125 c. 3 a): the advisory commission is set up «quando l'istanza di
apertura di procedura amichevole e' stata rigettata da almeno una, ma non da
tutte le Autorita' competenti degli altri Stati membri interessati».
Art. 124 c. 1 and art. 125 c. 3 b) speak of a rejection by «l'Agenzia delle
entrate» and by «tutte le Autorita' competenti degli Stati membri».

Counting only the *other* States, case a) can never arise in a dispute with a
single other Member State (the usual bilateral case): «almeno una, ma non
tutte» of one authority is impossible. (Directive 2017/1852 art. 6(1)(a)
counts all the competent authorities concerned, Italy included.) -/
theorem casoA_impossibile_bilaterale (s : StatoProcedura) (h : s.numeroAltri = 1) :
    casoCommissioneA s = false := by
  unfold casoCommissioneA
  rw [h]
  by_cases h1 : s.rigettiAltri ≥ 1
  · have h2 : ¬ s.rigettiAltri < 1 := by omega
    simp [h2]
  · simp [h1]

/-- Same provisions (art. 125 c. 3 a)–c), art. 124 c. 1): if the Agenzia
delle entrate rejects the application and the only other State accepts it,
none of the three cases of art. 125 c. 3 applies, and no appeal under art. 124
c. 1 is open either (it requires rejection by both): the section gives this
taxpayer no route to the advisory commission. -/
theorem rigetto_solo_italiano_senza_rimedio :
    let s : StatoProcedura := ⟨0, 1, true, false, false⟩
    commissioneIstituibile s = false ∧ ricorsoControRigettoAmmesso true false = false := by
  decide

/-- Art. 80 c. 2: CAFs of art. 78 c. 1 d)–f) assist taxpayers without
self-employment or business income «di cui agli articoli 55, comma 1, e 64 del
testo unico delle disposizioni legislative in materia di imposte sui redditi,
di cui al decreto legislativo 19 giugno 2026, n. 11». Everywhere else (e.g.
art. 80 c. 4, art. 83 c. 1) the TU imposte sui redditi is «decreto legislativo
19 giugno 2026, n. 117». The cited decree number does not designate that act. -/
def numeroDecretoCitatoArt80c2 : Nat := 11
/-- Number of the TU imposte sui redditi as cited in the rest of the act. -/
def numeroTuRedditi : Nat := 117

theorem art80c2_riferimento_errato : numeroDecretoCitatoArt80c2 ≠ numeroTuRedditi := by decide

/-- Commi of art. 149 in force (source text): 1, 2, 2-bis, 2-ter, 2-quater, 3. -/
def commiArt149 : List String := ["1", "2", "2-bis", "2-ter", "2-quater", "3"]

/-- TU sanzioni art. 69-triciester cites «articolo 149, comma 2-quinquies» of
the TU adempimenti (lead E01 in `ANOMALIE.md`, TU sanzioni section). The
target lies in this range: art. 149 has no comma 2-quinquies (its last
inserted comma is 2-quater, on instalment payment of sums due after the
Agency's answer). -/
theorem art149_senza_2quinquies : "2-quinquies" ∉ commiArt149 := by decide

end LeanLeggi.Codice.Adempimenti.AnomalieA
