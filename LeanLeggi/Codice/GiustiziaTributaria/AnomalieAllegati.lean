import LeanLeggi.Codice.GiustiziaTributaria.TabelleAB
import LeanLeggi.Codice.GiustiziaTributaria.TabelleCD
/-!
# TU giustizia tributaria: anomalies of the annexed tabelle, as theorems

Text: Normattiva, vigenza 9 Dec 2026. The checks that found no anomaly
(printed totals = sums, tabella B = 6 × tabella A, compatibility with art. 3
c. 5) are in `TabelleAB.lean`.
-/
namespace LeanLeggi.Codice.GiustiziaTributaria.AnomalieAllegati
open LeanLeggi.Codice LeanLeggi.Codice.GiustiziaTributaria LeanLeggi.Codice.GiustiziaTributaria.Allegati

/-! ## Art. 1 c. 1 vs tabella A: provinces without a first-degree court -/

/-- Art. 1 c. 1: «corti di giustizia tributaria di primo grado, aventi sede
nel capoluogo di ogni provincia». Tabella A (ex D.M. 11 aprile 2008) lists 103
first-degree courts and none for the provinces of Monza e della Brianza,
Fermo and Barletta-Andria-Trani (instituted by the laws of 11 June 2004,
nn. 146, 147 and 148 — an outside fact, not in the source): the table read
literally gives those capitals no court although c. 1 requires one in every
provincial capital (their territory stays with Milano, Ascoli Piceno and
Bari/Foggia under the 2008 decree). -/
theorem province_senza_corte :
    (["Monza", "Fermo", "Barletta", "Andria", "Trani"].all
      fun s => (cortePrimoPerNome s).isNone) = true := by decide

/-! ## Tabella A vs tabella B: names of the courts of Trento and Bolzano -/

/-- Names of the second-degree courts as printed in tabella B, in order. -/
def nomiSecondoTabellaB : List String :=
  ["Piemonte", "Valle d'Aosta", "Lombardia", "Veneto", "Friuli-Venezia Giulia",
   "Trentino Alto Adige", "Trentino Alto Adige", "Liguria", "Emilia-Romagna", "Toscana",
   "Umbria", "Marche", "Lazio", "Abruzzo", "Molise", "Campania", "Puglia", "Basilicata",
   "Calabria", "Sicilia", "Sardegna"]

/-- Tabella A names the second-degree courts of the autonomous provinces
«Trento (2°grado )» and «Bolzano (2° grado)», as art. 1 c. 3 requires («in
ciascuna delle province autonome di Trento e di Bolzano … corti di giustizia
tributaria di primo e secondo grado»); tabella B names both «Trentino Alto
Adige», a region that has no second-degree court of its own: the two rows of
tabella B are told apart only by position. -/
theorem nomi_trento_bolzano :
    (corteSecondoTutte.map (·.nome)).length = nomiSecondoTabellaB.length ∧
    corteSecondoTutte.map (·.nome) ≠ nomiSecondoTabellaB ∧
    (nomiSecondoTabellaB.filter (· == "Trentino Alto Adige")).length = 2 := by decide

end LeanLeggi.Codice.GiustiziaTributaria.AnomalieAllegati
