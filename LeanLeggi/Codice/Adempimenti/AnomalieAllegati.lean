import LeanLeggi.Codice.Adempimenti.AllegatoI
import LeanLeggi.Codice.Adempimenti.Allegato2
/-!
# Anomalies in the annexes of the TU adempimenti

Each theorem states, over the encodings of the annexes and of the articles
that use them, an anomaly of the consolidated text (Normattiva, vigenza 9 Dec
2026). The docstrings quote both sides.

Text-level anomalies that cannot be stated as theorems:
* art. 6 c. 1 b) refers to «la tabella di cui all'allegato 1 del presente
  testo unico», while the annex is headed «Allegato I Tabella (articolo 6)»;
* Allegato I A: «Art. 1 della tariffa: … Concessioni di uso eccezionale di
  beni demaniali», but concessions on public property are in the registro
  tariff, part I, art. 5 c. 2 («Concessioni su beni demaniali, cessioni e
  surrogazioni relative»), not in art. 1;
* Allegato 2 E.3 ends «… della previsione annuale degli EBIT del cedente o
  cedenti in questione in mancanza.»: the object of «in mancanza» (the
  transfer) is missing; encoded as «in mancanza del trasferimento»;
* Allegato 2 D.1 a): «caratteristiche sostanzialmente simili a quelle di un
  contro finanziario» («conto»).
-/
namespace LeanLeggi.Codice.Adempimenti.AnomalieAllegati
open LeanLeggi.Codice LeanLeggi.Codice.Adempimenti.Allegati

/-! ## Allegato I B.2 vs tariff part II art. 2 — stale threshold -/

/-- Registro tariff, part II, art. 2 c. 1: «Scritture private non autenticate
… quando l'ammontare dell'imposta risulti inferiore a euro 200,00 …
euro 200,00». -/
def tariffaP2Art2 (imposta : Euro) : Bool := imposta < 20000

/-- Allegato I, B: «Art. 2 della tariffa: Scritture private quando
l'ammontare dell'imposta risulti inferiore a euro 2,58». The annex entry
names the tariff article but with a threshold 77 times lower than the
article's own (200 euro): a private deed whose tax is 100 euro falls under
tariff part II art. 2, yet the annex does not exempt it, so the entry
covers only deeds with a computed tax under 2,58 euro. -/
theorem soglia_2_58_vs_200 :
    tariffaP2Art2 10000 = true ∧
    inAllegatoI { atto := .p2_art2, imposta := 10000 } = false ∧
    inAllegatoI { atto := .p2_art2, imposta := 257 } = true := by decide

/-! ## Allegato 2 A and B — a test the code does not define -/

/-- Allegato 2 heads categories A and B «collegati al criterio del vantaggio
principale», but no provision of the TU defines that test: art. 202 c. 1 i)
defines only «vantaggio fiscale: uno tra i principali vantaggi, avente natura
fiscale, che ragionevolmente ci si attende dal meccanismo», and art. 205 c. 2
leaves to a decree «i criteri in base ai quali verificare quando i suddetti
meccanismi sono diretti ad ottenere un vantaggio fiscale». Without the
decree's test six of the fifteen hallmarks never apply, whatever the facts. -/
theorem A_B_inerti_senza_criterio (m : Meccanismo) (h : m.criterioVantaggioPrincipale = false) :
    [ElementoDistintivo.A1, .A2, .A3, .B1, .B2, .B3].all (fun e => !sussiste m e) = true := by
  simp [sussiste, collegatoVantaggioPrincipale, h]

end LeanLeggi.Codice.Adempimenti.AnomalieAllegati
