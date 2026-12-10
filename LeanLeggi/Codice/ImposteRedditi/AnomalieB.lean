import LeanLeggi.Codice.ImposteRedditi.Art081_093
import LeanLeggi.Codice.ImposteRedditi.Art112_117
import LeanLeggi.Codice.ImposteRedditi.Art157_163
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 81–190: textual anomalies

Each theorem states, on the encoding, a defect of the text. The docstrings
quote both provisions involved.

Anomalies confirmed but not expressible here (no theorem):
* art. 98 c. 4 cites «articolo 82, comma 1, lettera d), del presente articolo»:
  art. 98 has no art. 82; «testo unico» is meant;
* art. 121 c. 2 b) cites «articolo 103, comma 4, lettere a) e b)», but art. 103
  c. 4 has no lettere (the corpus does not index lettere);
* art. 138 c. 5 cites a «dichiarazione presentata ai sensi dell'articolo 137»,
  but art. 137 provides no return; art. 139 c. 1 cites the «opzione di cui
  all'articolo 138», but the option is in art. 137 c. 1.
-/
namespace LeanLeggi.Codice.ImposteRedditi.AnomalieB
open LeanLeggi.Codice.ImposteRedditi.ParteB

/-- Art. 91 c. 1: «Alle plusvalenze imponibili relative alle azioni o quote
alienate a norma degli articoli 2357, quarto comma, 2357-bis, secondo comma, e
2359-ter, del codice civile e a norma dell'articolo 121 del decreto
legislativo 24 febbraio 1998, n. 58, si applicano le disposizioni
dell'articolo 95, comma 4.»

Art. 95 c. 4: «Le plusvalenze realizzate, diverse da quelle di cui
all'articolo 96 … concorrono a formare il reddito per l'intero ammontare
nell'esercizio in cui sono state realizzate.» Spreading over up to five years
is allowed only for businesses (three years' holding) and athletes' rights.

The cross-reference therefore adds nothing: whatever the title, years of holding, instalments or
choice, the gain is taxed in full in the year. -/
theorem art91_rinvio_senza_rateizzazione (t : A91.Titolo) (plus : Euro) (anni rate : Nat) (scelta : Bool) :
    A91.ripartizione t plus anni rate scelta = [plus] := by
  simp [A91.ripartizione, A95.ripartizione]

/-- Art. 112 c. 5: the DTA-linked goodwill quotas are deductible «per il 12
per cento del loro ammontare complessivo nel periodo d'imposta in corso al 31
dicembre 2022 e fino al periodo d'imposta in corso al 31 dicembre 2027».

Art. 112 c. 7: «La deduzione della quota del 13 per cento dell'ammontare dei
componenti negativi prevista dal comma 5, per il periodo d'imposta in corso al
31 dicembre 2025 e per quello successivo, e' differita …».

Comma 5 provides no 13 % quota for 2025 or 2026: it gives 12 %, and the
percentages of c. 5 add up to 100. Reading c. 7 literally (13 % in 2025 and
2026) would make the schedule add up to 102 %. -/
theorem art112_quota_13_inesistente :
    A112.percentualeDTA 2025 = 12 ∧ A112.percentualeDTA 2026 = 12 ∧
    ((List.range 11).map (fun i => A112.percentualeDTA (2019 + i))).foldl (· + ·) 0 = 100 ∧
    ((List.range 11).map (fun i =>
      if 2019 + i = 2025 || 2019 + i = 2026 then 13 else A112.percentualeDTA (2019 + i))).foldl (· + ·) 0
      = 102 := by
  decide

/-- Art. 161 c. 1 a) 4): intermediari finanziari are also «i soggetti che
esercitano in via esclusiva o prevalente l'attivita' di assunzione di
partecipazioni in intermediari finanziari, diversi da quelli di cui al numero
1)».

Art. 161 c. 1 b): «societa' di partecipazione finanziaria: i soggetti che
esercitano in via esclusiva o prevalente l'attivita' di assunzione di
partecipazioni in intermediari finanziari».

The two definitions coincide (the «diversi da quelli di cui al numero 1)»
only excludes subjects already in a) 1)), so every subject in b) is already an
intermediario finanziario under a): category b) is never reached on its own. -/
theorem art161_lettera_b_assorbita (soggetto : Bool) (b : A161.Bilancio) :
    A161.qualifica soggetto b ≠ .partecipazioneFinanziaria := by
  unfold A161.qualifica
  split <;> (try split) <;> (try split) <;> simp

end LeanLeggi.Codice.ImposteRedditi.AnomalieB
