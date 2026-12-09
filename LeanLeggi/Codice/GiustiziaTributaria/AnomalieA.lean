import LeanLeggi.Codice.GiustiziaTributaria.Art024_044
import LeanLeggi.Codice.GiustiziaTributaria.Art119_131
/-!
# TU giustizia tributaria (D.Lgs. 175/2024): anomalies, as theorems

Each theorem states, over the encodings, an anomaly of the text (Normattiva,
vigenza 9 Dec 2026). Where the anomaly is a reference whose target is not
what the text says, the relevant facts about the target (which articles or
offices exist) are written down here as small tables taken from the source
text, and the theorem is proved over them.
-/
namespace LeanLeggi.Codice.GiustiziaTributaria.AnomalieA
open LeanLeggi.Codice LeanLeggi.Codice.GiustiziaTributaria

/-! ## Art. 22 c. 5 vs art. 22-ter c. 1 e): minimum suspension -/

/-- Art. 22 c. 5 (giudici tributari): «Si applica la sanzione non inferiore
alla sospensione dalle funzioni per un periodo da un mese a due anni».
Art. 22-ter c. 1 e) (magistrati tributari): «la sospensione dalle funzioni da
tre mesi a due anni». The same sanction has a different floor for the two
kinds of member: a two-month suspension is lawful for an honorary judge and
unlawful for a magistrate. -/
theorem sospensione_minimo_diverso :
    sospensioneGiudiceValida 2 = true ∧ sospensioneMagistratoValida 2 = false := by decide

/-! ## Art. 22-quater c. 5: two grounds of removal joined without «o» -/

/-- The alternative reading (as in the model, D.Lgs. 109/2006 art. 12 c. 5):
removal for the art. 22-bis c. 4 e) conviction, or for the interdiction from
public offices. -/
def rimozioneLetturaAlternativa (a : Addebito) (f : FattiIllecito) : Bool :=
  a == .extra .e_prestitiDaParti || f.interdizionePubbliciUffici

/-- Art. 22-quater c. 5: «Si applica la sanzione della rimozione al magistrato
che sia stato condannato in sede disciplinare per i fatti previsti
dall'articolo 22-bis, comma 4, lettera e), che incorre nella interdizione
perpetua o temporanea dai pubblici uffici in seguito a condanna penale.»
With no «o» before the second «che», the literal text (encoded as
`rimozioneObbligatoria`) makes the two grounds cumulative: a magistrate
disqualified from public office for, say, a disciplinary offence other than
22-bis c. 4 e) is not removed, while the alternative reading removes him. -/
theorem rimozione_letture_divergono :
    rimozioneObbligatoria (.funzioni .g_violazioneLegge) { interdizionePubbliciUffici := true } = false ∧
    rimozioneLetturaAlternativa (.funzioni .g_violazioneLegge) { interdizionePubbliciUffici := true } = true := by
  decide

/-! ## Art. 28 c. 4: an electoral office the act never creates -/

/-- Electoral offices the act sets up for the CPGT elections: the «ufficio
centrale elettorale» (art. 27 c. 2) and the «ufficio elettorale locale» at
each court (art. 27 c. 6). -/
def ufficiElettoraliIstituiti : List String := ["centrale", "locale"]

/-- Art. 28 c. 4: «L'ufficio elettorale regionale decide a maggioranza sulle
contestazioni sorte durante le operazioni di voto». Art. 27 cc. 2 and 6 set up
only a central office and the local offices: the office competent for
disputes on voting is not among them. -/
theorem ufficio_regionale_inesistente : "regionale" ∉ ufficiElettoraliIstituiti := by decide

/-! ## Art. 38 c. 2: «servizi di cui all'articolo 44» -/

/-- What the articles around art. 38 regulate (from their headings and
text): art. 39 the court secretariats, art. 40 their staff, art. 43 the
information system of tax justice, art. 44 the tax section of the Cassazione
and measures to clear its backlog. -/
def oggettoArticolo : Nat → String
  | 39 => "uffici di segreteria delle corti"
  | 40 => "personale delle segreterie"
  | 43 => "sistema informativo della giustizia tributaria"
  | 44 => "sezione tributaria della Corte di cassazione"
  | _ => "altro"

/-- Art. 38 c. 2: «L'ufficio di segreteria, per l'espletamento dei compiti
affidatigli, puo' avvalersi dei servizi di cui all'articolo 44.» Art. 44:
«Presso la Corte di Cassazione e' istituita una sezione civile incaricata
esclusivamente della trattazione delle controversie in materia tributaria»
(c. 1) and organisational measures of the first president (c. 2). Art. 44
provides no services a CPGT secretariat could use. -/
theorem art44_non_servizi :
    oggettoArticolo 44 = "sezione tributaria della Corte di cassazione" ∧
    oggettoArticolo 44 ≠ "sistema informativo della giustizia tributaria" := by decide

/-! ## Art. 102 c. 1: «articolo 69-trices» -/

/-- Articles of the TU sanzioni (D.Lgs. 173/2024) whose number begins with
«69-tric», as they appear in the text in force. -/
def articoli69TricTUSanzioni : List String :=
  ["69-tricies", "69-triciessemel", "69-triciesbis", "69-triciester"]

/-- Art. 102 c. 1: «ferma restando la riduzione delle sanzioni prevista
dall'articolo 69-trices del testo unico delle sanzioni tributarie». The TU
sanzioni has no art. 69-trices; the reduction for judicial conciliation is in
art. 69-tricies («Le sanzioni amministrative si applicano nella misura del
quaranta per cento del minimo …»). -/
theorem art69trices_inesistente :
    "69-trices" ∉ articoli69TricTUSanzioni ∧ "69-tricies" ∈ articoli69TricTUSanzioni := by decide

/-! ## New: art. 26 cc. 1–2, a censured judge eligible but not a voter -/

/-- Art. 26 c. 1: «Non possono essere eletti al Consiglio di presidenza, e sono
altresi' esclusi dal voto, i componenti … sottoposti … ad una sanzione piu'
grave dell'ammonimento.» Art. 26 c. 2: «Il componente … sottoposto alla
sanzione della censura e' eleggibile dopo tre anni dalla data del relativo
provvedimento, se non gli e' stata applicata altra sanzione». Only
eligibility is restored: three years after a censure a judge may be elected
to the Council but still may not vote for it. -/
theorem censurato_eleggibile_non_elettore :
    eleggibileCPGT [(.censura, 3)] = true ∧ elettoreCPGT [.censura] = false := by decide

end LeanLeggi.Codice.GiustiziaTributaria.AnomalieA
