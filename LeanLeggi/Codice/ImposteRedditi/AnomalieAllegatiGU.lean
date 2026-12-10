import LeanLeggi.Codice.ImposteRedditi.AllegatoA
/-!
# TU imposte sui redditi — anomalies of Allegato A seen through the Gazzetta Ufficiale text

Allegato A (art. 188) is partly «Parte di provvedimento in formato grafico» in
the Normattiva export; its full text is taken from the Gazzetta Ufficiale
publication (S.O. n. 26/L to G.U. n. 152 of 3 July 2026). Each theorem states
an anomaly, quoting both sides.
-/
namespace LeanLeggi.Codice.ImposteRedditi.AnomalieAllegatiGU
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.Allegati LeanLeggi.Codice.ImposteRedditi.ParteB

/-! ## Tabella 1 q): consolidated text and Gazzetta Ufficiale disagree on the Hungarian names -/

/-- Tabella 1 q) in the consolidated text (Normattiva), encoded as such in
`tabella1Testuale`: «korlatolt felel6ssegu tarsasag», «egyesi.les»; in the
Gazzetta Ufficiale: «korlátolt felelősségű társaság», «egyesülés». The
consolidated text has transcription errors («6» for «ő», «i.» for «ü») that
no amendment explains; read literally, the Hungarian limited company and
the «egyesülés» as officially spelled are not in tabella 1. -/
theorem ungheria_trascrizione :
    inTabella1 { ordinamento := .ungheria, denominazione := "korlatolt felel6ssegu tarsasag" } = true ∧
    inTabella1 { ordinamento := .ungheria, denominazione := "korlátolt felelősségű társaság" } = false ∧
    inTabella1 { ordinamento := .ungheria, denominazione := "egyesi.les" } = true ∧
    inTabella1 { ordinamento := .ungheria, denominazione := "egyesülés" } = false := by decide

/-! ## Tabella 1 updates itself, tabella 2 does not -/

/-- Art. 188 c. 1 a) and note (1) of tabella 1: tabella 1 is «da considerare
automaticamente aggiornata in conformita' con eventuali modifiche
dell'allegato alla direttiva 2009/133/CE»; tabella 2 has no such clause: the
company must be subject to «una delle imposte indicate nella tabella 2 … o ad
altra che in futuro la sostituisca». A form added to the directive's annex
for a new legal system enters tabella 1 at once, but its corporate tax,
replacing none of the 28 listed, is not in tabella 2, so the company is not
eligible; the directive's annex lists forms and taxes together (Part A and
Part B of Annex I of Dir. 2009/133/CE). -/
theorem tabella2_non_aggiornata :
    let nuova : SocietaTabella1 := { ordinamento := .altro, denominazione := "nuova forma" }
    inTabella1 nuova (aggiuntaDaModificaDirettiva := true) = true ∧
    A188.ammesso (soggettoAllegatoA nuova true false true true ⟨.altro, "nuova imposta"⟩ false true) = false := by
  decide

/-! ## Tabella 2: the United Kingdom row -/

/-- Tabella 2: «— corporation tax nel Regno Unito»; art. 188 c. 1 a):
«soggetti residenti in altri Stati membri dell'Unione europea». Like tabella
1 a ter) (see `AnomalieAllegati2.regno_unito_lettera_morta`), the UK row is
dead letter once the United Kingdom left the Union (1 February 2020, a fact
outside the act entered as `residenteUE := false`): a UK company of tabella
1 paying that listed tax is not eligible. -/
theorem regno_unito_tabella2 :
    let uk : SocietaTabella1 := { ordinamento := .regnoUnito, costituitaSecondoOrdinamento := true }
    inTabella2 ⟨.regnoUnito, "corporation tax"⟩ = true ∧
    A188.ammesso (soggettoAllegatoA uk false false false true ⟨.regnoUnito, "corporation tax"⟩ false true) = false := by
  decide

end LeanLeggi.Codice.ImposteRedditi.AnomalieAllegatiGU
