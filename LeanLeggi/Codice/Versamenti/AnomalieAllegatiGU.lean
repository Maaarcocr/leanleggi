import LeanLeggi.Codice.Versamenti.AllegatiAB
import LeanLeggi.Codice.ImposteRedditi.AllegatoA
/-!
# TU versamenti e riscossione — anomalies of Allegati A and B (art. 53)

The annexes are «Parte di provvedimento in formato grafico» in the Normattiva
export; their text is taken from the Gazzetta Ufficiale publication (S.O. n.
8/L to G.U. n. 71 of 26 March 2025, pp. 149–151). Each theorem states an
anomaly, quoting both sides. Some compare with Allegato A of the TU imposte
sui redditi (art. 188), which lists the same forms and taxes for the Merger
Directive.
-/
namespace LeanLeggi.Codice.Versamenti.AnomalieAllegatiGU
open LeanLeggi.Codice LeanLeggi.Codice.Versamenti LeanLeggi.Codice.Versamenti.Allegati53

/-! ## Allegato A q) and Allegato B 15): the United Kingdom -/

/-- Allegato A: «q) le società costituite conformemente al diritto del Regno
Unito»; Allegato B: «15) corporation tax nel Regno Unito»; art. 53 c. 4 a):
the beneficiary must «risied[ere] ai fini fiscali in uno Stato membro». A UK
company resident in the UK, paying corporation tax on its income and on the
interest, has an Allegato A form and Allegato B taxes, yet fails c. 4 a)
since the United Kingdom left the Union on 1 February 2020 (a fact outside
the act, entered as `residenteUE := false`). Both entries are dead letter;
no decree under art. 53 c. 8 («sono apportate modifiche agli allegati A e B
conformemente a quanto stabilito in sede unionale») removed them. -/
theorem regno_unito_lettera_morta :
    let uk : SocietaAllegatoA := { stato := .regnoUnito, costituitaSecondoOrdinamento := true }
    inAllegatoA uk = true ∧ inAllegatoB ⟨.regnoUnito, "corporation tax"⟩ = true ∧
    requisitiBeneficiario
      (beneficiario uk false false ⟨.regnoUnito, "corporation tax"⟩ false true ⟨.regnoUnito, "corporation tax"⟩ true) = false := by
  decide

/-! ## Allegato A p): «aktieboag» -/

/-- Allegato A: «p) le società di diritto svedese denominate «aktieboag» e
«försäkringsaktiebolag»». «aktieboag» is not a Swedish word: the form meant
is the «aktiebolag» (limited company), as in TU redditi Allegato A, tabella 1
a bis) («aktiebolag», «bankaktiebolag», «försäkringsaktiebolag», …). Read
literally, the ordinary Swedish limited company has no Allegato A form, while
the insurance limited company does; it is in the Merger-Directive list. -/
theorem svezia_aktieboag :
    inAllegatoA { stato := .svezia, denominazione := "aktiebolag" } = false ∧
    inAllegatoA { stato := .svezia, denominazione := "aktieboag" } = true ∧
    inAllegatoA { stato := .svezia, denominazione := "försäkringsaktiebolag" } = true ∧
    ImposteRedditi.Allegati.inTabella1 { ordinamento := .svezia, denominazione := "aktiebolag" } = true := by
  decide

/-! ## Allegato A bb), cc), dd): misspelt forms -/

/-- Allegato A: «bb) … «spólka akcyjna», «spólka z ograniczoną
odpowiedzialnością»»; «cc) … «delnška družba», «komanditna delniška
družba»…»; «dd) … «akciová spoločnos», «spolocnost's ručením obmedzeným»,
«komanditná spoločnos», «verejná obchodná spoločnos»…». The same forms are
spelled correctly in TU redditi Allegato A tabella 1: u) «spółka akcyjna»,
x) «delniška družba», y) «akciová spoločnosť», «spoločnosť s ručením
obmedzeným», «komanditná spoločnosť». (The «ó» for «ł», the missing «i» and
the missing «ť» are in the printed page, not artefacts of the PDF text
layer.) Under their real names, the Polish and Slovak companies and the
Slovenian joint-stock company have no Allegato A form. -/
theorem forme_errate :
    inAllegatoA { stato := .polonia, denominazione := "spółka akcyjna" } = false ∧
    inAllegatoA { stato := .slovenia, denominazione := "delniška družba" } = false ∧
    inAllegatoA { stato := .slovacchia, denominazione := "akciová spoločnosť" } = false ∧
    inAllegatoA { stato := .slovacchia, denominazione := "spoločnosť s ručením obmedzeným" } = false ∧
    ImposteRedditi.Allegati.inTabella1 { ordinamento := .polonia, denominazione := "spółka akcyjna" } = true ∧
    ImposteRedditi.Allegati.inTabella1 { ordinamento := .slovenia, denominazione := "delniška družba" } = true ∧
    ImposteRedditi.Allegati.inTabella1 { ordinamento := .slovacchia, denominazione := "akciová spoločnosť" } = true := by
  decide

/-! ## Allegato B 3), 11) vs TU redditi tabella 2: «Körperschaftsteuer» -/

/-- Allegato B: «3) Körperschaftsteuer in Germania», «11) Körperschaftsteuer
in Austria»; TU redditi Allegato A, tabella 2: «— Körperschaftssteuer in
Germania», «— Körperschaftssteuer in Austria». The same tax (the German and
Austrian corporate income tax, «Körperschaftsteuer» in German law) is
spelled two ways in the two testi unici, so neither list contains the other's
name. -/
theorem koerperschaftsteuer :
    inAllegatoB ⟨.germania, "Körperschaftsteuer"⟩ = true ∧
    inAllegatoB ⟨.germania, "Körperschaftssteuer"⟩ = false ∧
    ImposteRedditi.Allegati.inTabella2 ⟨.germania, "Körperschaftssteuer"⟩ = true ∧
    ImposteRedditi.Allegati.inTabella2 ⟨.germania, "Körperschaftsteuer"⟩ = false := by
  decide

end LeanLeggi.Codice.Versamenti.AnomalieAllegatiGU
