import LeanLeggi.Codice.ImposteRedditi.AllegatoA
import LeanLeggi.Codice.ImposteRedditi.AllegatoI
/-!
# Anomalies in the annexes of the TU imposte sui redditi

Each theorem states, over the encodings of the annexes and of the articles
that use them, an anomaly of the consolidated text (Normattiva, vigenza 9 Dec
2026). The docstrings quote both sides.
-/
namespace LeanLeggi.Codice.ImposteRedditi.AnomalieAllegati2
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.Allegati LeanLeggi.Codice.ImposteRedditi.ParteB

/-! ## Allegati H and I — three municipalities in both lists -/

/-- A worker resident in `c` who meets lettere a) and c) of art. 221 c. 1
and worked only in the canton of Grigioni. -/
def soloGrigioni (c : Comune) : FrontaliereComune :=
  ⟨c, true, true, false, false, true⟩

/-- Allegato H: «Provincia di Brescia: Ponte di Legno; … Provincia di
Sondrio: Andalo Valtellino, Bema»; Allegato I lists the same three
municipalities («Ponte di Legno», «Andalo Valtellino», «Bema»). Art. 221 c.
5 gives the Allegato I municipalities the option only for work «nei cantoni
del Ticino e del Vallese», excluding the Grigioni allowed by c. 1 b); but for
these three municipalities c. 1 applies anyway through Allegato H, so the
c. 5 restriction bites on 82 of the 85 Allegato I municipalities and not on
the other three: a Grigioni worker from Ponte di Legno may opt, one from the
neighbouring Vezza d'Oglio (Allegato I only) may not. -/
theorem comuni_in_H_e_I :
    (allegatoH.filter inAllegatoI).map (·.nome) = ["Ponte di Legno", "Andalo Valtellino", "Bema"] ∧
    puoOptareComune (soloGrigioni ⟨.lombardia, "Brescia", "Ponte di Legno"⟩) = true ∧
    puoOptareComune (soloGrigioni ⟨.lombardia, "Brescia", "Vezza d'Oglio"⟩) = false := by decide

/-! ## Allegato A, tabella 1 a ter) — the United Kingdom -/

/-- Allegato A, tabella 1: «a ter) le societa' costituite conformemente al
diritto del Regno Unito»; art. 188 c. 1 a) covers «soggetti residenti in
altri Stati membri dell'Unione europea». A UK company is in tabella 1, yet
cannot be admitted, since it is not resident in a Member State (the United
Kingdom left the Union on 1 February 2020: a fact outside the act, entered
as `residenteUE := false`). The entry is dead letter; the automatic update
clause («da considerare automaticamente aggiornata in conformita' con
eventuali modifiche dell'allegato alla direttiva 2009/133/CE») did not
remove it. -/
theorem regno_unito_lettera_morta :
    let uk : SocietaTabella1 := { ordinamento := .regnoUnito, costituitaSecondoOrdinamento := true }
    inTabella1 uk = true ∧
    A188.ammesso (soggettoAllegatoA uk false false false true ⟨.regnoUnito, "corporation tax"⟩ false true) = false := by decide

/-! ## Allegato A, tabella 1 l) vs art. 188 c. 1 a) — Italian entities -/

/-- Art. 188 c. 1 a), the Italian forms: «societa' per azioni, in accomandita
per azioni, a responsabilita' limitata, cooperative e di mutua
assicurazione, enti pubblici e privati aventi per oggetto esclusivo o
principale l'esercizio di attivita' commerciali». -/
def formaItalianaArt188 (denominazione : String) (ente oggettoEsclusivoOPrincipaleCommerciale : Bool) : Bool :=
  ["societa' per azioni", "societa' in accomandita per azioni", "societa' a responsabilita' limitata",
   "societa' cooperative", "societa' di mutua assicurazione"].contains denominazione ||
  (ente && oggettoEsclusivoOPrincipaleCommerciale)

/-- Art. 188 c. 1 a) admits Italian «enti pubblici e privati aventi per
oggetto esclusivo o principale l'esercizio di attivita' commerciali»;
Allegato A, tabella 1 l), the list of Italian-law companies to which the
same article refers, includes «gli enti pubblici e privati che esercitano
attivita' unicamente o parzialmente commerciali». An Italian entity whose
commercial activity is only secondary is in tabella 1 but outside the
article's own list. -/
theorem enti_parzialmente_commerciali :
    inTabella1 { ordinamento := .italia, entePubblicoOAltroEnte := true, attivitaCommerciale := true } = true ∧
    formaItalianaArt188 "" true false = false := by decide

end LeanLeggi.Codice.ImposteRedditi.AnomalieAllegati2
