import LeanLeggi.Codice.Collegamenti.Dpr435Dl3
import LeanLeggi.Codice.Adempimenti.Art109_119
/-!
# D.P.R. 435/2001 and D.L. 3/2020 against the testi unici: anomalies

Each theorem states, over the encodings, a disagreement between the two acts
and the testi unici in force from 1 January 2027, checked on the Normattiva
text of 9 Dec 2026. Quotes are from `data/model/*.json`.
-/
namespace LeanLeggi.Codice.Dpr435Dl3.Anomalie
open LeanLeggi.Codice

/-! ## 1. D.P.R. 695/1996 dated «21 dicembre» in TU redditi artt. 74–75, «9 dicembre» in art. 111 -/

/-- A citation of D.P.R. n. 695 of 1996: (citing comma, day, month); the first three are the TU redditi ones. -/
def citazioniDpr695 : List (String × Nat × Nat) :=
  [ ("tu_imposte_redditi 74 1", 21, 12)    -- «decreto del Presidente della Repubblica 21 dicembre 1996, n. 695»
  , ("tu_imposte_redditi 75 2", 21, 12)    -- «decreto del Presidente della Repubblica 21 dicembre 1996, n. 695»
  , ("tu_imposte_redditi 111 13", 9, 12)   -- «decreto del Presidente della Repubblica 9 dicembre 1996, n. 695»
  , ("dpr_435_2001 14 3", 9, 12)           -- «decreto Presidente della Repubblica 9 dicembre 1996, n. 695»
  , ("dpr_435_2001 15 1", 9, 12) ]         -- «decreto del Presidente della Repubblica 9 dicembre 1996, n. 695»

/-- TU imposte sui redditi art. 74 c. 1 and art. 75 c. 2 let the register of
depreciable assets be replaced «secondo le modalita' di cui all'articolo 13 del
decreto del Presidente della Repubblica 7 dicembre 2001, n. 435, e
dell'articolo 2, comma 1, del decreto del Presidente della Repubblica 21
dicembre 1996, n. 695»; art. 111 c. 13, on the same alternative, cites «decreto
del Presidente della Repubblica 9 dicembre 1996, n. 695», and D.P.R. 435
itself (artt. 14 c. 3, 15 c. 1) cites «9 dicembre 1996, n. 695», the date of
the regulation on simplified accounting. The TU carried over the wrong date
of TUIR artt. 65–66 into artt. 74–75 but corrected it in art. 111 (from TUIR
art. 102 c. 8, which also read «21 dicembre»). Same act, two dates. -/
theorem dpr695_due_date :
    (citazioniDpr695.map (·.2.1)).eraseDups = [21, 9] ∧
    ((citazioniDpr695.take 3).map (·.2.1)) = [21, 21, 9] := by
  decide

/-! ## 2. D.P.R. 435 art. 17 c. 3: acconti «dovuti ai sensi della legge 23 marzo 1977, n. 97» -/

/-- TU versamenti art. 241 c. 1 e): «gli articoli 1 e 2 della legge 23 marzo
1977, n. 97» are repealed from 1 January 2027 (art. 243). -/
def abrogatoL97_1977 (art : Nat) : Bool := art == 1 || art == 2

/-- Art. 17 c. 3 still defines the acconti it splits as those «dovuti ai sensi
della legge 23 marzo 1977, n. 97»; the law's only operative articles are
repealed by TU versamenti art. 241 c. 1 e), and art. 2 c. 1 had already been
repealed by D.P.R. 435 itself (art. 19 c. 6 a)). The reference survives only
through the renvoi of art. 241 c. 2 («il riferimento si intende alle
corrispondenti disposizioni del presente testo unico»), i.e. TU versamenti
art. 72, whose c. 4 in turn cites art. 17: the two provisions now cite each
other. `rateAccontoTU` takes the amount from art. 72 c. 1. -/
theorem acconti_legge97_abrogata :
    abrogatoL97_1977 1 = true ∧ abrogatoL97_1977 2 = true ∧
    Collegamenti.Dpr435Dl3.rateAccontoTU (some 100000) 0 false = Dpr435.rateAcconto 100000 := by
  decide

/-! ## 3. Citations of repealed articles of D.P.R. 600/1973 -/

/-- TU adempimenti art. 367 c. 1 h): «articoli da 1 a 16, da 18 a 22, da 31 a
33, da 36 a 44, da 58 a 63, commi 1 e 2, e da 65 a 70 del decreto del
Presidente della Repubblica del 29 settembre 1973, n. 600» (article 7-bis is
counted as 7; art. 63 only partly). -/
def abrogatoDpr600Adempimenti (art : Nat) : Bool :=
  (1 ≤ art && art ≤ 16) || (18 ≤ art && art ≤ 22) || (31 ≤ art && art ≤ 33) ||
    (36 ≤ art && art ≤ 44) || (58 ≤ art && art ≤ 63) || (65 ≤ art && art ≤ 70)

/-- TU versamenti art. 241 c. 1 b): «gli articoli da 23 a 30 e l'articolo 64
del decreto del Presidente della Repubblica 29 settembre 1973, n. 600». -/
def abrogatoDpr600Versamenti (art : Nat) : Bool := (23 ≤ art && art ≤ 30) || art == 64

/-- D.P.R. 600/1973 articles cited, with the citing comma and the TU article
the renvoi clauses (TU adempimenti art. 367 c. 3, TU versamenti art. 241 c. 2)
send them to, read off the TU headings. -/
def citazioniDpr600 : List (String × Nat × String) :=
  [ ("dpr_435_2001 12 1", 13, "tu_adempimenti 19 (Soggetti obbligati alla tenuta di scritture contabili)")
  , ("dpr_435_2001 12 1", 16, "tu_adempimenti 22 (Registro dei beni ammortizzabili)")
  , ("dpr_435_2001 13 1", 18, "tu_adempimenti 23 (Contabilita' semplificata per le imprese minori)")
  , ("dpr_435_2001 14 1", 19, "tu_adempimenti 26 (Scritture contabili degli esercenti arti e professioni)")
  , ("dpr_435_2001 18 1", 7, "none: amends art. 7-bis c. 2, now TU adempimenti art. 54")
  , ("dpr_435_2001 19 3", 11, "none: already repealed by art. 19 c. 2")
  , ("dl_3_2020 1 3", 23, "tu_versamenti 33 (Ritenuta sui redditi di lavoro dipendente)")
  , ("dl_3_2020 1 3", 29, "tu_versamenti 44 (Ritenuta sui compensi e altri redditi corrisposti dallo Stato)") ]

/-- Every article of D.P.R. 600/1973 that the two acts cite is repealed by
a testo unico from 1 January 2027: art. 12 c. 1 («articolo 13, comma primo»,
«articolo 16»), art. 13 c. 1 («articolo 18»), art. 14 c. 1 («articolo 19»),
art. 18 (amending «articolo 7-bis»), art. 19 c. 3 («articolo 11») of D.P.R.
435, and D.L. 3/2020 art. 1 c. 3 («articoli 23 e 29»). The rules of D.P.R. 435
artt. 12–14 thus define their addressees by reference to repealed articles;
they apply through the renvoi clauses to TU adempimenti artt. 19, 22, 23, 26. -/
theorem citazioni_dpr600_abrogate :
    citazioniDpr600.all (fun c => abrogatoDpr600Adempimenti c.2.1 || abrogatoDpr600Versamenti c.2.1) = true := by
  decide

/-! ## 4. D.L. 3/2020 cites repealed TUIR articles; the renvoi matches TU art. 13 c. 1 -/

/-- TU imposte sui redditi art. 376 c. 1 e): «articoli da 1 a 191 del decreto
del Presidente della Repubblica 22 dicembre 1986, n. 917». -/
def abrogatoTuir (art : Nat) : Bool := 1 ≤ art && art ≤ 191

/-- TUIR articles cited by D.L. 3/2020 art. 1 c. 1 (12, 13, 15, 16-bis as 16,
49, 50) and art. 3 cc. 1–2 (10, 13). -/
def articoliTuirCitati : List Nat := [10, 12, 13, 15, 16, 49, 50]

/-- The letters of TUIR art. 50 c. 1 that D.L. 3/2020 art. 1 c. 1 admits:
«lettere a), b), c), c-bis), d), h-bis) e l)». -/
inductive LetteraTuir50 | a | b | c | cbis | d | hbis | l
  deriving DecidableEq, Repr

def lettereDl3 : List LetteraTuir50 := [.a, .b, .c, .cbis, .d, .hbis, .l]

/-- Corresponding letters of TU redditi art. 52 c. 1, by content: a) soci
cooperative, b) indennità a carico di terzi, c) borse di studio, c-bis) → d)
collaborazioni e uffici, d) → e) sacerdoti, h-bis) → m) prestazioni
pensionistiche complementari, l) → o) lavori socialmente utili. -/
def lettera52 : LetteraTuir50 → ImposteRedditi.ParteA.Lettera52
  | .a => .a | .b => .b | .c => .c | .cbis => .d | .d => .e | .hbis => .m | .l => .o

/-- D.L. 3/2020 still describes the incomes that give the trattamento
integrativo, and the reddito complessivo it counts, through TUIR artt. 10, 12,
13, 15, 16-bis, 49 and 50, all repealed by TU redditi art. 376 c. 1 e). Under
the renvoi of art. 376 c. 2 the admitted incomes are TU art. 51 (not c. 2 a))
and art. 52 c. 1 letters `lettera52 <$> lettereDl3`; these are exactly the
assimilated incomes for which TU art. 13 c. 1 grants the work detrazione
(«52, comma 1, lettere a), b), c), d), e), m) e o)»), so the renvoi is
coherent: no income gains or loses the trattamento in the move. -/
theorem tuir_abrogato_rinvio_coerente :
    articoliTuirCitati.all abrogatoTuir = true ∧
    ∀ x : ImposteRedditi.ParteA.Lettera52,
      ImposteRedditi.ParteA.fonteDetrazioneLavoro (.assimilato x) = (lettereDl3.map lettera52).contains x := by
  refine ⟨by decide, ?_⟩
  intro x; cases x <;> decide

/-- D.L. 3/2020 art. 3 c. 2 fixes the reddito complessivo «di cui agli articoli
1 e 2 del presente decreto-legge»; art. 2 («Ulteriore detrazione») is
«ARTICOLO ABROGATO DALLA L. 30 DICEMBRE 2021, N. 234». The coverage model
lists art. 2 as abrogated; the half of the reference that points to it is
dead. -/
def articoliDl3Vigenti : List Nat := [1, 3, 4, 5]

theorem dl3_art3_rinvia_ad_art2_abrogato : 2 ∉ articoliDl3Vigenti := by decide

/-! ## 5. ISA taxpayers: 50 % first instalment, but no penalty from 40 % -/

/-- TU versamenti art. 72 c. 4 makes ISA taxpayers pay the acconto «ai sensi
dell'articolo 17 del decreto del Presidente della Repubblica 7 dicembre 2001,
n. 435, in due rate ciascuna nella misura del 50 per cento». The penalty
exemption of art. 74 c. 3 b) is calibrated on the 40 % first instalment of
art. 17 c. 3 («se l'importo versato non e' inferiore al 40 per cento della
somma che risulterebbe dovuta a titolo di acconto»). An ISA taxpayer who owes
1,000 euro of acconto and pays 400 euro in June underpays the first
instalment by 100 euro, and incurs no penalty. -/
theorem isa_prima_rata_sanzione_esclusa :
    (Collegamenti.Dpr435Dl3.rateAccontoTU (some 100000) 0 true).1 = 50000 ∧
    Versamenti.carenzaAcconto 50000 40000 = 10000 ∧
    Versamenti.sanzioneAccontoEsclusa
      { irpef := true, impostaNettaAnno := 100000, accontoDovutoAnno := 100000,
        primaRata := 40000, totaleVersato := 40000, casoConiugi := false } .prima false = true := by
  decide

/-! ## 6. Rules of the testi unici tied to art. 17 that cannot apply from 2027 -/

/-- TU imposte sui redditi art. 280 c. 7: for the first period the DTA fee «e'
invece effettuato, in ogni caso, entro il 31 luglio 2016 senza
l'applicazione dell'articolo 17, comma 2» of D.P.R. 435. The TU applies from
1 January 2027 (art. 377): for every payment year it governs, the 2016 clause
is dead and only the art. 17 route remains. -/
theorem art280_clausola_2016_inapplicabile (anno : Nat) (h : 2027 ≤ anno) (f : Dpr435.FattiSaldo)
    (p : Dpr435Dl3.Data) (c : Euro) :
    Collegamenti.Dpr435Dl3.importoCanoneDta anno f p c =
      Dpr435.importoSaldo (Dpr435.termineSaldo f) p c := by
  have : anno ≠ 2016 := by omega
  simp [Collegamenti.Dpr435Dl3.importoCanoneDta, this, Collegamenti.Dpr435Dl3.termineTU,
    ImposteRedditi.ParteC.A280.termine]

/-- TU adempimenti art. 110 c. 1 copies the art. 17 c. 2 mechanism for 2024
only («entro il trentesimo giorno successivo al 31 luglio 2024, maggiorando le
somme da versare dello 0,40 per cento»). Every payment made while the TU is in
force (from 2027) is outside every window of the rule. -/
theorem art110_proroga_2024_inapplicabile (amm : Bool) (importo : Euro) (v : Adempimenti.Data)
    (h : 2027 ≤ v.anno) : Adempimenti.versamentoProrogato2024 amm importo v = none := by
  have e : (Adempimenti.Data.mk 2024 7 31).piuGiorni 30 = ⟨2024, 8, 30⟩ := by decide
  unfold Adempimenti.versamentoProrogato2024
  simp only [e, Adempimenti.entro, Adempimenti.Data.leB, Adempimenti.Data.chiave]
  have h1 : ¬ v.anno * 10000 + v.mese * 100 + v.giorno ≤ 2024 * 10000 + 6 * 100 + 30 := by omega
  have h2 : ¬ v.anno * 10000 + v.mese * 100 + v.giorno ≤ 2024 * 10000 + 7 * 100 + 31 := by omega
  have h3 : ¬ v.anno * 10000 + v.mese * 100 + v.giorno ≤ 2024 * 10000 + 8 * 100 + 30 := by omega
  simp [h1, h2, h3]

end LeanLeggi.Codice.Dpr435Dl3.Anomalie
