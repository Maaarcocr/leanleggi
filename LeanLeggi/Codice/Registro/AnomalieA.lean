import LeanLeggi.Codice.Registro.Art191_205
/-!
# TU imposta di registro (D.Lgs. 123/2025): anomalies

Anomalies of the text, stated as theorems over the encodings of
`Codice/Registro/`. Each docstring quotes the provisions involved.
Anomalies that are purely textual (amendments recorded in the notes but not
applied: artt. 110 cc. 4–5, 112 c. 5) cannot be stated over the encodings and
are only listed in ANOMALIE.md.
-/
namespace LeanLeggi.Codice.Registro.AnomalieA
open LeanLeggi.Codice LeanLeggi.Codice.Registro

/-! ## Art. 124 c. 1 — «decadenza prevista dall'articolo 112» -/

/-- Art. 124 c. 1: the privilege «si estingue con il decorso di cinque anni
dalla data di apertura della successione o, in caso di dilazione del
pagamento, dal giorno di scadenza dell'ultima rata ovvero dal giorno in cui si
e' verificata la decadenza prevista dall'articolo 112».
Art. 121 c. 3: «Il mancato pagamento della somma pari al 20 per cento … ovvero
di una delle rate … comporta la decadenza dalla rateazione». Art. 112 sets only
the office's decadence terms for notices (cc. 4–6), not a forfeiture of the
deferral. Read as written, no art. 112 event ends a deferral, and the privilege
runs from the last instalment; read as art. 121, it runs from the forfeiture.
Example: deferral forfeited on day 200 (20 % never paid), last instalment due
on day 1000: the two readings give different expiry days. -/
theorem art124_rinvioAllArt112 :
    decadenzaRateazione none 100000 0 = true
    ∧ estinzionePrivilegio 0 (some 1000) (some 200) 1826
        ≠ estinzionePrivilegio 0 (some 1000) none 1826 := by decide

/-! ## Art. 118 c. 1 — «rimborsi fiscali di cui allo stesso articolo 113, comma 6» -/

/-- Art. 118 c. 1: self-assessment takes account «dei rimborsi fiscali di cui
allo stesso articolo 113, comma 6, erogati fino alla presentazione della
dichiarazione». Art. 113 c. 6 mentions refunds only to exclude them («un
evento, diverso da quelli indicati all'articolo 98, comma 4, e dall'erogazione
di rimborsi fiscali»); refunds to the heirs are regulated by art. 113 c. 7
(«I rimborsi fiscali … sono erogati … ai chiamati all'eredita'»). Over the
encodings: a refund never triggers anything under c. 6, while c. 7 pays it. -/
theorem art118_rinvioAllArt113c6 :
    (∀ art98 muta : Bool, dichiarazioneSostitutivaRichiesta art98 true muta = false)
    ∧ rimborsoAlChiamato 1000 (1, 2) true true = 500 := by
  refine ⟨?_, by decide⟩
  intro a m; cases a <;> cases m <;> rfl

/-! ## Art. 114 c. 2 — «lettera e)» soppressa -/

/-- Letter of art. 114 c. 1 for each content item in force. -/
def lettera : Contenuto114 → Char
  | .a_defunto => 'a' | .b_chiamatiELegatari => 'b' | .c_beni => 'c'
  | .d_impiegoDebitiSeiMesi => 'd' | .f_creditiContestati => 'f' | .g_creditiVersoPA => 'g'
  | .h_passivita => 'h' | .i_domicilioEletto => 'i' | .l_valoreNetto => 'l'
  | .m_riduzioniDetrazioni => 'm' | .n_pagamentoIpoCatastali => 'n'

/-- Letters of art. 114 c. 1 that c. 2 requires from a legatee: «lettere a) e
b), nonche' quelli di cui alle lettere c), h), m) e n) … alla lettera e)
limitatamente alle donazioni a suo favore e alla lettera i)». -/
def lettereRichiamate114c2 : List Char := ['a', 'b', 'c', 'h', 'm', 'n', 'e', 'i']

/-- Art. 114 c. 1 e): «((LETTERA SOPPRESSA DAL D.LGS. 5 AGOSTO 2026, N.
141))»; art. 114 c. 2 still requires from a legatee the elements «alla lettera
e) limitatamente alle donazioni a suo favore». The cited letter matches no
item in force. -/
theorem art114c2_letteraESoppressa :
    'e' ∈ lettereRichiamate114c2 ∧ ∀ c : Contenuto114, lettera c ≠ 'e' := by
  refine ⟨by decide, ?_⟩
  intro c; cases c <;> decide

/-! ## Artt. 5 c. 2 and 44 c. 1 — different art. 37 letters -/

/-- Letters of TU IVA art. 37 c. 1 excluded by art. 5 c. 2: «operazioni esenti e
imponibili ai sensi dell'articolo 37, comma 1, lettere h), i), l) e gg)». -/
def lettereArt37Art5 : List Char := ['h', 'i', 'l', 'g']

/-- Letters excluded by art. 44 c. 1: «operazioni esenti ai sensi
dell'articolo 37, comma 1, lettere h), i) e gg)». (`'g'` stands for gg).) -/
def lettereArt37Art44 : List Char := ['h', 'i', 'g']

/-- Art. 5 c. 2 and art. 44 c. 1 repeat the same rule (intra-group supplies and
supplies outside IVA under TU IVA artt. 2, 15, 17–20, 22, 72 c. 6 count as
subject to IVA, except the art. 37 operations), but art. 5 lists art. 37 c. 1
«h), i), l) e gg)» («esenti e imponibili») and art. 44 only «h), i) e gg)»
(«esenti»). An intra-group supply falling under art. 37 c. 1 l) is not deemed
subject to IVA for art. 5 (deeds registrable in case of use) but is deemed
subject to IVA for art. 44 (fixed registration tax). -/
theorem art5_art44_lettereDiverse :
    consideraSoggettaIva
        { soggettaIva := false, infragruppoIva := true, art37 := lettereArt37Art5.contains 'l' } = false
    ∧ soggettaIvaArt44
        { soggettaIva := false, infragruppoIva := true, esenteArt37 := lettereArt37Art44.contains 'l' } = true := by
  decide

/-! ## Art. 123 c. 2 — one third, two thirds and «il resto» -/

/-- Art. 123 c. 2: complementary tax under appeal «deve essere pagata per un
terzo entro il termine di cui all'articolo 120, per due terzi dopo la decisione
della corte di giustizia tributaria di primo grado e per il resto dopo la
decisione della corte di giustizia tributaria di secondo grado». Read
additively, one third plus two thirds is the whole tax and «il resto» is
nothing; the encoding (`complementareRiscuotibile`) reads «due terzi» as a
cumulative ceiling, the only reading under which the third instalment exists. -/
theorem art123c2_restoNullo :
    300 / 3 + 300 * 2 / 3 = (300 : Int)
    ∧ complementareRiscuotibile .dopoPrimo 300 false = 200
    ∧ complementareRiscuotibile .dopoSecondo 300 false = 300 := by decide

end LeanLeggi.Codice.Registro.AnomalieA
