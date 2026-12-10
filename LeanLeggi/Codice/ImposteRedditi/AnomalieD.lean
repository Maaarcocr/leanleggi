import LeanLeggi.Codice.ImposteRedditi.Art076_080
import LeanLeggi.Codice.ImposteRedditi.Art301_307
import LeanLeggi.Codice.ImposteRedditi.Art348_360
/-!
# Anomalies in TU imposte sui redditi, artt. 281–377

Each theorem states, over the encodings, a defect of the text: a reference
whose target does not say what the referring provision needs, or two lists
that should agree and do not. Every docstring quotes the provisions
involved (Normattiva text as of 9 Dec 2026).
-/
namespace LeanLeggi.Codice.ImposteRedditi.AnomalieD
open LeanLeggi.Codice
open LeanLeggi.Codice.ImposteRedditi.ParteD

/-! ## Artt. 306 c. 6, 307 c. 13 → art. 77 c. 4 -/

/-- Art. 306 c. 6: on closing the account, losses of the regime del
risparmio amministrato «possono essere … portate in deduzione ai sensi
dell'articolo 77, comma 4»; art. 307 c. 13 says the same for the negative
result of a managed portfolio. Art. 77 c. 4 covers only gains on holdings in
entities «residenti o localizzati in Stati o territori a regime fiscale
privilegiato»: a gain on any other security is outside it. -/
theorem art77c4_solo_paradisi (negoziata esimente : Bool) :
    ParteA.plusParadisoIntegrale false negoziata esimente = false := by
  simp [ParteA.plusParadisoIntegrale]

/-- And those tax-haven gains are exactly the ones art. 304 c. 1 keeps out of
the substitute tax that the art. 306 and 307 regimes apply: «L'imposta
sostitutiva non si applica alle plusvalenze … di cui all'articolo 77,
comma 4, salvo la dimostrazione … » (and art. 307 c. 1: «L'opzione non
produce effetto per i redditi … di cui all'articolo 77, comma 4»). So the
losses that arts. 306 c. 6 and 307 c. 13 send to «articolo 77, comma 4» can
never be losses of that comma; the carry-forward rule for ordinary
redditi diversi is art. 77 c. 6. -/
theorem sostitutiva_esclude_art77c4 (reddito : Euro) (whiteList cripto emt : Bool) (d : Data) :
    sostitutivaRedditiDiversi reddito whiteList true false cripto emt d = none := by
  simp [sostitutivaRedditiDiversi]

/-! ## Art. 352 cc. 1–3: election lists -/

/-- Art. 347 c. 2: the deemed-distribution election is «esercitata ai sensi
dell'articolo 352, comma 2» and «ha validita' per un esercizio». Art. 352
c. 2 lists «… 337, comma 1 e 240, comma 2» and art. 352 c. 1 does not list
it either: art. 347 c. 2 gets no duration from art. 352. -/
theorem art347c2_senza_durata : durataOpzione "347.2" = none := by decide

/-- Art. 352 c. 2 instead names «240, comma 2», a coordination rule outside
the Pillar Two title (art. 240 «Norme di coordinamento», c. 2 on income
requirements), which contains no election. -/
theorem art352c2_cita_240c2 : opzioniAnnuali352c2.contains "240.2" = true := by decide

/-- Art. 352 c. 3 lists the elections «comunicate all'autorita' fiscale»
and includes «347, comma 2», while art. 352 c. 2 (which should give it its
one-year duration) does not. -/
theorem art347c2_comunicata_ma_non_annuale :
    opzioniComunicate352c3.contains "347.2" = true ∧ opzioniAnnuali352c2.contains "347.2" = false := by
  decide

/-- Art. 352 c. 2 lists «328, comma 6» and «332, commi 2 e 3» as one-year
elections; art. 352 c. 3 lists «332, comma 2» but neither «328, comma 6» nor
«332, comma 3»: the two lists of elections of the same title disagree. -/
theorem art352_liste_discordanti :
    opzioniAnnuali352c2.contains "328.6" = true ∧ opzioniComunicate352c3.contains "328.6" = false ∧
    opzioniAnnuali352c2.contains "332.3" = true ∧ opzioniComunicate352c3.contains "332.3" = false := by
  decide

end LeanLeggi.Codice.ImposteRedditi.AnomalieD
