import LeanLeggi.Codice.Adempimenti.Art201_209
import LeanLeggi.Codice.Adempimenti.Art283_290
import LeanLeggi.Codice.Adempimenti.Art364_368
/-!
# TU adempimenti e accertamento, artt. 181–368: anomalies

Textual anomalies of the second half of the TU, each proved on the encoding.
@nonnormativo This file states properties of the text; it encodes no comma.
-/

namespace LeanLeggi.Codice.Adempimenti.AnomalieB
open LeanLeggi.Codice
open LeanLeggi.Codice.Adempimenti.ParteB

/-! ## Art. 202 c. 1 e) — asymmetric thresholds -/

/-- Art. 202 c. 1 e) 2): «ha una partecipazione superiore al 25 per cento del
capitale o del patrimonio di un altro soggetto»; e) 4): «ha diritto ad almeno
il 25 per cento degli utili di un altro soggetto».
A share of exactly 25% of the profits makes two businesses associated, a share
of exactly 25% of the capital (or votes) does not. The asymmetry is inherited
from art. 3(23) of directive 2011/16/EU as amended by DAC6, so it is a choice
of the source rather than a drafting slip of the TU. -/
theorem art202_soglia_utili_vs_capitale :
    impresaAssociata { influenzaDominanteDM2018 := false, quotaCapitale := 0, dirittiVoto := 0, quotaUtili := 25 } = true ∧
    impresaAssociata { influenzaDominanteDM2018 := false, quotaCapitale := 25, dirittiVoto := 0, quotaUtili := 0 } = false ∧
    impresaAssociata { influenzaDominanteDM2018 := false, quotaCapitale := 0, dirittiVoto := 25, quotaUtili := 0 } = false := by
  decide

/-! ## Art. 211 c. 1 e)–g) — missing definitions -/

/-- Labels of the lettere of art. 211 c. 1, in the order in which they appear
in the published text (data/model/tu_adempimenti.json). -/
def lettere211c1 : List String :=
  ["a", "b", "c", "d", "e", "h", "i", "l", "m", "n", "o", "p", "q", "r", "s",
   "u", "v", "z", "aa", "bb", "cc", "dd", "ee", "ff"]

/-- Lettere of art. 211 c. 1 cited by art. 210 cc. 1 and 2. -/
def rinviiArt210 : List String := ["g"]

/-- Art. 210 c. 1: «... giurisdizioni non appartenenti all'Unione europea che
hanno sottoscritto un accordo di cui all'articolo 211, comma 1, lettera g)»
(and c. 2 twice: «accordi qualificanti effettivi di cui all'articolo 211,
comma 1, lettera g)»).
Art. 211 c. 1 e) 1): «e' costituito a norma delle leggi di una giurisdizione
qualificata non-UE; ordo qualificante effettivo tra Autorita' competenti»: un
accordo tra le Autorita' competenti dello Stato e quelle di una giurisdizione
non-UE ...».
The text jumps from e) 1) into the tail of the definition of «accordo
qualificante effettivo»: points 2)–3) of e), lettera f) and the head of
lettera g) are missing, so the lettera g) cited by art. 210 does not exist. -/
theorem art211_lettera_g_mancante :
    rinviiArt210.all (fun l => !lettere211c1.contains l) = true ∧
    lettere211c1.contains "f" = false := by
  decide

/-! ## Art. 286 c. 4 — danger to collection for a partial assessment -/

/-- Art. 286 c. 4: «Nelle ipotesi di cui all'articolo 283, comma 4, e
all'articolo 285, comma 3, devono essere inoltre indicate, a pena di
annullabilita', le ragioni di pericolo per la riscossione dell'imposta».
Art. 283 c. 4: «... qualora dalle attivita' istruttorie ... risultino elementi
che consentono di stabilire l'esistenza di corrispettivi o di imposta in tutto
o in parte non dichiarati ... puo' limitarsi ad accertare, in base agli
elementi predetti, ...».
The partial assessment needs no danger to collection, yet its notice is
annullable unless it states reasons of danger: a fully reasoned partial notice
with no such danger is annullable, while the same contents suffice for an
ordinary rectification. -/
theorem art286_pericolo_parziale :
    parzialeIvaAmmesso true false true = true ∧
    avvisoIvaAnnullabile (.parziale false)
      ⟨true, true, true, true, false, true⟩ = true ∧
    avvisoIvaAnnullabile (.rettifica false)
      ⟨true, true, true, true, false, true⟩ = false := by
  decide

/-! ## Artt. 364, 365, 365-bis c. 6 — rates never set for 2020-2021 -/

/-- Art. 364 c. 6: «per i soli periodi d'imposta 2020 e 2021, i soggetti di cui
al comma 1 applicano le imposte sostitutive di cui ai commi 4 e 5 diminuite del
30 per cento».
Art. 364 c. 4: «Per le annualita' 2018, 2019 e 2022, i soggetti di cui al comma
1 applicano l'imposta sostitutiva ...» (c. 5 likewise; art. 365: 2019, 2022 e
2023; art. 365-bis: 2022 e 2023).
Cc. 4-5 set the substitute taxes only for years that exclude 2020 and 2021,
so c. 6 reduces taxes that the text never establishes for those years. The
encoding applies the cc. 4-5 rates anyway. -/
theorem art364_365_c6_anni_covid (d : Data) :
    [cfg364, cfg365, cfg365bis d].all (fun cfg =>
      [2020, 2021].all (fun a => !cfg.anniAliquote.contains a && cfg.anniPeriodo.contains a)) = true := by
  simp [cfg364, cfg365, cfg365bis]

/-! ## Art. 365-bis c. 17 — a «proroga» that shortens terms -/

/-- Art. 365-bis c. 17, second period: «In ogni caso, per i soggetti a cui si
applicano gli ISA che rinnovano l'adesione ... i termini di decadenza per
l'accertamento, di cui al medesimo articolo 293, sono prorogati al 31 dicembre
2027».
Art. 365 c. 17, second period (same wording elsewhere): «... i termini di
decadenza per l'accertamento ... in scadenza al 31 dicembre 2025, sono
prorogati al 31 dicembre 2026».
Art. 365-bis drops «in scadenza al ...», so every term, including those that
lapse after 2027 (e.g. tax year 2025, lapsing on 31 December 2031 under art.
293), is literally «prorogato» to an earlier date. -/
theorem art365bis_c17_proroga_anticipa (d : Data) :
    termineAccertamentoCPB (cfg365bis d) 2025 false ⟨2031, 12, 31⟩ = ⟨2027, 12, 31⟩ ∧
    Data.lt ⟨2027, 12, 31⟩ ⟨2031, 12, 31⟩ = true :=
  ⟨rfl, by decide⟩

end LeanLeggi.Codice.Adempimenti.AnomalieB
