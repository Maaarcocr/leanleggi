import LeanLeggi.Codice.ImposteRedditi.Art348_360
/-!
# TU imposte sui redditi — Allegato C (art. 355 c. 1)
«Imposizione minima globale - Riduzione da attivita' economica sostanziale»:
the transitional rates that replace the 5 % of art. 335 cc. 3 (payroll) and 4
(tangible assets), by the calendar year in which the fiscal year begins.

Item numbering: the annex has two unnumbered paragraphs, each with lettere
a)–l); `1.x` are the payroll lettere, `2.x` the tangible-asset lettere.
-/
namespace LeanLeggi.Codice.ImposteRedditi.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.ParteD

/-- @fonte tu_imposte_redditi all.C 1.a
«Per la riduzione basata sulle spese salariali, l'aliquota del 5 per cento e'
sostituita dalle seguenti: a) nel 2023 e' pari al 10 per cento»
@fonte tu_imposte_redditi all.C 1.b
«b) nel 2024 e' pari al 9,8 per cento»
@fonte tu_imposte_redditi all.C 1.c
«c) nel 2025 e' pari al 9,6 per cento»
@fonte tu_imposte_redditi all.C 1.d
«d) nel 2026 e' pari al 9,4 per cento»
@fonte tu_imposte_redditi all.C 1.e
«e) nel 2027 e' pari al 9,2 per cento»
@fonte tu_imposte_redditi all.C 1.f
«f) nel 2028 e' pari al 9,0 per cento»
@fonte tu_imposte_redditi all.C 1.g
«g) nel 2029 e' pari al 8,2 per cento»
@fonte tu_imposte_redditi all.C 1.h
«h) nel 2030 e' pari al 7,4 per cento»
@fonte tu_imposte_redditi all.C 1.i
«i) nel 2031 e' pari al 6,6 per cento»
@fonte tu_imposte_redditi all.C 1.l
«l) nel 2032 e' pari al 5,8 per cento»
Payroll carve-out rate by the calendar year in which the fiscal year begins
(per thousand); `none` outside 2023–2032. -/
def allegatoCSpeseSalariali : Nat → Option Rapporto
  | 2023 => some ⟨100, 1000⟩
  | 2024 => some ⟨98, 1000⟩
  | 2025 => some ⟨96, 1000⟩
  | 2026 => some ⟨94, 1000⟩
  | 2027 => some ⟨92, 1000⟩
  | 2028 => some ⟨90, 1000⟩
  | 2029 => some ⟨82, 1000⟩
  | 2030 => some ⟨74, 1000⟩
  | 2031 => some ⟨66, 1000⟩
  | 2032 => some ⟨58, 1000⟩
  | _ => none

/-- @fonte tu_imposte_redditi all.C 2.a
«Per la riduzione basata sulle immobilizzazioni materiali, l'aliquota del 5
per cento e' sostituita dalle seguenti: a) nel 2023 e' pari al 8 per cento»
@fonte tu_imposte_redditi all.C 2.b
«b) nel 2024 e' pari al 7,8 per cento»
@fonte tu_imposte_redditi all.C 2.c
«c) nel 2025 e' pari al 7,6 per cento»
@fonte tu_imposte_redditi all.C 2.d
«d) nel 2026 e' pari al 7,4 per cento»
@fonte tu_imposte_redditi all.C 2.e
«e) nel 2027 e' pari al 7,2 per cento»
@fonte tu_imposte_redditi all.C 2.f
«f) nel 2028 e' pari al 7,0 per cento»
@fonte tu_imposte_redditi all.C 2.g
«g) nel 2029 e' pari al 6,6 per cento»
@fonte tu_imposte_redditi all.C 2.h
«h) nel 2030 e' pari al 6,2 per cento»
@fonte tu_imposte_redditi all.C 2.i
«i) nel 2031 e' pari al 5,8 per cento»
@fonte tu_imposte_redditi all.C 2.l
«l) nel 2032 e' pari al 5,4 per cento»
Tangible-asset carve-out rate by the calendar year in which the fiscal year
begins (per thousand); `none` outside 2023–2032. -/
def allegatoCImmobilizzazioni : Nat → Option Rapporto
  | 2023 => some ⟨80, 1000⟩
  | 2024 => some ⟨78, 1000⟩
  | 2025 => some ⟨76, 1000⟩
  | 2026 => some ⟨74, 1000⟩
  | 2027 => some ⟨72, 1000⟩
  | 2028 => some ⟨70, 1000⟩
  | 2029 => some ⟨66, 1000⟩
  | 2030 => some ⟨62, 1000⟩
  | 2031 => some ⟨58, 1000⟩
  | 2032 => some ⟨54, 1000⟩
  | _ => none

/-- @fonte tu_imposte_redditi 355 1
«Ai fini dell'applicazione delle disposizioni dell'articolo 335, commi 3 e 4,
l'aliquota del 5 per cento e' sostituita da quella indicata nell'allegato C,
riportata in corrispondenza di ciascuno degli esercizi che iniziano nell'anno
solare ivi indicato.» Art. 355 c. 1 applied to the two tables of Allegato C:
payroll carve-out (art. 335 c. 3) at the transitional rate for the year in
which the fiscal year begins; 5 % outside 2023–2032. -/
def riduzioneSalariTransitoria (annoInizio : Nat) (speseAmmissibili capitalizzate imputabiliArt324 : Euro) : Euro :=
  (aliquotaSostanzaTransitoria allegatoCSpeseSalariali annoInizio).applica
    (speseAmmissibili - capitalizzate - imputabiliArt324)

/-- @fonte tu_imposte_redditi 355 1
Tangible-asset carve-out (art. 335 cc. 4–5) at the Allegato C rate for the
year in which the fiscal year begins; 5 % outside 2023–2032. -/
def riduzioneBeniTransitoria (annoInizio : Nat)
    (valoreInizio valoreFine immobiliInvestimentoMedi beniArt324Medi : Euro) : Euro :=
  (aliquotaSostanzaTransitoria allegatoCImmobilizzazioni annoInizio).applica
    ((valoreInizio + valoreFine) / 2 - immobiliInvestimentoMedi - beniArt324Medi)

/-- @fonte tu_imposte_redditi 355 1
Transitional payroll carve-out with the payroll «imputabili a un reddito
escluso a norma dell'articolo 324» (art. 335 c. 3 b)) allocated by art. 324
c. 4: direct payroll of the excluded shipping activity, plus indirect payroll
in the ratio of shipping revenues to total revenues.
@collega tu_imposte_redditi 324 4 -/
def riduzioneSalariTransitoriaC (annoInizio : Nat) (speseAmmissibili capitalizzate salariDirettiTrasporto
    salariIndiretti ricaviTrasporto ricaviTotali : Euro) : Euro :=
  riduzioneSalariTransitoria annoInizio speseAmmissibili capitalizzate
    (costiAttivita salariDirettiTrasporto salariIndiretti ricaviTrasporto ricaviTotali)

theorem riduzioneSalariTransitoriaC_eq (y : Nat) (s c d i r t : Euro) :
    riduzioneSalariTransitoriaC y s c d i r t =
      riduzioneSalariTransitoria y s c (costiAttivita d i r t) := rfl

/-- Fiscal year starting in 2026: payroll carve-out at 9,4 % (1 million euro
of payroll gives 94.000 euro), tangible assets at 7,4 %. -/
theorem sbie_2026 :
    riduzioneSalariTransitoria 2026 100000000 0 0 = 9400000 ∧
    riduzioneBeniTransitoria 2026 100000000 100000000 0 0 = 7400000 := by decide

/-- From fiscal years starting in 2033 the ordinary 5 % of art. 335 applies,
and the result coincides with `riduzioneSalari`. -/
theorem sbie_2033_ordinaria :
    riduzioneSalariTransitoria 2033 100000000 0 0 = riduzioneSalari 100000000 0 0 := by decide

/-- Both tables decrease every year, and the 2032 rates are still above the
5 % they replace. -/
theorem allegatoC_decrescente :
    (List.range 9).all (fun i =>
      match allegatoCSpeseSalariali (2023 + i + 1), allegatoCSpeseSalariali (2023 + i),
            allegatoCImmobilizzazioni (2023 + i + 1), allegatoCImmobilizzazioni (2023 + i) with
      | some a, some b, some c, some d => Rapporto.lt a b && Rapporto.lt c d
      | _, _, _, _ => false) = true ∧
    Rapporto.lt ⟨5, 100⟩ ⟨58, 1000⟩ = true ∧ Rapporto.lt ⟨5, 100⟩ ⟨54, 1000⟩ = true := by decide

end LeanLeggi.Codice.ImposteRedditi.Allegati
