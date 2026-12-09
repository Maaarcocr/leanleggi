import LeanLeggi.Codice.ImposteRedditi.Art232_243
/-!
# TU imposte sui redditi — Allegato D (art. 235 c. 1)
«Regime forfetario dei contribuenti minimi»: profitability coefficients by
sector group, identified by ATECO 2007 codes (art. 235 c. 6).

An ATECO 2007 code is modelled by its first digits: division (2 digits),
group (3rd digit) and class (4th digit); e.g. 47.81 is division 47, group 8,
class 1. The annex never looks further.
-/
namespace LeanLeggi.Codice.ImposteRedditi.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.ParteC

/-- An ATECO 2007 code, up to the class: `divisione.gruppo classe`. -/
structure Ateco2007 where
  divisione : Nat
  gruppo : Nat := 0
  classe : Nat := 0
  deriving DecidableEq, Repr

/-- The nine sector groups of Allegato D («Progressivo»). -/
inductive GruppoSettore
  /-- 1 Industrie alimentari e delle bevande -/
  | alimentari
  /-- 2 Commercio all'ingrosso e al dettaglio -/
  | commercio
  /-- 3 Commercio ambulante di prodotti alimentari e bevande -/
  | ambulanteAlimentari
  /-- 4 Commercio ambulante di altri prodotti -/
  | ambulanteAltri
  /-- 5 Costruzioni e attivita' immobiliari -/
  | costruzioniImmobiliari
  /-- 6 Intermediari del commercio -/
  | intermediari
  /-- 7 Attivita' dei servizi di alloggio e di ristorazione -/
  | alloggioRistorazione
  /-- 8 Attivita' professionali, scientifiche, tecniche, sanitarie, di
  istruzione, servizi finanziari e assicurativi -/
  | professionali
  /-- 9 Altre attivita' economiche -/
  | altre
  deriving DecidableEq, Repr

def tra (lo x hi : Nat) : Bool := lo ≤ x && x ≤ hi

/-- @fonte tu_imposte_redditi all.D 1
«Industrie alimentari e delle bevande (10-11)».
@fonte tu_imposte_redditi all.D 2
«Commercio all'ingrosso e al dettaglio 45 - (da 46.2 a 46.9) - (da 47.1 a
47.7) - 47.9».
@fonte tu_imposte_redditi all.D 3
«Commercio ambulante di prodotti alimentari e bevande 47.81».
@fonte tu_imposte_redditi all.D 4
«Commercio ambulante di altri prodotti 47.82 - 47.89».
@fonte tu_imposte_redditi all.D 5
«Costruzioni e attivita' immobiliari (41-42-43) - (68)».
@fonte tu_imposte_redditi all.D 6
«Intermediari del commercio 46.1».
@fonte tu_imposte_redditi all.D 7
«Attivita' dei servizi di alloggio e di ristorazione (55-56)».
@fonte tu_imposte_redditi all.D 8
«Attivita' professionali, scientifiche, tecniche, sanitarie, di istruzione,
servizi finanziari e assicurativi (64-65-66) - (69-70-71- 72-73-74-75) - (85)
- (86-87-88)».
@fonte tu_imposte_redditi all.D 9
«Altre attivita' economiche (01-02-03) - (05-06-07-08-09) - (12-13-14- …
-33) (35)-(36-37-38-39) - (49-50-51- 52-53) - (58-59-60- 61-62-63) -
(77-78-79- 80-81-82) - (84) - (90-91-92-93) - (94-95-96) - (97-98) - (99)».
Whether a code falls in a sector group (codes column). -/
def nelGruppo (a : Ateco2007) : GruppoSettore → Bool
  | .alimentari => tra 10 a.divisione 11
  | .commercio =>
      a.divisione == 45 || (a.divisione == 46 && tra 2 a.gruppo 9) ||
      (a.divisione == 47 && tra 1 a.gruppo 7) || (a.divisione == 47 && a.gruppo == 9)
  | .ambulanteAlimentari => a.divisione == 47 && a.gruppo == 8 && a.classe == 1
  | .ambulanteAltri => a.divisione == 47 && a.gruppo == 8 && tra 2 a.classe 9
  | .costruzioniImmobiliari => tra 41 a.divisione 43 || a.divisione == 68
  | .intermediari => a.divisione == 46 && a.gruppo == 1
  | .alloggioRistorazione => tra 55 a.divisione 56
  | .professionali =>
      tra 64 a.divisione 66 || tra 69 a.divisione 75 || a.divisione == 85 || tra 86 a.divisione 88
  | .altre =>
      tra 1 a.divisione 3 || tra 5 a.divisione 9 || tra 12 a.divisione 33 || a.divisione == 35 ||
      tra 36 a.divisione 39 || tra 49 a.divisione 53 || tra 58 a.divisione 63 ||
      tra 77 a.divisione 82 || a.divisione == 84 || tra 90 a.divisione 93 ||
      tra 94 a.divisione 96 || tra 97 a.divisione 98 || a.divisione == 99

/-- @fonte tu_imposte_redditi all.D 1
«40%»
@fonte tu_imposte_redditi all.D 2
«40%»
@fonte tu_imposte_redditi all.D 3
«40%»
@fonte tu_imposte_redditi all.D 4
«54%»
@fonte tu_imposte_redditi all.D 5
«86%»
@fonte tu_imposte_redditi all.D 6
«62%»
@fonte tu_imposte_redditi all.D 7
«40%»
@fonte tu_imposte_redditi all.D 8
«78%»
@fonte tu_imposte_redditi all.D 9
«67%»
«Coefficiente di redditivita'» of each group, in percent. -/
def coefficienteGruppo : GruppoSettore → Int
  | .alimentari => 40
  | .commercio => 40
  | .ambulanteAlimentari => 40
  | .ambulanteAltri => 54
  | .costruzioniImmobiliari => 86
  | .intermediari => 62
  | .alloggioRistorazione => 40
  | .professionali => 78
  | .altre => 67

def gruppiSettore : List GruppoSettore :=
  [.alimentari, .commercio, .ambulanteAlimentari, .ambulanteAltri, .costruzioniImmobiliari,
   .intermediari, .alloggioRistorazione, .professionali, .altre]

/-- The sector group of an ATECO 2007 code (the first, and as proved below
the only, group whose codes include it). -/
def gruppoDi (a : Ateco2007) : Option GruppoSettore := gruppiSettore.find? (nelGruppo a)

/-- @fonte tu_imposte_redditi 235 1
«applicando all'ammontare dei ricavi o dei compensi percepiti il coefficiente
di redditivita' nella misura indicata nell'allegato D …, diversificata a
seconda del codice ATECO che contraddistingue l'attivita' esercitata».
@fonte tu_imposte_redditi 235 6
Until the ATECO 2025 coefficients are approved, the coefficient is the
Allegato D one «individuato sulla base del codice corrispondente
all'attivita' esercitata secondo la classificazione ATECO 2007».
The Allegato D coefficient of an ATECO 2007 code (`none` if the code is in no
group). -/
def coefficienteAllegatoD (a : Ateco2007) : Option Int := (gruppoDi a).map coefficienteGruppo

/-- @fonte tu_imposte_redditi 235 1
Art. 235 c. 1 with the coefficient taken from Allegato D by the ATECO 2007
code of the activity: (income, excess contributions to art. 10). -/
def redditoForfetarioAteco (a : Ateco2007) (ricavi contributi perdite : Euro) : Option (Euro × Euro) :=
  (coefficienteAllegatoD a).map fun k =>
    Forfetario.reddito { ricaviPercepiti := ricavi, coefficienteAllegatoD := k,
                         contributiPrevidenziali := contributi, perditePregresse := perdite }

/-- A lawyer (ATECO 69.10): 78 %. -/
theorem avvocato_78 : coefficienteAllegatoD ⟨69, 1, 0⟩ = some 78 := by decide
/-- A street vendor of food (47.81): 40 %; of other goods (47.82): 54 %. -/
theorem ambulanti : coefficienteAllegatoD ⟨47, 8, 1⟩ = some 40 ∧ coefficienteAllegatoD ⟨47, 8, 2⟩ = some 54 := by decide
/-- A commercial agent (46.1x): 62 %; a wholesaler (46.3x): 40 %. -/
theorem agente_grossista : coefficienteAllegatoD ⟨46, 1, 9⟩ = some 62 ∧ coefficienteAllegatoD ⟨46, 3, 0⟩ = some 40 := by decide
/-- A builder (41.20) with 50.000 euro receipts and 5.000 euro contributions:
income 86 % = 43.000, minus 5.000 = 38.000 euro. -/
theorem costruttore : redditoForfetarioAteco ⟨41, 2, 0⟩ 5000000 500000 0 = some (3800000, 0) := by decide

/-- No ATECO code falls in two groups: the classification is a function.
(`nelGruppo` reads the group and class digits only for divisions 46 and 47,
so those are enumerated in full and the others at `d.0 0`.) -/
theorem gruppi_disgiunti :
    (List.range 100).all (fun d => (gruppiSettore.filter (nelGruppo ⟨d, 0, 0⟩)).length ≤ 1) = true ∧
    [46, 47].all (fun d => (List.range 10).all (fun g => (List.range 10).all (fun c =>
      (gruppiSettore.filter (nelGruppo ⟨d, g, c⟩)).length ≤ 1))) = true := by decide +kernel

/-- The divisions in no group of Allegato D are exactly 00, 04, 34, 40, 44,
48, 54, 57, 67, 76, 83, 89 (none of which is an ATECO 2007 division); in
divisions 46 and 47 every code is covered except 46.0, 47.0 and 47.80 (not
ATECO 2007 codes either). -/
theorem divisioni_scoperte :
    (List.range 100).filter (fun d => (gruppoDi ⟨d, 0, 0⟩).isNone) =
      [0, 4, 34, 40, 44, 46, 47, 48, 54, 57, 67, 76, 83, 89] ∧
    [46, 47].all (fun d => (List.range 10).all (fun g => (List.range 10).all (fun c =>
      (gruppoDi ⟨d, g, c⟩).isSome || g == 0 || (d == 47 && g == 8 && c == 0)))) = true := by decide +kernel

end LeanLeggi.Codice.ImposteRedditi.Allegati
