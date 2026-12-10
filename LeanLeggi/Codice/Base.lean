/-!
# Core vocabulary for the tax code

Shared by every act formalized under `LeanLeggi/Codice/`.

Conventions:
* every declaration that renders a comma carries in its docstring a line
  `@fonte <atto> <articolo> <comma>` (and optionally a lettera); the coverage
  tracker `scripts/coverage.py` reads these tags;
* a comma that is only partly captured carries `@parziale <reason>`;
* a comma with no normative content to encode (repeals, spending
  authorizations, pure delegations to a ministerial decree) is listed in
  `Codice/NonNormativi.lean` with `@nonnormativo <reason>`;
* money is in euro cents (`Euro := Int`), times are discrete.

Facts about the world that the tax code takes from elsewhere (the civil code,
registers, court orders) are *inputs*: fields of a facts record, never
invented.
-/
namespace LeanLeggi.Codice

/-- Amounts in euro cents. -/
abbrev Euro := Int

/-- `pct x n d` = x × n / d, truncated (e.g. `pct x 23 100` = 23 % of x). -/
def pct (x : Euro) (n d : Int) : Euro := x * n / d

/-- Calendar year = tax period for natural persons (TU redditi art. 7 c. 1). -/
abbrev Anno := Nat

/-- A day, counted from an arbitrary origin. -/
abbrev Giorno := Int

/-- Fraction of a day, in hours (the code says «considerando anche le
frazioni di giorno»). -/
abbrev Ora := Nat

/-- Hours in a calendar year. -/
def oreAnno (bisestile : Bool) : Nat := (if bisestile then 366 else 365) * 24

/-- «Per la maggior parte del periodo d'imposta»: strictly more than half of
the hours of the period satisfy `p`. -/
def maggiorParte (bisestile : Bool) (p : Ora → Bool) : Bool :=
  2 * ((List.range (oreAnno bisestile)).filter p).length > oreAnno bisestile

/-- A rebuttable presumption («salvo prova contraria»): the presumed fact
holds when its premise holds, unless the contrary has been proved. -/
def presunzione (premessa provaContraria : Bool) : Bool := premessa && !provaContraria

/-- Income categories, TU imposte sui redditi art. 6 c. 1. -/
inductive Categoria
  | fondiari | capitale | lavoroDipendente | lavoroAutonomo | impresa | diversi
  deriving DecidableEq, Repr

/-- Kinds of taxable subjects. -/
inductive TipoSoggetto
  | personaFisica
  | societaSemplice | snc | sas            -- società di persone (art. 5)
  | societaDiCapitali | enteCommerciale | enteNonCommerciale
  | societaArmamento | societaDiFatto | associazioneProfessionale
  deriving DecidableEq, Repr

end LeanLeggi.Codice
