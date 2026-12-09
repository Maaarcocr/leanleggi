import LeanLeggi.Codice.Base
/-!
# Shared vocabulary for TU imposte sui redditi, artt. 81–190 (IRES)

Declarations of each article live in a sub-namespace `A<n>` (e.g. `A93`) so
that they cannot clash with the other parts of the act.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-- A fraction `num/den` (shares, percentages with decimals). -/
abbrev Quota := Int × Int

/-- Apply a fraction to an amount. -/
def applicaQuota (x : Euro) (q : Quota) : Euro := if q.2 = 0 then 0 else x * q.1 / q.2

/-- Sum of a list of amounts. -/
def somma (xs : List Euro) : Euro := xs.foldl (· + ·) 0

/-- The IRES taxpayers of art. 82 c. 1 a)–d). -/
inductive SoggettoIres
  /-- a) resident spa, sapa, srl, cooperatives, mutual insurers, SE, SCE -/
  | societaResidente
  /-- b) resident commercial entities and trusts -/
  | enteCommerciale
  /-- c) resident non-commercial entities and trusts, OICR -/
  | enteNonCommerciale
  /-- d) non-resident companies and entities of any kind -/
  | nonResidente
  deriving DecidableEq, Repr

/-- Rates of the act in force for IRES (art. 86 c. 1): 24 %. -/
def aliquotaIres : Quota := (24, 100)

end LeanLeggi.Codice.ImposteRedditi.ParteB
