import LeanLeggi.Codice.Base
/-!
# TU imposta di registro (D.Lgs. 123/2025): shared vocabulary

Types used across the files of `Codice/Registro/`. The TU gathers the imposta
di registro (artt. 1–70), the imposte ipotecaria e catastale (artt. 71–86),
the imposta sulle successioni e donazioni (artt. 87–138), the imposta di bollo
(artt. 139–166) and special provisions (artt. 167–205).

The tariffs (allegati) are not part of the article text: the class an act
falls in under a tariff is an input (`ParteTariffa`), and so are tariff
rates.
-/
namespace LeanLeggi.Codice.Registro
open LeanLeggi.Codice

/-- A rate as a fraction (num, den), e.g. `(3, 100)` = 3 %. -/
abbrev Aliquota := Int × Int

/-- Apply a rate to a base. -/
def applica (base : Euro) (a : Aliquota) : Euro := base * a.1 / a.2

/-- Deadline check: an act done on day `fatto` is in time when it is within
`giorni` days from the start day `dal`. -/
def entro (dal : Giorno) (giorni : Nat) (fatto : Giorno) : Bool :=
  decide (fatto ≤ dal + giorni)

/-- The form of an act, as the TU distinguishes them. -/
inductive FormaAtto
  | attoPubblico
  | scritturaPrivataAutenticata
  | scritturaPrivataNonAutenticata
  | contrattoVerbale
  /-- sentenze, decreti e altri atti degli organi giurisdizionali -/
  | attoGiurisdizionale
  /-- operations of foreign companies and entities (art. 4) -/
  | operazioneSocietaEstera
  /-- the denuncia of artt. 16, 21 (which «assume qualita' di atto», art. 16 c. 3) -/
  | denuncia
  deriving DecidableEq, Repr

/-- Where the tariff (allegato 1) places an act. -/
inductive ParteTariffa
  /-- parte I: registration within a fixed term -/
  | parteI
  /-- parte II: registration in case of use -/
  | parteII
  /-- tabella: no obligation to register, not even in case of use -/
  | tabella
  /-- not indicated in the tariff -/
  | nessuna
  deriving DecidableEq, Repr

/-- How the tax is measured. -/
inductive Misura
  | fissa (importo : Euro)
  | proporzionale (aliquota : Aliquota)
  | nonDovuta
  deriving DecidableEq, Repr

/-- Amount for a measure on a given base. -/
def importoMisura (base : Euro) : Misura → Euro
  | .fissa i => i
  | .proporzionale a => applica base a
  | .nonDovuta => 0

/-- Kind of registration obligation. -/
inductive Obbligo
  | termineFisso
  | casoDUso
  | nessuno
  deriving DecidableEq, Repr

end LeanLeggi.Codice.Registro
