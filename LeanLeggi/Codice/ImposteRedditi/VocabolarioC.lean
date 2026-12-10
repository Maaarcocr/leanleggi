import LeanLeggi.Codice.Base
/-!
# Shared vocabulary for TU imposte sui redditi, artt. 191–280

Kept in the sub-namespace `VocC` so that it cannot clash with the vocabulary
of the other files of this act. Each article file of this range opens it and
puts its own declarations in a sub-namespace `A<num>` for the same reason.
-/
namespace LeanLeggi.Codice.ImposteRedditi.VocC
open LeanLeggi.Codice

/-- A fraction (numerator, denominator). -/
abbrev Frazione := Int × Int

/-- `quota x q` = x × q.1 / q.2 (truncated). -/
def quota (x : Euro) (q : Frazione) : Euro := if q.2 = 0 then 0 else x * q.1 / q.2

/-- Sum of a list of amounts. -/
def somma (xs : List Euro) : Euro := xs.foldl (· + ·) 0

/-- `a ≥ n/d` on fractions with positive denominators. -/
def almeno (a : Frazione) (n d : Int) : Bool := a.1 * d ≥ n * a.2

/-- `a > n/d` on fractions with positive denominators. -/
def oltre (a : Frazione) (n d : Int) : Bool := a.1 * d > n * a.2

/-- Product of a chain of shares («tenendo conto della eventuale
demoltiplicazione prodotta dalla catena partecipativa»). -/
def demoltiplica (catena : List Frazione) : Frazione :=
  catena.foldl (fun (a : Frazione) (b : Frazione) => (a.1 * b.1, a.2 * b.2)) (1, 1)

/-- Features of a foreign State that the act refers to. All are facts taken
from treaties and lists outside the act. -/
structure StatoEstero where
  /-- member of the European Union -/
  ue : Bool := false
  /-- party to the European Economic Area agreement -/
  see : Bool := false
  /-- on the list of States allowing an adequate exchange of information
  (art. 71 c. 4 c) TU versamenti e riscossione) -/
  listaScambioInfo : Bool := false
  /-- has an agreement on mutual assistance in tax recovery comparable to
  directive 2010/24/UE -/
  assistenzaRiscossione : Bool := false
  /-- has a double-taxation treaty in force with Italy -/
  convenzione : Bool := false
  deriving Repr

/-- Days counted from an arbitrary origin; months as numbers. -/
abbrev Mesi := Nat

/-- The body of rules that governs liquidation, assessment, collection,
refunds, penalties, interest and litigation of a substitute tax («si
applicano le disposizioni previste per le imposte sui redditi» or «le
ordinarie disposizioni in materia di imposte dirette»). -/
inductive Disciplina | imposteSuiRedditi | imposteDirette
  deriving DecidableEq, Repr

/-- Who applies a tax or fulfils an obligation. -/
inductive Applicante | sostitutoImposta | contribuente | intermediario | impresaAssicurazione
  deriving DecidableEq, Repr

/-- When a tax is paid, relative to the income-tax schedule. -/
inductive Termine
  | comeIRPEF                 -- «entro il termine stabilito per il versamento dell'IRPEF»
  | saldoImposteRedditi       -- «entro il termine per il versamento a saldo»
  | allaErogazione            -- withheld on payment
  deriving DecidableEq, Repr

end LeanLeggi.Codice.ImposteRedditi.VocC
