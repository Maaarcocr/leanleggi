import LeanLeggi.Codice.Base
/-!
# Shared vocabulary for TU imposte sui redditi, artt. 11–80

Helpers used across `Art011_018` … `Art076_080`.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteA
set_option linter.constructorNameAsVariable false
open LeanLeggi.Codice

/-- A fraction `(num, den)`. -/
abbrev Quota := Int × Int

/-- `x × num / den`, zero when the denominator is zero. -/
def applicaQuota (x : Euro) (q : Quota) : Euro := if q.2 = 0 then 0 else x * q.1 / q.2

/-- Sum of a list of amounts. -/
def somma (xs : List Euro) : Euro := xs.foldl (· + ·) 0

/-- A ratio «assunto nelle prime quattro cifre decimali», in units of
1/10,000 (so `10000` = 1). Truncated. -/
def rapporto4 (num den : Int) : Int := if den = 0 then 0 else num * 10000 / den

/-- Apply a ratio expressed in 1/10,000. -/
def applica4 (importo r : Int) : Euro := importo * r / 10000

/-- Amount «rapportato al periodo» of `giorni` days out of `giorniAnno`. -/
def proRata (importo : Euro) (giorni giorniAnno : Int) : Euro :=
  if giorniAnno = 0 then 0 else importo * giorni / giorniAnno

/-- Amount «rapportato a mese»: `mesi` months out of 12. -/
def proRataMesi (importo : Euro) (mesi : Int) : Euro := importo * mesi / 12

/-- Means of payment. `tracciabile` = «versamento bancario o postale ovvero
… altri sistemi di pagamento previsti dall'articolo 14 del testo unico in
materia di versamenti e di riscossione». -/
inductive MezzoPagamento
  | contanti
  | bancarioPostale
  | altroSistemaArt14Versamenti
  deriving DecidableEq, Repr

def tracciabile : MezzoPagamento → Bool
  | .contanti => false
  | _ => true

/-- Letters of art. 52 c. 1 (redditi assimilati a lavoro dipendente). -/
inductive Lettera52
  | a | b | c | d | e | f | g | h | i | l | m | n | o | p
  deriving DecidableEq, Repr

/-- Source of an employment-type income (artt. 51–52). -/
inductive FonteLavoro
  /-- art. 51 c. 1 -/
  | dipendente
  /-- art. 51 c. 2 a): pensioni -/
  | pensione
  /-- art. 51 c. 2 b): somme art. 429 c.p.c. -/
  | somme429cpc
  /-- art. 52 c. 1, with the letter -/
  | assimilato (l : Lettera52)
  deriving DecidableEq, Repr

/-- Letters of art. 76 c. 1 (redditi diversi). -/
inductive Lettera76
  | a | b | c | d | e | f | g | h | i | l | m | n | o | p | q | r | s | t | u | v
  deriving DecidableEq, Repr

/-- The three IRPEF brackets of art. 11 c. 1 applied to a taxable amount;
used also by artt. 21 and 23 (aliquota for separate taxation). -/
def scaglioniIrpef (base : Euro) : Euro :=
  let b := max 0 base
  if b ≤ 2800000 then pct b 23 100
  else if b ≤ 5000000 then pct 2800000 23 100 + pct (b - 2800000) 33 100
  else pct 2800000 23 100 + pct 2200000 33 100 + pct (b - 5000000) 43 100

/-- Average rate, in 1/10,000, of the brackets on a given amount (0 for
non-positive amounts). -/
def aliquotaMedia4 (base : Euro) : Int :=
  if base ≤ 0 then 0 else rapporto4 (scaglioniIrpef base) base

end LeanLeggi.Codice.ImposteRedditi.ParteA
