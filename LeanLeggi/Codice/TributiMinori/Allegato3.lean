import LeanLeggi.Codice.TributiMinori.Art038_050
/-!
# TU tributi erariali minori, allegato 3: imposta sulle transazioni finanziarie su derivati

(ex tabella 3 allegata all'art. 1 c. 492 L. 228/2012.) «Tabella: imposta
sulle transazioni finanziarie per strumenti finanziari (valori in euro per
ciascuna controparte)».

**Source gap.** The table itself is «Parte di provvedimento in formato
grafico» in the Normattiva text: its amounts are an input. What the text
gives is the unit: euro, «per ciascuna controparte».

Wired to: art. 43 c. 1 (`imposta43`, see `imposta43Allegato3`).
-/
namespace LeanLeggi.Codice.TributiMinori.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.TributiMinori

/-- @fonte tu_tributi_minori all.3 tabella
«(valori in euro per ciascuna controparte)»: the amount of the table is due
by each counterparty. `tabella3` = the amount for the instrument and its
notional value (graphical in the source).
@parziale «Parte di provvedimento in formato grafico»: the amounts are an
input. -/
def importoAllegato3 (tabella3 : Euro → Euro) (valoreNozionale : Euro) : Euro :=
  tabella3 valoreNozionale

/-- @fonte tu_tributi_minori 43 1
Art. 43 c. 1 with allegato 3 supplied, for one counterparty: the table
amount, reduced to a fifth on regulated markets and MTFs.
@parziale the table is graphical; the per-lot determination is left to the
decree of art. 50. -/
def imposta43Allegato3 (tabella3 : Euro → Euro) (sottostantePrevalente42 : Bool)
    (valoreNozionale : Euro) (inMercatoRegolamentato : Bool) : Euro :=
  imposta43 sottostantePrevalente42 (importoAllegato3 tabella3 valoreNozionale) inMercatoRegolamentato

/-- Tax of a transaction: the per-counterparty amount, for both parties. -/
def imposta43Controparti (tabella3 : Euro → Euro) (sottostantePrevalente42 : Bool)
    (valoreNozionale : Euro) (inMercatoRegolamentato : Bool) : Euro × Euro :=
  let t := imposta43Allegato3 tabella3 sottostantePrevalente42 valoreNozionale inMercatoRegolamentato
  (t, t)

/-- With a table amount of 10 €, on a regulated market each counterparty pays 2 €. -/
theorem controparti_mercato :
    imposta43Controparti (fun _ => 1000) true 5000000 true = (200, 200) := by decide

end LeanLeggi.Codice.TributiMinori.Allegati
