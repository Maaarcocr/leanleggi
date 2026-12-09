import LeanLeggi.Codice.TributiMinori.Art001_023
/-!
# TU tributi erariali minori, allegato 1: tariffe dell'imposta sulle assicurazioni

Allegato 1 holds tabella A («Tariffa generale per le assicurazioni soggette
all'imposta in misura ordinaria», ex tariffa allegato A L. 1216/1961), the
tariff of tabella B (reduced rates) and tabella C (exemptions).

**Source gap.** In the Normattiva text the tables are «Parte di provvedimento
in formato grafico»: the only content in text form is what the amending acts
quote:
* L. 199/2025 art. 1 c. 61 b): the new art. 19 of tabella A, with its rate;
* D.Lgs. 141/2026 art. 5 c. 1 t)–v): wording changes to arts. 7 and 22 of
  tabella A, arts. 1 and 3 of tabella B, arts. 4, 10 (repealed) and 11-bis
  (renumbered 12) of tabella C.
Everything else of the three tables is an input (`AliquoteTabelle`), as in
the article files; the items below encode what the text gives.

Wired to: art. 1 (`regimeArt1`, see `regimeArt1Allegato1`), art. 1 c. 3
(`aliquotaTariffa`), art. 1 c. 4 (`esenteTabellaC`).
-/
namespace LeanLeggi.Codice.TributiMinori.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.TributiMinori

/-- An item of a tariff: article number and, where needed, a lettera. -/
structure VoceTariffa where
  articolo : Nat
  lettera : Option String := none
  deriving DecidableEq, Repr

/-- The graphical content of the three tables, as an input: rate of each
article of tabella A and of tabella B, membership of tabella C. -/
structure AliquoteTabelle where
  tabellaA : VoceTariffa → Option PuntiBase
  tabellaB : VoceTariffa → Option PuntiBase
  tabellaC : VoceTariffa → Bool

/-! ## Tabella A -/

/-- @fonte tu_tributi_minori all.1 A.19
«Assicurazioni dei rischi (compresi quelli di cui agli artt. 4, 5, 6, 7, 15,
17 e 24) inerenti al veicolo o al natante o ai danni causati dalla loro
circolazione, anche nel caso in cui non siano assicurati con lo stesso
contratto dell'assicurazione obbligatoria della responsabilita' civile» —
«12,50» (per cento), for contracts «stipulati o rinnovati a decorrere dal 1°
gennaio 2026» (L. 199/2025 art. 1 c. 64). Under the testo unico (in force
from 1 January 2027, art. 100) the new text always applies. -/
def aliquotaA19 : PuntiBase := 1250

/-- @fonte tu_tributi_minori all.1 A
@parziale «Parte di provvedimento in formato grafico»: the other articles of
the general tariff (and their rates) are not in the source text and are
taken from the input; only art. 19 is supplied. -/
def aliquotaTabellaA (t : AliquoteTabelle) (v : VoceTariffa) : Option PuntiBase :=
  if v.articolo == 19 then some aliquotaA19 else t.tabellaA v

/-- @fonte tu_tributi_minori all.1 A.7
@parziale only the wording quoted by D.Lgs. 141/2026 is in text: art. 7
refers to the risks «dalla tariffa di cui alla tabella B e dalla tabella C»;
its object and rate are graphical. Recorded: the tables it refers to. -/
def rinvioA7 : List String := ["tabella B", "tabella C"]

/-- @fonte tu_tributi_minori all.1 A.22
@parziale only the wording «nella tariffa di cui alla tabella B e nella
tabella C» is in text; object and rate are graphical. -/
def rinvioA22 : List String := ["tabella B", "tabella C"]

/-! ## Tabella B -/

/-- @fonte tu_tributi_minori all.1 B.1
«Un quarto dell'imposta stabilita dall'art. 1 lettera a) della tariffa di
cui alla tabella A»: the tax is a quarter of the tabella A art. 1 a) tax on
the same premium. @parziale the insurances the item covers are graphical. -/
def impostaB1 (imponibile : Euro) (aliqA1a : PuntiBase) : Euro :=
  applicaPB imponibile aliqA1a / 4

/-- @fonte tu_tributi_minori all.1 B.3
«Assicurazioni contro i danni previsti dall'articolo 7 lettera a) della
tariffa di cui alla tabella A» — «Un quinto dell'imposta stabilita dall'art.
7 lettera a) della tariffa di cui alla tabella A». @parziale any further
condition of the item is graphical; the A.7 a) rate is an input. -/
def impostaB3 (imponibile : Euro) (aliqA7a : PuntiBase) : Euro :=
  applicaPB imponibile aliqA7a / 5

/-- @fonte tu_tributi_minori all.1 B
@parziale «Parte di provvedimento in formato grafico»: the reduced tariff is
an input, save B.1 and B.3 (see `impostaB1`, `impostaB3`). -/
def aliquotaTabellaB (t : AliquoteTabelle) (v : VoceTariffa) : Option PuntiBase := t.tabellaB v

/-! ## Tabella C -/

/-- @fonte tu_tributi_minori all.1 C.4
@parziale only the laws named are in text: art. 4 covers insurances «della
legge 22 dicembre 1953, numero 955 e della legge 5 luglio 1961, n. 635»
(the second added by D.Lgs. 141/2026). -/
def leggiC4 : List String := ["L. 22 dicembre 1953, n. 955", "L. 5 luglio 1961, n. 635"]

/-- @fonte tu_tributi_minori all.1 C.12
@parziale the item formerly numbered «11-bis», renumbered «12» by D.Lgs.
141/2026; its content is graphical. Recorded: the renumbering. -/
def numerazioneC12 : String × String := ("11-bis", "12")

/-- @fonte tu_tributi_minori all.1 C
@parziale «Parte di provvedimento in formato grafico»: membership of
tabella C is an input; art. 10 is repealed (D.Lgs. 141/2026). -/
def inTabellaC (t : AliquoteTabelle) (v : VoceTariffa) : Bool :=
  v.articolo != 10 && t.tabellaC v

/-!
@nonnormativo tu_tributi_minori all.1 C.10 repealed by D.Lgs. 141/2026 art. 5 c. 1 v) n. 2
-/

/-! ## Wiring -/

/-- Which item of each table a contract falls in, if any (an input: the
tables are graphical). -/
structure VociContratto where
  voceA : Option VoceTariffa := none
  voceB : Option VoceTariffa := none
  voceC : Option VoceTariffa := none
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 1 3
@fonte tu_tributi_minori 1 4
Art. 1 with allegato 1 supplied: the rates of tabella A (art. 19 from the
text) and B and the membership of tabella C fill the fields `aliqA`, `aliqB`
and `inTabellaC` of the art. 1 facts; then `regimeArt1` applies.
@parziale the graphical parts of the tables are an input. -/
def regimeArt1Allegato1 (t : AliquoteTabelle) (a : Assicurazione) (f : FattiRegimeArt1)
    (v : VociContratto) : RegimeArt1 :=
  regimeArt1 a { f with
    aliqA := ((v.voceA.bind (aliquotaTabellaA t))).getD 0
    aliqB := v.voceB.bind (aliquotaTabellaB t)
    inTabellaC := f.inTabellaC || (v.voceC.map (inTabellaC t)).getD false }

/-- Tables with no graphical content (everything unknown is absent). -/
def tabelleVuote : AliquoteTabelle := ⟨fun _ => none, fun _ => none, fun _ => false⟩

/-- A car insured in Italy under art. 19 of tabella A pays 12,5 %. -/
theorem auto_A19 :
    regimeArt1Allegato1 tabelleVuote { ramo := .veicoliNaviAeromobili, immatricolatoInItalia := true } {}
      { voceA := some ⟨19, none⟩ } = .soggetta 1250 := by decide

/-- Tabella A art. 19 agrees with art. 2 c. 1 («nella misura del 12,5 per
cento»), for every risk of the vehicle after 1 January 2026. -/
theorem A19_coerente_art2 :
    [RischioVeicolo.rcObbligatoria, .altroRischioVeicolo, .infortunioConducente, .assistenzaStradale].all
      (fun r => aliquotaVeicoli r ⟨2027, 1, 1⟩ == some aliquotaA19) = true := by decide

/-- B.3 on a 1.000 € premium with an A.7 a) rate of 22,25 %: 222,50 / 5 = 44,50 €. -/
theorem B3_quinto : impostaB3 100000 2225 = 4450 := by decide

end LeanLeggi.Codice.TributiMinori.Allegati
