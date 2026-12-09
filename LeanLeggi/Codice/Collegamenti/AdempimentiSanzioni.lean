import LeanLeggi.Codice.Adempimenti.CollegamentiB
import LeanLeggi.Codice.Adempimenti.Art019_031
import LeanLeggi.Codice.Adempimenti.Art032_048
import LeanLeggi.Codice.Adempimenti.Art242_252bis
import LeanLeggi.Codice.Adempimenti.Art291_294
import LeanLeggi.Codice.Adempimenti.Art339_347
import LeanLeggi.Codice.Adempimenti.Art348_363
import LeanLeggi.Codice.Sanzioni.Art014_026
import LeanLeggi.Codice.Sanzioni.Art032bis_037
import LeanLeggi.Codice.Sanzioni.Art069bis_069triciester
import LeanLeggi.Codice.Versamenti.Art089_104
/-!
# TU adempimenti → TU sanzioni

The TU adempimenti names TU sanzioni penalties and terms (artt. 18 c. 3,
20 c. 3, 22, 34 cc. 1-bis/1-ter, 36 c. 1, 69-triciessemel, 69-viciesocties)
without computing them. Here they are computed from the TU sanzioni
encoding. Wired variants end in `C`.
-/
namespace LeanLeggi.Codice.Collegamenti.AdempimentiSanzioni
open LeanLeggi.Codice
open LeanLeggi.Codice.Adempimenti

/-! ## Art. 31 c. 1 and art. 43 c. 1 ← TU sanzioni art. 34 -/

/-- @fonte tu_adempimenti 31 1
@collega tu_sanzioni 34 1-bis
Without the annotation of the inventory value «l'ufficio irroga la sanzione
nella misura di cui all'articolo 34, comma 1-bis»: the range is computed. -/
def sanzioneEsitoArt31 : EsitoArt31 → Option Sanzioni.Forbice
  | .art254c3ESanzione => Sanzioni.omessaAnnotazioneRimanenze false
  | _ => none

/-- The art. 31 outcome with its sanction. -/
def esitoArt31C (soggetto30ab enteCommercialePrincipale nonResidentePF : Bool) (ricavi : Euro)
    (annotazione : Option Data) (termineDPR126 : Data) : EsitoArt31 × Option Sanzioni.Forbice :=
  let e := esitoArt31 soggetto30ab enteCommercialePrincipale nonResidentePF ricavi annotazione termineDPR126
  (e, sanzioneEsitoArt31 e)

theorem esitoArt31C_eq (a b c : Bool) (r : Euro) (n : Option Data) (t : Data) :
    (esitoArt31C a b c r n t).2 = sanzioneEsitoArt31 (esitoArt31 a b c r n t) := rfl

/-- An exempt non-commercial entity that never annotates: 1,000–8,000 euro. -/
example : (esitoArt31C true false false 5000000 none ⟨2027, 3, 31⟩).2 = some (Sanzioni.Forbice.euri 1000 8000) := by
  decide

/-- @fonte tu_adempimenti 43 1
@collega tu_sanzioni 34 1-ter
The prospetto not drawn up in time: income under art. 254 c. 2 «fermo quanto
previsto dall'articolo 34, comma 1-ter»: the penalty range is computed. -/
def determinazioneArt254c2C (prospettoRedattoInTermine : Bool) : Bool × Option Sanzioni.Forbice :=
  (determinazioneArt254c2 prospettoRedattoInTermine, Sanzioni.omessoProspettoArt43 prospettoRedattoInTermine)

theorem determinazioneArt254c2C_eq (p : Bool) :
    (determinazioneArt254c2C p).1 = determinazioneArt254c2 p := rfl

/-- The two texts agree: art. 43 c. 1 triggers art. 254 c. 2 exactly when
TU sanzioni art. 34 c. 1-ter imposes its sanction. -/
theorem art43_art34c1ter_coerenti (p : Bool) :
    determinazioneArt254c2 p = (Sanzioni.omessoProspettoArt43 p).isSome := by cases p <;> rfl

/-! ## Art. 247 c. 1 b) ← TU sanzioni artt. 18 c. 3, 20 c. 3 -/

/-- @fonte tu_adempimenti 247 1 b
@collega tu_sanzioni 18 3
@collega tu_sanzioni 20 3
Recovery acts: «si applicano le disposizioni di cui agli articoli 18, comma 3,
e 20, comma 3»: settlement of the sanction within the appeal term with one
third of the sanction (contestation, art. 18 c. 3, or immediate imposition,
art. 20 c. 3), not below one third of the minimums. `irrogazioneImmediata`
selects art. 20. -/
def definizioneSanzioniRecupero (irrogazioneImmediata : Bool) (sanzione sommaMinimiPiuGravi : Euro) : Euro :=
  if irrogazioneImmediata then Sanzioni.definizioneAgevolataArt20 sanzione sommaMinimiPiuGravi
  else Sanzioni.definizioneAgevolata sanzione sommaMinimiPiuGravi

/-- The wired rule follows the renvoi list of art. 247 c. 1 b). -/
theorem definizioneSanzioniRecupero_rinvio :
    ParteB.norme_sanzioni_applicabili = [(18, 3), (20, 3)] := rfl

/-- A 3,000-euro sanction with 6,000 euro of minimums: 2,000 euro (one third
of the minimums), whichever article applies. -/
example : definizioneSanzioniRecupero true 300000 600000 = 200000 ∧
    definizioneSanzioniRecupero false 300000 600000 = 200000 := by decide

/-! ## Art. 347 c. 3 ← TU sanzioni art. 69-viciesocties -/

/-- @fonte tu_adempimenti 347 3
@collega tu_sanzioni 69-viciesocties 1
After adhesion for indirect taxes, «resta ferma la disciplina di cui
all'articolo 69-viciesocties»: one third of the legal minimum. -/
def sanzioneAdesioneIndirettaC (minimo : Euro) : Euro := Sanzioni.sanzioneAdesioneIndirette minimo

theorem sanzioneAdesioneIndirettaC_rinvio :
    ParteB.regolaSanzioniAdesioneIndiretta = "art. 69-viciesocties TU sanzioni" := rfl

example : sanzioneAdesioneIndirettaC 90000 = 30000 := by decide

/-! ## Art. 294 ← TU sanzioni artt. 22 and 69-triciessemel -/

/-- Length in years of the TU sanzioni art. 22 c. 1 term, read off its
encoding (violation in year 0, no special term). -/
def anniArt22 : Nat := (Sanzioni.termineDecadenza 0 none).anno

theorem anniArt22_valore : anniArt22 = 5 := by decide

/-- @fonte tu_adempimenti 294 4
@collega tu_sanzioni 22 1
@collega tu_adempimenti 294 2
«Per le violazioni di cui all'articolo 58, commi 1 e 2, riferite agli
investimenti e alle attivita' … di cui al comma 2, i termini di cui
all'articolo 22 … sono raddoppiati»: the art. 22 term is read off its
encoding and doubled when the violation concerns c. 2 assets
(`attivitaComma2`: held in a black-list State and not declared under art.
58). Unlike art. 294 c. 3, c. 4 does not hinge on the presumption: proof to
the contrary rebuts the presumed income, not the doubling of the sanction
term. Returns the deadline for the sanction act.

Fixed (review): the docstring claimed the presumption was computed, while it
was a bare input, and the doubling was keyed to the presumption (lost on
proof to the contrary) instead of to the c. 2 assets; see
`termineSanzioneParadisiFattiC` for the computed flag. -/
def termineSanzioneParadisiC (annoViolazione : Nat) (attivitaComma2 : Bool) : Sanzioni.Data :=
  Sanzioni.termineDecadenza annoViolazione
    (some (Sanzioni.Data.fineAnno (annoViolazione + ParteB.terminiRaddoppiati anniArt22 attivitaComma2)))

theorem termineSanzioneParadisiC_eq (a : Nat) (p : Bool) :
    termineSanzioneParadisiC a p = Sanzioni.termineDecadenza a
      (some (Sanzioni.Data.fineAnno (a + ParteB.terminiRaddoppiati anniArt22 p))) := rfl

/-- @fonte tu_adempimenti 294 4
@collega tu_adempimenti 294 2
@collega tu_adempimenti 58 1
@collega tu_sanzioni 22 1
The c. 4 term with the c. 2 assets computed: held in a black-list State and
not declared although art. 58 (with the art. 60 exemptions) required it. -/
def termineSanzioneParadisiFattiC (annoViolazione : Nat) (statoBlackList : Bool) (a : AttivitaEstera)
    (lavoroEstero residenzaDaAccordi inPeriodo frontaliere nelPaeseDiLavoro dichiarata : Bool) : Sanzioni.Data :=
  termineSanzioneParadisiC annoViolazione
    (statoBlackList && CollegamentiB.violazioneArt58 a lavoroEstero residenzaDaAccordi inPeriodo frontaliere
      nelPaeseDiLavoro dichiarata)

/-- The doubled term survives the proof to the contrary that defeats the
presumption of c. 2. -/
theorem termineSanzioneParadisi_senza_presunzione (anno : Nat) (a : AttivitaEstera) (p q r s t : Bool)
    (h : CollegamentiB.violazioneArt58 a p q r s t false = true) :
    CollegamentiB.presuntoRedditoSottrattoC true a p q r s t false true = false ∧
    termineSanzioneParadisiFattiC anno true a p q r s t false = termineSanzioneParadisiC anno true := by
  constructor
  · simp [CollegamentiB.presuntoRedditoSottrattoC, ParteB.presuntoRedditoSottratto, presunzione]
  · simp [termineSanzioneParadisiFattiC, h]

example : termineSanzioneParadisiC 2026 true = ⟨2036, 12, 31⟩ ∧
    termineSanzioneParadisiC 2026 false = Sanzioni.termineDecadenza 2026 none := by decide

/-- @fonte tu_adempimenti 294 2
@collega tu_sanzioni 69-triciessemel 1
«In tale caso, la sanzione e' applicata nella misura di cui all'articolo
69-triciessemel, comma 1»: the art. 27 range is doubled when the presumption
of c. 2 holds; the presumption is computed by `CollegamentiB`. -/
def sanzionePresunzioneParadisiC (base : Sanzioni.Forbice) (statoBlackList : Bool) (a : AttivitaEstera)
    (lavoroEstero residenzaDaAccordi inPeriodo frontaliere nelPaeseDiLavoro dichiarata provaContraria : Bool) :
    Sanzioni.Forbice :=
  Sanzioni.raddoppioParadisi base
    (CollegamentiB.presuntoRedditoSottrattoC statoBlackList a lavoroEstero residenzaDaAccordi inPeriodo frontaliere
      nelPaeseDiLavoro dichiarata provaContraria)

theorem sanzionePresunzioneParadisiC_eq (f : Sanzioni.Forbice) (s : Bool) (a : AttivitaEstera)
    (p q r t u d c : Bool) :
    sanzionePresunzioneParadisiC f s a p q r t u d c =
      Sanzioni.raddoppioParadisi f (CollegamentiB.presuntoRedditoSottrattoC s a p q r t u d c) := rfl

/-! ## Art. 344 c. 1 c) ← TU sanzioni art. 36 c. 1 -/

/-- @fonte tu_adempimenti 344 1 c
@collega tu_sanzioni 36 1 a
c) «versi contestualmente l'importo pari alla misura minima della sanzione
stabilita dall'articolo 36, comma 1» (250 euro), without set-off. -/
def sanzioneMinimaVersataC (versato : Euro) (compensazione : Bool) : Bool :=
  decide (versato ≥ Sanzioni.omessaComunicazione.min) && !compensazione

/-- @fonte tu_adempimenti 344 1 a
@fonte tu_adempimenti 344 1 b
@fonte tu_adempimenti 344 1 c
@collega tu_sanzioni 36 1 a
The remissione in bonis with lett. c) computed from the art. 36 c. 1
minimum. -/
def remissioneInBonisC (constatata requisiti : Bool) (adempimento termine : ParteB.Data)
    (versato : Euro) (compensazione : Bool) : Bool :=
  ParteB.remissioneInBonis
    { violazioneConstatataOAccessiNoti := constatata, requisitiSostanziali := requisiti,
      adempimento := adempimento, terminePrimaDichiarazioneUtile := termine,
      sanzioneMinimaVersataSenzaCompensazione := sanzioneMinimaVersataC versato compensazione }

theorem remissioneInBonisC_eq (c r : Bool) (a t : ParteB.Data) (v : Euro) (k : Bool) :
    remissioneInBonisC c r a t v k = ParteB.remissioneInBonis
      { violazioneConstatataOAccessiNoti := c, requisitiSostanziali := r, adempimento := a,
        terminePrimaDichiarazioneUtile := t,
        sanzioneMinimaVersataSenzaCompensazione := sanzioneMinimaVersataC v k } := rfl

example : remissioneInBonisC false true ⟨2027, 9, 1⟩ ⟨2027, 10, 31⟩ 25000 false = true ∧
    remissioneInBonisC false true ⟨2027, 9, 1⟩ ⟨2027, 10, 31⟩ 24999 false = false := by decide

/-! ## Art. 353 and TU sanzioni art. 18 c. 3: same instalment rule -/

/-- Adhesion (TU adempimenti art. 353 c. 2: «in un massimo di otto rate
trimestrali di pari importo o in un massimo di sedici rate trimestrali se le
somme dovute superano i cinquantamila euro») and settlement of a contestation
(TU sanzioni art. 18 c. 3: «in un massimo di otto rate trimestrali di pari
importo o in un massimo di sedici rate trimestrali se le somme dovute superano
i 50.000 euro»)
give the same maximum for every amount. -/
theorem rate_adesione_eq_definizione (dovuto : Euro) :
    ParteB.maxRateAdesione dovuto false = Sanzioni.rateMassimeDefinizione dovuto := by
  simp [ParteB.maxRateAdesione, Sanzioni.rateMassimeDefinizione, Sanzioni.euro]

/-! ## Art. 292 c. 2 ← TU sanzioni artt. 38 c. 1, 69-viciesquater c. 1 a); TU versamenti art. 97 -/

/-- @fonte tu_adempimenti 292 2
@collega tu_sanzioni 69-viciesquater 1 a
@collega tu_sanzioni 38 1
@collega tu_versamenti 97 1
Amount that stops the roll entry after the art. 243 communication on a tax
declared and not paid: the tax, the art. 38 c. 1 sanction (25 %: the payment
has not been made) «nella misura di cui all'articolo 69-viciesquater, comma 1,
lettera a)» (one third), and the 4 % interest of TU versamenti art. 97 c. 1
from the day after the deadline («gli interessi sono dovuti fino all'ultimo
giorno del mese antecedente a quello dell'elaborazione della
comunicazione», `fineInteressi`). Returns (tax, sanction, interest). -/
def dovutoComunicazioneC (imposta : Euro) (scadenza fineInteressi : Giorno) : Euro × Euro × Euro :=
  (imposta, Sanzioni.riduzione292c2 (Sanzioni.sanzioneArt38c1 imposta none),
   Versamenti.interessiRitardataIscrizione imposta scadenza fineInteressi none)

theorem dovutoComunicazioneC_esempio : dovutoComunicazioneC 1000000 0 365 = (1000000, 83333, 40000) := by decide

end LeanLeggi.Codice.Collegamenti.AdempimentiSanzioni
