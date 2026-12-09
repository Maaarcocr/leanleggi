import LeanLeggi.Codice.GiustiziaTributaria.Art001_012
import LeanLeggi.Codice.GiustiziaTributaria.Art013_022
import LeanLeggi.Codice.GiustiziaTributaria.Art024_044
import LeanLeggi.Codice.GiustiziaTributaria.Art045_059
import LeanLeggi.Codice.GiustiziaTributaria.Art060_074
import LeanLeggi.Codice.GiustiziaTributaria.Art075_095
import LeanLeggi.Codice.GiustiziaTributaria.Art096_102
import LeanLeggi.Codice.GiustiziaTributaria.Art103_118
import LeanLeggi.Codice.GiustiziaTributaria.Art119_131
import LeanLeggi.Codice.GiustiziaTributaria.TabelleAB
import LeanLeggi.Codice.GiustiziaTributaria.TabelleCD
/-!
# TU giustizia tributaria (D.Lgs. 175/2024): links inside the act

Encodings of the TU giustizia tributaria that take the result of another
article of the same act as a parameter (`casoArt129c3`, `casoArt61c3`,
`casoArt49`, `compensiArt19`, `provvedimentoArt75`, `casoRiunioneArt77c1`,
the number of sections, the tabella D salary …) get here a *wired* variant
computing that input from the encoding of the article cited. Each carries
the `@fonte` tags of the declaration it wires and a `@collega` line; a
theorem states it is the original applied to the target's result.

The last sections prove the interactions met while wiring.
-/
namespace LeanLeggi.Codice.GiustiziaTributaria.Collegamenti
open LeanLeggi.Codice LeanLeggi.Codice.GiustiziaTributaria
open LeanLeggi.Codice.GiustiziaTributaria.Allegati

/-! ## Art. 129 c. 3 → artt. 61 c. 3, 63 cc. 2 and 4, 69 c. 2 -/

/-- Facts deciding whether paper is allowed (art. 129 c. 3) and whether the
art. 61 c. 2 situation (no usable PEC) arises. -/
structure FattiTelematica where
  /-- art. 61 c. 2: PEC indicated in the act -/
  pecIndicata : Bool
  /-- art. 61 c. 2: PEC found in public lists -/
  pecInPubbliciElenchi : Bool
  /-- art. 61 c. 2: outcome of the PEC delivery -/
  esitoPEC : EsitoPEC
  /-- art. 129 c. 3: an exceptional case foreseen by the technical rules -/
  casoNormeTecniche : Bool
  /-- art. 129 c. 3: the technical rules have identified the exceptional cases -/
  normeTecnicheIndividuate : Bool
  /-- art. 129 c. 3: express authorisation of the court or section president -/
  autorizzazionePresidente : Bool

/-- @fonte tu_giustizia_trib 61 3
@collega tu_giustizia_trib 61 2
@collega tu_giustizia_trib 129 3
Online filing is mandatory save «nelle ipotesi di cui al comma 2 e
all'articolo 129 comma 3»: the c. 2 case is a communication that must go by
deposit in the secretariat (`modalitaComunicazione`), the art. 129 c. 3 case
is `modalitaCartaceaAmmessa`. -/
def depositoTelematicoObbligatorioC (f : FattiTelematica) : Bool :=
  depositoTelematicoObbligatorio
    (modalitaComunicazione f.pecIndicata f.pecInPubbliciElenchi f.esitoPEC == .depositoInSegreteria)
    (modalitaCartaceaAmmessa f.casoNormeTecniche f.normeTecnicheIndividuate f.autorizzazionePresidente)

/-- @fonte tu_giustizia_trib 60 2
@fonte tu_giustizia_trib 60 3
@fonte tu_giustizia_trib 60 4
@collega tu_giustizia_trib 61 3
«nelle ipotesi previste dall'articolo 61 comma 3»: the cases in which art.
61 c. 3 lifts the online-only rule. -/
def notificazioneValidaC (m : Mezzo) (f : FattiTelematica) (notificantePubblico plicoAnonimo : Bool) : Bool :=
  notificazioneValida m (!depositoTelematicoObbligatorioC f) notificantePubblico plicoAnonimo

/-- @fonte tu_giustizia_trib 66 1
@collega tu_giustizia_trib 61 3 -/
def ricorsoPropostoTelematicoC (m : Mezzo) (f : FattiTelematica) : Bool :=
  ricorsoPropostoTelematico m (!depositoTelematicoObbligatorioC f)

/-- @fonte tu_giustizia_trib 69 2
@collega tu_giustizia_trib 129 3 -/
def copieControdeduzioniC (f : FattiTelematica) (parti : Nat) : Nat :=
  copieControdeduzioni (modalitaCartaceaAmmessa f.casoNormeTecniche f.normeTecnicheIndividuate
    f.autorizzazionePresidente) parti

/-- @fonte tu_giustizia_trib 63 2
@collega tu_giustizia_trib 129 3
«Salvo i casi eccezionali previsti dalle norme tecniche di cui all'articolo
129, comma 3»: only the first branch of art. 129 c. 3 (cases identified by
the technical rules), not the presidential authorisation. -/
def firmaDigitaleRichiestaC (f : FattiTelematica) : Bool :=
  firmaDigitaleRichiesta (f.normeTecnicheIndividuate && f.casoNormeTecniche)

/-- @fonte tu_giustizia_trib 63 4
@collega tu_giustizia_trib 63 2 -/
def provvedimentoNulloC (firmatoDigitalmente : Bool) (f : FattiTelematica) : Bool :=
  provvedimentoNullo firmatoDigitalmente (!firmaDigitaleRichiestaC f)

theorem depositoTelematicoObbligatorioC_eq (f : FattiTelematica) :
    depositoTelematicoObbligatorioC f = depositoTelematicoObbligatorio
      (modalitaComunicazione f.pecIndicata f.pecInPubbliciElenchi f.esitoPEC == .depositoInSegreteria)
      (modalitaCartaceaAmmessa f.casoNormeTecniche f.normeTecnicheIndividuate f.autorizzazionePresidente) := rfl
theorem notificazioneValidaC_eq (m : Mezzo) (f : FattiTelematica) (a b : Bool) :
    notificazioneValidaC m f a b = notificazioneValida m (!depositoTelematicoObbligatorioC f) a b := rfl
theorem ricorsoPropostoTelematicoC_eq (m : Mezzo) (f : FattiTelematica) :
    ricorsoPropostoTelematicoC m f = ricorsoPropostoTelematico m (!depositoTelematicoObbligatorioC f) := rfl
theorem copieControdeduzioniC_eq (f : FattiTelematica) (n : Nat) :
    copieControdeduzioniC f n = copieControdeduzioni
      (modalitaCartaceaAmmessa f.casoNormeTecniche f.normeTecnicheIndividuate f.autorizzazionePresidente) n := rfl

/-- Before the technical rules identify the exceptional cases, with the
president's authorisation. -/
def autorizzatoPrimaDelleNorme : FattiTelematica :=
  ⟨true, true, .consegnato, false, false, true⟩

/-- **Art. 129 c. 3 vs art. 63 cc. 2 and 4: paper allowed, digital signature
still required.** Art. 129 c. 3: «Nei casi eccezionali previsti dalle norme
tecniche … e, fino al momento della loro individuazione, previa
autorizzazione espressa del Presidente … la notificazione, il deposito … e i
provvedimenti giurisdizionali … possono essere effettuate con modalita'
cartacea». Art. 63 c. 2: «Salvo i casi eccezionali previsti dalle norme
tecniche di cui all'articolo 129, comma 3, tutti gli atti e i provvedimenti
… sono sottoscritti con firma digitale»; c. 4: lack of digital signature of a
judicial measure «determina la loro nullita'». Under the presidential
authorisation (the second branch of art. 129 c. 3) a paper filing and paper
copies are allowed (artt. 61 c. 3, 69 c. 2), yet the act must still be
digitally signed, and a measure signed by hand is null. -/
theorem cartaceo_ma_firma_digitale :
    depositoTelematicoObbligatorioC autorizzatoPrimaDelleNorme = false ∧
    copieControdeduzioniC autorizzatoPrimaDelleNorme 3 = 3 ∧
    firmaDigitaleRichiestaC autorizzatoPrimaDelleNorme = true ∧
    provvedimentoNulloC false autorizzatoPrimaDelleNorme = true := by decide

/-- Missing PEC (art. 61 c. 2) also opens service by post (art. 60 c. 3). -/
theorem senza_pec_posta :
    notificazioneValidaC .plicoSenzaBustaAR ⟨false, false, .altroErrore, false, true, false⟩ false true = true ∧
    notificazioneValidaC .plicoSenzaBustaAR ⟨true, true, .consegnato, false, true, false⟩ false true = false := by
  decide

/-! ## Art. 2 c. 3 (recruitment) ← artt. 5–9 -/

/-- @fonte tu_giustizia_trib 2 3
@collega tu_giustizia_trib 6 1
@collega tu_giustizia_trib 5 5
@collega tu_giustizia_trib 9 1
Recruitment «secondo le modalita' previste dagli articoli da 5 a 8»: the
candidate is admitted, idoneo and within the posts
(`reclutabileMagistratoTributario`). -/
def reclutamentoValidoC (r : RequisitiConcorso) (p : Punteggi) (posizione postiConcorso : Nat) : Bool :=
  reclutamentoValido (reclutabileMagistratoTributario r p posizione postiConcorso)

theorem reclutamentoValidoC_eq (r : RequisitiConcorso) (p : Punteggi) (a b : Nat) :
    reclutamentoValidoC r p a b = reclutamentoValido (reclutabileMagistratoTributario r p a b) := rfl

/-! ## Art. 12 c. 2 ← art. 49; art. 128 c. 11 against both -/

/-- @fonte tu_giustizia_trib 12 2
@collega tu_giustizia_trib 49 1
@collega tu_giustizia_trib 49 2
«assegnano il ricorso al giudice monocratico nei casi previsti dall'articolo
49»: computed by `monocratico` on the contested act. -/
def composizioneAssegnataC (g : Grado) (a : AttoImpugnato) : Composizione :=
  composizioneAssegnata g (monocratico a)

theorem composizioneAssegnataC_eq (g : Grado) (a : AttoImpugnato) :
    composizioneAssegnataC g a = composizioneAssegnata g (monocratico a) := rfl

theorem composizione_esempi :
    composizioneAssegnataC .primo { tributo := 900000 } = .monocratica ∧
    composizioneAssegnataC .primo { tributo := 900000, impostaVirtuale := 200000 } = .collegiale ∧
    composizioneAssegnataC .secondo { tributo := 900000 } = .collegiale := by decide

/-- **Art. 128 c. 11 vs artt. 12 c. 2 and 49 c. 1: a single judge the
organisation of the courts does not provide.** Art. 128 c. 11: «Per il
pagamento di somme dell'importo fino a 20.000 euro e comunque per il
pagamento delle spese di giudizio, il ricorso e' deciso dalla corte in
composizione monocratica.» Art. 128 c. 1: the ottemperanza goes to the first
degree court if it issued the judgment, «e in ogni altro caso» to the second
degree court. Art. 12 c. 2: only «I presidenti delle corti di giustizia
tributaria di primo grado assegnano il ricorso al giudice monocratico nei
casi previsti dall'articolo 49», and art. 49 c. 1 limits the single judge to
«controversie di valore fino a 10.000 euro». An ottemperanza of 15,000 euro
on a second degree judgment must be decided by a single judge, while the
assignment rules give only a panel; the same at first degree for 15,000
euro (above the art. 49 limit). -/
theorem ottemperanza_monocratica_senza_giudice :
    ottemperanzaMonocratica 1500000 false = true ∧
    corteOttemperanza false = .secondo ∧
    composizioneAssegnataC (corteOttemperanza false) { tributo := 1500000 } = .collegiale ∧
    composizioneAssegnataC (corteOttemperanza true) { tributo := 1500000 } = .collegiale := by decide

/-! ## Art. 78 c. 2 and art. 57 c. 2: two values of the dispute -/

/-- @fonte tu_giustizia_trib 78 2
@collega tu_giustizia_trib 57 2
«l'ammontare dei tributi accertati e delle conseguenti soprattasse e pene
pecuniarie», from the contested act as described for art. 57 (tax plus
sanctions, interest excluded). -/
def udienzaRiservataC (a : AttoImpugnato) (societaPG abusoDiritto : Bool) : UdienzaRiservata :=
  udienzaRiservata (a.tributo + a.sanzioni) societaPG abusoDiritto

theorem udienzaRiservataC_eq (a : AttoImpugnato) (b c : Bool) :
    udienzaRiservataC a b c = udienzaRiservata (a.tributo + a.sanzioni) b c := rfl

/-- **Agreement noted: art. 78 c. 2 counts the sanctions, art. 57 c. 2 does
not.** Art. 57 c. 2: «Per valore della lite si intende l'importo del tributo
al netto degli interessi e delle eventuali sanzioni»; art. 78 c. 2 reserves
hearings by «l'ammontare dei tributi accertati e delle conseguenti
soprattasse e pene pecuniarie». A 30,000 euro tax with 30,000 euro of
sanctions is a large case for the calendar (60,000 ≥ 51,645.69) but its
value of the dispute is 30,000. -/
theorem due_valori_della_lite :
    udienzaRiservataC { tributo := 3000000, sanzioni := 3000000 } false false = .grandiImporti ∧
    valoreLite { tributo := 3000000, sanzioni := 3000000 } = 3000000 := by decide

/-! ## Art. 78 c. 1 ← art. 75; art. 73 c. 1 ← art. 77 c. 1 -/

/-- @fonte tu_giustizia_trib 78 1
@collega tu_giustizia_trib 75 1
@collega tu_giustizia_trib 75 2
«salvo che non adotti i provvedimenti di cui all'articolo 75»: the president
adopts one when the preliminary examination ends otherwise than in fixing the
hearing. -/
def fissazionePossibileC (terminiScaduti inammissibilitaManifesta sosp interr estinz : Bool) : Bool :=
  fissazionePossibile terminiScaduti
    (esamePreliminare terminiScaduti inammissibilitaManifesta sosp interr estinz != .fissazione)

/-- @fonte tu_giustizia_trib 73 1
@collega tu_giustizia_trib 77 1
«al di fuori dei casi di cui all'articolo 77, comma 1»: appeals that the
section president can join (`riunibili`). -/
def stessaSezioneC (questioneDirittoIdenticaRipetitiva stessoOggetto connessi stessaSez : Bool) : Bool :=
  stessaSezione questioneDirittoIdenticaRipetitiva (riunibili stessoOggetto connessi stessaSez)

theorem fissazionePossibileC_eq (a b c d e : Bool) :
    fissazionePossibileC a b c d e = fissazionePossibile a (esamePreliminare a b c d e != .fissazione) := rfl
theorem stessaSezioneC_eq (a b c d : Bool) :
    stessaSezioneC a b c d = stessaSezione a (riunibili b c d) := rfl

theorem fissazione_esempi :
    fissazionePossibileC true false false false false = true ∧
    fissazionePossibileC true true false false false = false ∧
    stessaSezioneC true true false true = false := by decide

/-! ## Art. 97 c. 7 ← artt. 108 c. 1, 69 c. 1 -/

/-- The ordinary term for the appellee to appear (art. 108 c. 1, by renvoi to
art. 69 c. 1, «entro sessanta giorni»), read off its encoding. -/
def termineCostituzioneOrdinario : Nat := 60

theorem termineCostituzioneOrdinario_art69 (r c : Giorno) :
    costituzioneAppellatoTempestiva r c = decide (c ≤ r + (termineCostituzioneOrdinario : Int)) := rfl

/-- @fonte tu_giustizia_trib 97 7
@collega tu_giustizia_trib 108 1
@collega tu_giustizia_trib 69 1
In State-aid appeals «tutti i termini del giudizio di appello …, ad
eccezione di quello stabilito per la proposizione del ricorso, sono ridotti
alla meta'»: the appellee's 60 days become 30. -/
def costituzioneAppellatoAiutiTempestiva (ricezione costituzione : Giorno) : Bool :=
  decide (costituzione ≤ ricezione + (termineAppelloAiuti termineCostituzioneOrdinario false : Int))

theorem aiuti_trenta_giorni :
    costituzioneAppellatoAiutiTempestiva 0 30 = true ∧ costituzioneAppellatoAiutiTempestiva 0 31 = false ∧
    costituzioneAppellatoTempestiva 0 31 = true := by decide

/-! ## Pay: artt. 19, 31, 34 and tabella D -/

/-- @fonte tu_giustizia_trib 31 7
@collega tu_giustizia_trib 19 5
Non-relieved members keep the art. 19 fees, capped by art. 19 c. 5. -/
def trattamentoMassimarioC (esonerato : Bool) (fisso aggiuntivo massimoPresidenti : Euro) : Euro :=
  trattamentoMassimario esonerato (compensiAnnuiSpettanti fisso aggiuntivo) massimoPresidenti

theorem trattamentoMassimarioC_eq (e : Bool) (f a m : Euro) :
    trattamentoMassimarioC e f a m = trattamentoMassimario e (compensiAnnuiSpettanti f a) m := rfl

/-- **Agreement: art. 34 c. 1-bis a) equals the art. 19 c. 5 cap.** «ai
componenti eletti dai giudici tributari in misura pari all'importo previsto
all'articolo 19, comma 5» (that is, «euro 72.000 lordi annui»). -/
theorem cpgt_giudici_tetto_art19 (s : Euro) :
    trattamentoCPGT s .elettoDaiGiudici = compensiAnnuiSpettanti 7200000 0 := rfl

/-- @fonte tu_giustizia_trib 3 4
@collega tu_giustizia_trib 1 4
@collega tu_giustizia_trib tab.A I
«con oltre quindici sezioni»: the number of sections of a first degree court
from tabella A. -/
def puoDelegareC (c : CortePrimo) (attribuzioneGiurisdizionale : Bool) : Bool :=
  puoDelegare (sezioniPrimo c) attribuzioneGiurisdizionale

theorem puoDelegareC_eq (c : CortePrimo) (b : Bool) : puoDelegareC c b = puoDelegare (sezioniPrimo c) b := rfl
theorem roma_puo_delegare : puoDelegareC .roma false = true := by decide

/-- Number of the «qualifica» of art. 22-ter c. 7 for a step of tabella D,
counting as the table lists them (from «dopo ventotto anni dalla nomina»,
the first row, to «fino al quarto anno», the fifth). -/
def numeroQualifica : QualificaTabellaD → Nat
  | .dopo28Anni => 1
  | .dopo20Anni => 2
  | .dopo13Anni => 3
  | .dopo4Anni => 4
  | .fino4Anni => 5

/-- The opposite numbering (from the lowest step). -/
def numeroQualificaCrescente : QualificaTabellaD → Nat
  | .fino4Anni => 1
  | .dopo4Anni => 2
  | .dopo13Anni => 3
  | .dopo20Anni => 4
  | .dopo28Anni => 5

/-- @fonte tu_giustizia_trib 22-ter 7
@collega tu_giustizia_trib 20 2
@collega tu_giustizia_trib tab.D 28anni
The maintenance allowance of a suspended magistrate with `anni` years of
service, from the tabella D salary of art. 20 c. 2 and the qualifica it
corresponds to (numbered as tabella D lists them). -/
def assegnoAlimentareC (anni : Nat) (indennitaIntegrativa : Euro) : Euro :=
  assegnoAlimentare (numeroQualifica (qualificaTabellaD anni)) (stipendioArt20 anni indennitaIntegrativa)

theorem assegnoAlimentareC_eq (n : Nat) (i : Euro) :
    assegnoAlimentareC n i = assegnoAlimentare (numeroQualifica (qualificaTabellaD n)) (stipendioArt20 n i) := rfl

/-- **Art. 22-ter c. 7 with tabella D: «prima qualifica» must be the top
row.** «assegno alimentare pari ai due terzi dello stipendio … se il
magistrato sta percependo il trattamento economico riservato alla prima
qualifica; alla meta', se alla seconda e terza qualifica; a un terzo, se
alla quarta o quinta qualifica». Tabella D (art. 20 c. 2) has five steps
but does not number them. Counting from its first row («dopo ventotto
anni») the allowance grows with seniority; counting from the lowest step a
magistrate with 20 years (fourth qualifica) gets less than one with 5 years
(second): 24,704.44 against 28,964.03 euro. -/
theorem assegno_alimentare_numerazione :
    assegnoAlimentareC 2 0 < assegnoAlimentareC 5 0 ∧ assegnoAlimentareC 5 0 < assegnoAlimentareC 14 0 ∧
    assegnoAlimentareC 14 0 < assegnoAlimentareC 21 0 ∧ assegnoAlimentareC 21 0 < assegnoAlimentareC 30 0 ∧
    assegnoAlimentare (numeroQualificaCrescente (qualificaTabellaD 21)) (stipendioArt20 21 0) = 2470444 ∧
    assegnoAlimentare (numeroQualificaCrescente (qualificaTabellaD 5)) (stipendioArt20 5 0) = 2896403 := by
  decide

end LeanLeggi.Codice.GiustiziaTributaria.Collegamenti
