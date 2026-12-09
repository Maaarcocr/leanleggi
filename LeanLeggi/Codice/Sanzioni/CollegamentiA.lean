import LeanLeggi.Codice.Sanzioni.Art001_013
import LeanLeggi.Codice.Sanzioni.Art014_026
import LeanLeggi.Codice.Sanzioni.Art027_032
import LeanLeggi.Codice.Sanzioni.Art038_057
import LeanLeggi.Codice.Sanzioni.Art058_069
import LeanLeggi.Codice.Sanzioni.Art069bis_069triciester
import LeanLeggi.Codice.Sanzioni.Art070_085
import LeanLeggi.Codice.Sanzioni.Art086_102
/-!
# TU sanzioni tributarie (D.Lgs. 173/2024): links inside the act

Many encodings of the TU sanzioni take the result of another article of the
same act as a parameter (the minimum of the sanction for an omitted return,
the single sanction of art. 13, the art. 42 sanction, the art. 73
classification of credits, «fuori dei casi previsti dall'articolo 74» …).
This file adds *wired* variants that compute those inputs from the encoding
of the article cited. Every wired variant carries the `@fonte` tags of the
declaration it wires and a `@collega` line naming the target; a theorem
states that it is the original applied to the target's result. The original
signatures are untouched.

The last section proves the interactions found while wiring (agreements and
anomalies between linked provisions).
-/
namespace LeanLeggi.Codice.Sanzioni.Collegamenti
open LeanLeggi.Codice LeanLeggi.Codice.Sanzioni

/-! ## Art. 14 c. 1 h) ← artt. 27 c. 1, 28 c. 1, 30 cc. 1 and 4 -/

/-- @fonte tu_sanzioni 14 1 h
@collega tu_sanzioni 27 1
«un decimo del minimo di quella prevista per l'omissione della presentazione
della dichiarazione» for an income-tax/IRAP return: the minimum is the
legal floor of art. 27 c. 1, «con un minimo di euro 250» (with tax due) and
«da euro 250» (no tax due), i.e. the lower end of the no-tax range. -/
def minimoOmessaDichiarazioneRedditi (obbligatoScritture : Bool) : Euro :=
  (omessaDichiarazioneRedditi 0 obbligatoScritture).min

/-- @fonte tu_sanzioni 14 1 h
@collega tu_sanzioni 28 1
Same, for the withholding agent's return (art. 28 c. 1, «con un minimo di
euro 250» / «da euro 250 a euro 2.000»). -/
def minimoOmessaDichiarazioneSostituto : Euro := (omessaDichiarazioneSostituto 0).min

/-- @fonte tu_sanzioni 14 1 h
@collega tu_sanzioni 30 1
Same, for the annual VAT return (art. 30 c. 1, «con un minimo di euro 250»:
the amount at zero tax). -/
def minimoOmessaDichiarazioneIva : Euro := omessaDichiarazioneIva 0

/-- @fonte tu_sanzioni 14 1 h
@collega tu_sanzioni 27 1
Ravvedimento of an income-tax return filed late by `giorniRitardo` days,
with the minimum taken from art. 27 c. 1. -/
def letteraHRedditi (obbligatoScritture : Bool) (giorniRitardo : Nat) : Option Euro :=
  letteraH (minimoOmessaDichiarazioneRedditi obbligatoScritture) giorniRitardo

/-- @fonte tu_sanzioni 14 1 h
@collega tu_sanzioni 28 1 -/
def letteraHSostituto (giorniRitardo : Nat) : Option Euro :=
  letteraH minimoOmessaDichiarazioneSostituto giorniRitardo

/-- @fonte tu_sanzioni 14 1 h
@collega tu_sanzioni 30 1 -/
def letteraHIva (giorniRitardo : Nat) : Option Euro :=
  letteraH minimoOmessaDichiarazioneIva giorniRitardo

theorem letteraHRedditi_eq (b : Bool) (g : Nat) :
    letteraHRedditi b g = letteraH (omessaDichiarazioneRedditi 0 b).min g := rfl
theorem letteraHSostituto_eq (g : Nat) :
    letteraHSostituto g = letteraH (omessaDichiarazioneSostituto 0).min g := rfl
theorem letteraHIva_eq (g : Nat) : letteraHIva g = letteraH (omessaDichiarazioneIva 0) g := rfl

/-- The three omitted-return sanctions (artt. 27 c. 1, 28 c. 1, 30 c. 1) and
the VAT return without debt (art. 30 c. 4, «da euro 250 a euro 2.000») share
the same minimum of 250 euro, so letter h) always gives 25 euro. -/
theorem minimi_omessa_250 :
    minimoOmessaDichiarazioneRedditi false = euro 250 ∧ minimoOmessaDichiarazioneRedditi true = euro 250 ∧
    minimoOmessaDichiarazioneSostituto = euro 250 ∧ minimoOmessaDichiarazioneIva = euro 250 ∧
    (omessaDichiarazioneSenzaDebito ⟨none, false, false⟩).min = euro 250 := by decide

theorem letteraH_25_euro :
    letteraHRedditi true 60 = some (euro 25) ∧ letteraHSostituto 90 = some (euro 25) ∧
    letteraHIva 91 = none := by decide

/-! ## Art. 13 c. 8 and art. 14 c. 5: the single sanction under ravvedimento -/

/-- @fonte tu_sanzioni 13 8
@collega tu_sanzioni 14 5
The violations grouped with `prima` for a ravvedimento: «separatamente per
ciascun tributo, per ciascun periodo d'imposta e per ciascun istituto
deflattivo», using `stessoGruppoDeflattivo`. -/
def gruppoRavvedimento (prima : Violazione) (vs : List Violazione) : List Violazione :=
  vs.filter fun v => stessoGruppoDeflattivo prima v .ravvedimento .ravvedimento

/-- @fonte tu_sanzioni 14 5
@collega tu_sanzioni 13 1
@collega tu_sanzioni 13 8
«Se la sanzione e' calcolata ai sensi dell'articolo 13, la percentuale di
riduzione e' determinata in relazione alla prima violazione»: the minimum of
the single sanction is computed by art. 13 (`forbiceSanzioneUnica`) on the
violations of the same tax and period as the first one (art. 13 c. 8). -/
def riduzioneSanzioneUnicaC (fattiPrima : FattiRavvedimento) (prima : Violazione)
    (vs : List Violazione) : Option Euro :=
  riduzioneSanzioneUnica fattiPrima (forbiceSanzioneUnica (gruppoRavvedimento prima vs)).min

theorem riduzioneSanzioneUnicaC_eq (f : FattiRavvedimento) (p : Violazione) (vs : List Violazione) :
    riduzioneSanzioneUnicaC f p vs =
      riduzioneSanzioneUnica f (forbiceSanzioneUnica (gruppoRavvedimento p vs)).min := rfl

/-- Example: two violations of the same tax and period (single sanction from
1,000 × 5/4 = 1,250 euro, within the 1,600 euro cumulative cap), and one of
another tax kept apart by art. 13 c. 8; ravvedimento within 90 days
(letter b, one ninth): 138.88 euro. -/
theorem ravvedimento_sanzione_unica :
    riduzioneSanzioneUnicaC
      { constatata := false, accessiNoti := false, tributoEntrate := true, tributoDoganeAccise := false,
        notificaLiquidazioneOAccertamento := false, soloMancatoPagamento := false,
        giorniDallaViolazione := 60, giorniDalTermineDichiarazione := none,
        entroTermineDichiarazioneAnno := true, dichiarazionePeriodica := true,
        schemaAttoComunicato := false, verbaleConstatazione := false, schemaRelativoAlVerbale := false,
        istanzaAdesione := false, adesioneAlVerbale := false, esclusaLetteraF := false }
      ⟨euro 1000, 1, 2026, false⟩
      [⟨euro 1000, 1, 2026, false⟩, ⟨euro 600, 1, 2026, false⟩, ⟨euro 5000, 2, 2026, false⟩]
      = some 13888 := by decide

/-! ## «un terzo dei minimi edittali previsti per le violazioni piu' gravi
relative a ciascun tributo» (artt. 18 cc. 3, 8; 20 c. 3; 69-viciesnovies) -/

/-- @fonte tu_sanzioni 18 3
@collega tu_sanzioni 13 1
The «minimi edittali previsti per le violazioni piu' gravi relative a
ciascun tributo», from the legal ranges of the contested violations, each
tagged with its tax: for each tax, the highest legal minimum among its
violations; summed over the taxes. -/
def sommaMinimiPiuGravi (vs : List (Nat × Forbice)) : Euro :=
  let tributi := (vs.map (·.1)).eraseDups
  tributi.foldl (fun s t => s + (vs.filter (·.1 == t)).foldl (fun m p => max m p.2.min) 0) 0

/-- @fonte tu_sanzioni 18 3
@collega tu_sanzioni 13 1
Definizione agevolata with the floor computed from the ranges. -/
def definizioneAgevolataC (sanzioneIndicata : Euro) (vs : List (Nat × Forbice)) : Euro :=
  definizioneAgevolata sanzioneIndicata (sommaMinimiPiuGravi vs)

/-- @fonte tu_sanzioni 18 8
@collega tu_sanzioni 18 3 -/
def definizioneDopoRideterminazioneC (sanzioneRideterminata : Euro) (vs : List (Nat × Forbice))
    (entroTermineRicorso : Bool) : Option Euro :=
  definizioneDopoRideterminazione sanzioneRideterminata (sommaMinimiPiuGravi vs) entroTermineRicorso

/-- @fonte tu_sanzioni 20 2
@fonte tu_sanzioni 20 3
@collega tu_sanzioni 18 3 -/
def definizioneAgevolataArt20C (sanzioneIrrogata : Euro) (vs : List (Nat × Forbice)) : Euro :=
  definizioneAgevolataArt20 sanzioneIrrogata (sommaMinimiPiuGravi vs)

/-- @fonte tu_sanzioni 69-viciesnovies 1
@collega tu_sanzioni 18 3 -/
def acquiescenzaC (sanzioneIrrogata : Euro) (vs : List (Nat × Forbice)) (rinuncia : Bool) : Euro :=
  acquiescenza sanzioneIrrogata (sommaMinimiPiuGravi vs) rinuncia

/-- @fonte tu_sanzioni 69-viciesnovies 2
@collega tu_sanzioni 69-viciesnovies 1 -/
def acquiescenzaDecadenzaAgevolazioniC (sanzioneIrrogata : Euro) (vs : List (Nat × Forbice))
    (rinuncia : Bool) : Euro :=
  acquiescenzaDecadenzaAgevolazioni sanzioneIrrogata (sommaMinimiPiuGravi vs) rinuncia

theorem definizioneAgevolataC_eq (s : Euro) (vs : List (Nat × Forbice)) :
    definizioneAgevolataC s vs = definizioneAgevolata s (sommaMinimiPiuGravi vs) := rfl
theorem definizioneDopoRideterminazioneC_eq (s : Euro) (vs : List (Nat × Forbice)) (b : Bool) :
    definizioneDopoRideterminazioneC s vs b =
      definizioneDopoRideterminazione s (sommaMinimiPiuGravi vs) b := rfl
theorem definizioneAgevolataArt20C_eq (s : Euro) (vs : List (Nat × Forbice)) :
    definizioneAgevolataArt20C s vs = definizioneAgevolataArt20 s (sommaMinimiPiuGravi vs) := rfl
theorem acquiescenzaC_eq (s : Euro) (vs : List (Nat × Forbice)) (b : Bool) :
    acquiescenzaC s vs b = acquiescenza s (sommaMinimiPiuGravi vs) b := rfl
theorem acquiescenzaDecadenzaAgevolazioniC_eq (s : Euro) (vs : List (Nat × Forbice)) (b : Bool) :
    acquiescenzaDecadenzaAgevolazioniC s vs b =
      acquiescenzaDecadenzaAgevolazioni s (sommaMinimiPiuGravi vs) b := rfl

/-- Example: income taxes (tax 1) with an unfaithful return (art. 27 c. 3, 70 %
of 1,000 euro = 700) and an omitted communication (art. 36, 250–2,000), VAT
(tax 2) with an omitted return without debt (250–2,000). Floor: one third of
700 + 250 = 316.66 euro; a sanction indicated at 900 euro is settled at
316.66, not 300. -/
theorem definizione_due_tributi :
    definizioneAgevolataC (euro 900)
      [(1, Forbice.fissa (infedeleDichiarazioneRedditi (euro 1000))), (1, Forbice.euri 250 2000),
       (2, omessaDichiarazioneSenzaDebito ⟨none, false, false⟩)] = 31666 := by decide

/-- **Art. 7 c. 4 vs artt. 18 c. 3 and 69-viciesnovies: settling costs more
than the sanction imposed.** Art. 7 c. 4: with manifest disproportion the
sanction «puo' essere ridotta fino ad un quarto della misura prevista». Art.
18 c. 3: the settlement is one third of the sanction «e comunque non
inferiore a un terzo dei minimi edittali previsti per le violazioni piu'
gravi»; art. 69-viciesnovies c. 1 has the same floor for acquiescence. On a
range of 10,000–20,000 euro reduced to 2,500, settling within the appeal term
costs 3,333.33 euro: more than paying the sanction as imposed. -/
theorem definizione_oltre_sanzione_ridotta :
    let f := Forbice.euri 10000 20000
    let ridotta := (forbiceArt7c4 f true false).min
    ridotta = euro 2500 ∧
    definizioneAgevolataC ridotta [(1, f)] = 333333 ∧
    acquiescenzaC ridotta [(1, f)] true = 333333 ∧
    definizioneAgevolataC ridotta [(1, f)] > ridotta := by decide

/-! ## Art. 43 ← art. 42 -/

/-- @fonte tu_sanzioni 43 1
@collega tu_sanzioni 42 1
The concealed-price sanction net of the art. 42 sanction «eventualmente
irrogata», computed by art. 42 on the same transfer. -/
def occultazioneCorrispettivoC (dovuta applicata accertato dichiarato maggiorImposta : Euro)
    (beniArt299c5 : Bool) : Euro :=
  occultazioneCorrispettivo dovuta applicata (insufficienteValore accertato dichiarato maggiorImposta beniArt299c5)

/-- @fonte tu_sanzioni 43 1-bis
@collega tu_sanzioni 42 1 -/
def occultazionePlusvalenzaImmobiliC (dovuta applicata accertato dichiarato maggiorImposta : Euro)
    (beniArt299c5 : Bool) : Forbice :=
  occultazionePlusvalenzaImmobili dovuta applicata
    (insufficienteValore accertato dichiarato maggiorImposta beniArt299c5)

theorem occultazioneCorrispettivoC_eq (d a acc dic m : Euro) (b : Bool) :
    occultazioneCorrispettivoC d a acc dic m b =
      occultazioneCorrispettivo d a (insufficienteValore acc dic m b) := rfl
theorem occultazionePlusvalenzaImmobiliC_eq (d a acc dic m : Euro) (b : Bool) :
    occultazionePlusvalenzaImmobiliC d a acc dic m b =
      occultazionePlusvalenzaImmobili d a (insufficienteValore acc dic m b) := rfl

/-- Declared 60,000, assessed 100,000 (beyond the quarter): art. 42 gives
70 % of the 1,200 euro higher tax = 840; art. 43 gives 120 % of 1,200 = 1,440
less 840 = 600 euro. -/
theorem occultazione_meno_art42 :
    occultazioneCorrispettivoC (euro 3000) (euro 1800) (euro 100000) (euro 60000) (euro 1200) false
      = euro 600 := by decide

/-! ## Art. 38 c. 4 ← art. 73 c. 1 l), m) -/

/-- @fonte tu_sanzioni 38 4
@collega tu_sanzioni 73 1 l
@collega tu_sanzioni 73 1 m
The classification of art. 38 c. 4 computed from the definitions of art. 73
c. 1 l) (`creditoInesistenteNumero`) and m) (`creditoNonSpettante_070_085`). -/
def classificaCreditoC (requisitiMancanti rappresentazioneFraudolenta violaModalitaOEccedenza
    fattiNonRientranti adempimentoADecadenzaMancante strumentaleC6 : Bool) : Option CreditoIrregolare :=
  let l := creditoInesistenteNumero requisitiMancanti rappresentazioneFraudolenta
  classificaCredito l.isSome (l == some 2)
    (creditoNonSpettante_070_085 violaModalitaOEccedenza fattiNonRientranti adempimentoADecadenzaMancante)
    strumentaleC6

theorem classificaCreditoC_eq (a b c d e f : Bool) :
    classificaCreditoC a b c d e f =
      classificaCredito (creditoInesistenteNumero a b).isSome (creditoInesistenteNumero a b == some 2)
        (creditoNonSpettante_070_085 c d e) f := rfl

theorem credito_fraudolento_n2 :
    classificaCreditoC true true false false false false = some .inesistenteN2 ∧
    classificaCreditoC false false true false false false = some .nonSpettante := by decide

/-- **Art. 38 c. 4 borrows definitions whose scope excludes it.** Art. 73
c. 1: «Ai fini degli articoli da 74 a 85: … l) per "crediti inesistenti" …
m) per "crediti non spettanti" …». Art. 38 c. 4: «si considerano inesistenti
ovvero non spettanti i crediti rispettivamente previsti dall'articolo 73,
comma 1, lettere l) e m)». The administrative sanction of art. 38 rests on
definitions that art. 73 itself declares valid only for the crimes of artt.
74–85; the link works only because art. 38 c. 4 imports them expressly. -/
theorem art38_fuori_ambito_art73 : ambitoDefinizioni 38 = false ∧ ambitoDefinizioni 84 = true := by decide

/-! ## Art. 12 c. 1 ← art. 4 cc. 2–3 and art. 1 c. 4 -/

/-- @fonte tu_sanzioni 12 1
@collega tu_sanzioni 4 2
@collega tu_sanzioni 4 3
The subjective element of art. 12 c. 1 («Se la violazione non e' commessa
con dolo o colpa grave») computed from the definitions of art. 4: wilful
under c. 3, gross negligence under c. 2, else simple negligence if any. -/
def elementoArt4 (intentoPregiudicare ostacolareAccertamento : Bool) (fc : FattiColpa)
    (colpa : Bool) : Elemento :=
  if dolosa intentoPregiudicare ostacolareAccertamento then .dolo
  else if colpaGrave fc then .colpaGrave
  else if colpa then .colpaLieve else .nessuno

/-- @fonte tu_sanzioni 12 1
@collega tu_sanzioni 4 2
@collega tu_sanzioni 1 4
Cap on enforcement against the author with the element from art. 4 and the
50,000 euro cap updated under art. 1 c. 4 («L'importo puo' essere adeguato
ai sensi dell'articolo 1, comma 4») by the ISTAT variation. -/
def eseguibileControAutoreC (dipendenteORappresentante incisoSulTributo vantaggioDiretto : Bool)
    (intentoPregiudicare ostacolareAccertamento : Bool) (fc : FattiColpa) (colpa : Bool)
    (sanzione : Euro) (variazioneIstat : Frazione) (definizioneAgevolata : Bool) : Euro :=
  eseguibileControAutore
    ⟨dipendenteORappresentante, incisoSulTributo, elementoArt4 intentoPregiudicare ostacolareAccertamento fc colpa,
      vantaggioDiretto⟩
    sanzione (misuraAggiornata (euro 50000) variazioneIstat) definizioneAgevolata

theorem eseguibileControAutoreC_eq (d i v ip oa : Bool) (fc : FattiColpa) (c : Bool) (s : Euro)
    (q : Frazione) (da : Bool) :
    eseguibileControAutoreC d i v ip oa fc c s q da =
      eseguibileControAutore ⟨d, i, elementoArt4 ip oa fc c, v⟩ s (misuraAggiornata (euro 50000) q) da := rfl

/-- An occasional failure to pay is never gross negligence (art. 4 c. 2,
second period), so the cap applies; with a 6 % ISTAT update it is 53,000. -/
theorem tetto_autore_occasionale :
    eseguibileControAutoreC true true false false false ⟨true, false, true, true⟩ true (euro 80000)
      (6, 100) false = euro 53000 := by decide

/-! ## Penal chapter: «fuori dei casi previsti dall'articolo …» -/

/-- @fonte tu_sanzioni 71 1
@collega tu_sanzioni 70 1
@collega tu_sanzioni 70 2
«Chiunque al di fuori dei casi previsti nell'articolo 70 …»: the art. 70
case is computed from `accordiNonPagamento` and `istigazionePubblica`. -/
def turbativaC (cagionaInterruzione promuoveEOrganizza reatoPiuGrave istigaPubblicamente : Bool) :
    Option Reclusione :=
  turbativa cagionaInterruzione
    ((accordiNonPagamento promuoveEOrganizza reatoPiuGrave).isSome || (istigazionePubblica istigaPubblicamente).isSome)

/-- @fonte tu_sanzioni 75 1
@collega tu_sanzioni 74 1
«Fuori dai casi previsti dall'articolo 74»: the art. 74 case computed from
`dichiarazioneFraudolentaFatture`. -/
def dichiarazioneFraudolentaArtificiC (fineEvasione usaFattureFalse passiviFittiziInDichiarazione : Bool)
    (passiviFittizi : Euro) (artificio : Bool) (f : FattiDichiarazione) : Option Reclusione :=
  dichiarazioneFraudolentaArtifici
    (dichiarazioneFraudolentaFatture fineEvasione usaFattureFalse passiviFittiziInDichiarazione passiviFittizi).isSome
    fineEvasione artificio f

/-- @fonte tu_sanzioni 76 1
@collega tu_sanzioni 74 1
@collega tu_sanzioni 75 1
«Fuori dei casi previsti dagli articoli 74 e 75»: both computed from their
encodings on the same facts. -/
def dichiarazioneInfedelePenaleC (fineEvasione usaFattureFalse passiviFittiziInDichiarazione : Bool)
    (passiviFittizi : Euro) (artificio : Bool) (f : FattiDichiarazione) : Option Reclusione :=
  let c74 := (dichiarazioneFraudolentaFatture fineEvasione usaFattureFalse passiviFittiziInDichiarazione
    passiviFittizi).isSome
  let c75 := (dichiarazioneFraudolentaArtificiC fineEvasione usaFattureFalse passiviFittiziInDichiarazione
    passiviFittizi artificio f).isSome
  dichiarazioneInfedelePenale (c74 || c75) fineEvasione f.impostaEvasaMax f.attiviSottratti f.attiviDichiarati

theorem turbativaC_eq (a b c d : Bool) :
    turbativaC a b c d = turbativa a ((accordiNonPagamento b c).isSome || (istigazionePubblica d).isSome) := rfl
theorem dichiarazioneFraudolentaArtificiC_eq (a b c : Bool) (p : Euro) (x : Bool) (f : FattiDichiarazione) :
    dichiarazioneFraudolentaArtificiC a b c p x f =
      dichiarazioneFraudolentaArtifici (dichiarazioneFraudolentaFatture a b c p).isSome a x f := rfl

/-- Facts used in the examples below: 120,000 euro evaded, 400,000 withheld
on 1,000,000 declared, no fictitious credits. -/
def fattiEsempio : FattiDichiarazione :=
  ⟨euro 120000, euro 400000, euro 1000000, 0, euro 500000⟩

/-- The same evasion is art. 75 with an artifice, art. 76 without, and
neither art. 75 nor art. 76 once false invoices make it art. 74. -/
theorem graduazione_74_75_76 :
    dichiarazioneFraudolentaArtificiC true false false 0 true fattiEsempio = some (Reclusione.anni 3 8) ∧
    dichiarazioneInfedelePenaleC true false false 0 true fattiEsempio = none ∧
    dichiarazioneInfedelePenaleC true false false 0 false fattiEsempio = some ⟨24, 54⟩ ∧
    dichiarazioneFraudolentaArtificiC true true true (euro 400000) true fattiEsempio = none ∧
    dichiarazioneInfedelePenaleC true true true (euro 400000) true fattiEsempio = none := by decide

theorem turbativa_assorbita : turbativaC true true false false = none ∧ turbativaC true false false false = some ⟨3, 24⟩ := by
  decide

/-! ## Art. 91 c. 2 ← the penalty of the crime; art. 89 c. 5 a) ← the thresholds -/

/-- @fonte tu_sanzioni 91 2
@collega tu_sanzioni 74 1
@collega tu_sanzioni 76 1
The «pena minima» of the crime is the lower end of the imprisonment range
computed by the article of the crime (any `Reclusione` produced by artt.
70–85). The art. 135 c.p. daily rate stays an input (outside the testi
unici). -/
def sommaMinimaRiparazioneC (pena : Reclusione) (euroPerGiorno : Euro) : Euro :=
  sommaMinimaRiparazione pena.minMesi euroPerGiorno

theorem sommaMinimaRiparazioneC_eq (r : Reclusione) (e : Euro) :
    sommaMinimaRiparazioneC r e = sommaMinimaRiparazione r.minMesi e := rfl

/-- Art. 76 (minimum two years) at 250 euro a day: 720 days, 180,000 euro. -/
theorem riparazione_art76 :
    (dichiarazioneInfedelePenaleC true false false 0 false fattiEsempio).map (sommaMinimaRiparazioneC · (euro 250))
      = some (euro 180000) := by decide

/-- Thresholds of evaded tax of the crimes of artt. 75 c. 1 a), 76 c. 1 a),
77 c. 1, as they appear in those encodings. -/
def sogliaImpostaEvasa : ArticoloReato → Option Euro
  | 75 => some (euro 30000)
  | 76 => some (euro 100000)
  | 77 => some (euro 50000)
  | _ => none

theorem sogliaImpostaEvasa_75 (f : FattiDichiarazione) :
    soglia75a f = decide (f.impostaEvasaMax > (sogliaImpostaEvasa 75).getD 0) := rfl
theorem sogliaImpostaEvasa_76 (x : Euro) : soglia76a x = decide (x > (sogliaImpostaEvasa 76).getD 0) := rfl

/-- @fonte tu_sanzioni 89 5 a
@collega tu_sanzioni 75 1 a
@collega tu_sanzioni 76 1 a
@collega tu_sanzioni 77 1
«l'entita' dello scostamento dell'imposta evasa rispetto al valore soglia»,
with the threshold of the crime charged. -/
def indiceAC (a : ArticoloReato) (evasa : Euro) : Option Euro :=
  (sogliaImpostaEvasa a).map (indiceA evasa)

theorem indiceAC_eq (a : ArticoloReato) (e : Euro) : indiceAC a e = (sogliaImpostaEvasa a).map (indiceA e) := rfl
theorem indice_scostamento_76 : indiceAC 76 (euro 120000) = some (euro 20000) := by decide

/-! ## Art. 98 ← art. 96 c. 2 (and back) -/

/-- @fonte tu_sanzioni 98 2
@collega tu_sanzioni 96 2
«soggetti … indicati dall'articolo 96, comma 2», computed from
`responsabilitaAmministrativaPermane`: the persons of art. 12 c. 1 not
taking part in the crime, and the entities of art. 98 c. 3. -/
def eseguibileC (soggettoArt12c1 personaFisicaConcorrente enteArt98c3 : Bool) (e : EsitoProcedimento) : Bool :=
  eseguibile (responsabilitaAmministrativaPermane soggettoArt12c1 personaFisicaConcorrente enteArt98c3) e

/-- @fonte tu_sanzioni 98 4
@collega tu_sanzioni 96 2
@collega tu_sanzioni 13 1 -/
def parteEseguibileUnicaC (vs nonPenali : List Violazione) (e : EsitoProcedimento)
    (soggettoArt12c1 personaFisicaConcorrente enteArt98c3 : Bool) : Euro :=
  parteEseguibileUnica (forbiceSanzioneUnica vs).min (forbiceSanzioneUnica nonPenali).min e
    (responsabilitaAmministrativaPermane soggettoArt12c1 personaFisicaConcorrente enteArt98c3)

theorem eseguibileC_eq (a b c : Bool) (e : EsitoProcedimento) :
    eseguibileC a b c e = eseguibile (responsabilitaAmministrativaPermane a b c) e := rfl

/-- **Artt. 96 c. 2 and 98 cc. 2–3: a circular reference that empties art.
98 c. 3.** Art. 98 c. 2: «Tali sanzioni non sono eseguibili nei confronti
dei soggetti diversi da quelli indicati dall'articolo 96, comma 2, salvo che
il procedimento penale sia definito …». Art. 98 c. 3: «La disciplina del
comma 2 si applica anche se la sanzione … e' riferita a un ente o societa'
quando nei confronti di questi puo' essere disposta la sanzione …
dipendente dal reato» (D.Lgs. 231/2001). Art. 96 c. 2: «… resta ferma la
responsabilita' degli enti e societa' prevista dall'articolo 98, comma 3».
An entity liable under D.Lgs. 231/2001 is thus «indicato dall'articolo 96,
comma 2», hence outside the suspension of art. 98 c. 2 — the very rule
that art. 98 c. 3 extends to it. Read through the chain, its sanction is
enforceable while the proceeding is pending; read through art. 98 c. 3 alone
(`eseguibileEnte`), it is not. -/
theorem art98c3_circolare :
    eseguibileC false false true .pendente = true ∧ eseguibileEnte true .pendente = false := by decide

/-! ## Further links: artt. 4, 27 c. 7, 30 cc. 1 and 9, 49 c. 4, 66, 73 f)–g) -/

/-- @fonte tu_sanzioni 4 1
@collega tu_sanzioni 4 2
@collega tu_sanzioni 4 3
Culpability with the subjective element computed from the definitions of
art. 4 cc. 2–3 (`elementoArt4`). -/
def colpevoleC (coscienteVolontaria intentoPregiudicare ostacolareAccertamento : Bool) (fc : FattiColpa)
    (colpa consulenzaSpecialeDifficolta : Bool) : Bool :=
  colpevole coscienteVolontaria (elementoArt4 intentoPregiudicare ostacolareAccertamento fc colpa)
    consulenzaSpecialeDifficolta

theorem colpevoleC_eq (a b c : Bool) (fc : FattiColpa) (d e : Bool) :
    colpevoleC a b c fc d e = colpevole a (elementoArt4 b c fc d) e := rfl

/-- A consultant's simple negligence on a specially difficult problem is not
punishable; gross negligence (art. 4 c. 2) is. -/
theorem consulenza_colpa_grave :
    colpevoleC true false false ⟨false, true, false, false⟩ true true = false ∧
    colpevoleC true false false ⟨true, false, true, false⟩ true true = true := by decide

/-- @fonte tu_sanzioni 27 3
@collega tu_sanzioni 27 7
«maggior imposta dovuta», defined by art. 27 c. 7 as liquidated on
assessment minus liquidable on the return. -/
def infedeleDichiarazioneRedditiC (liquidatoAccertamento liquidabileDichiarazione : Euro) : Euro :=
  infedeleDichiarazioneRedditi (maggioreImposta liquidatoAccertamento liquidabileDichiarazione)

/-- @fonte tu_sanzioni 30 1
Omitted VAT return on the tax due computed by the same comma
(`impostaDovutaIva`: net of payments, previous credit, regular
liquidations). -/
def omessaDichiarazioneIvaC (i : ImpostaIvaPeriodo) : Euro := omessaDichiarazioneIva (impostaDovutaIva i)

/-- @fonte tu_sanzioni 30 5
@collega tu_sanzioni 30 9
«maggior imposta dovuta» as defined by c. 9. -/
def infedeleIvaC (liquidatoAccertamento liquidabile : Euro) : Euro :=
  infedeleIva (impostaDovutaIvaAccertamento liquidatoAccertamento liquidabile)

/-- @fonte tu_sanzioni 49 2
@collega tu_sanzioni 49 4
The doubling for the subjects of c. 4, from `soggettoQualificato`. -/
def divietiArt130C (imposta : Euro) (s : SoggettoObbligato) : Euro :=
  divietiArt130 imposta (soggettoQualificato s)

/-- @fonte tu_sanzioni 49 3
@collega tu_sanzioni 49 4 -/
def violazioneArt130c6C (s : SoggettoObbligato) : Forbice := violazioneArt130c6 (soggettoQualificato s)

/-- @fonte tu_sanzioni 66 3
@collega tu_sanzioni 66 2
«Fuori dei casi previsti nel comma 2»: the driver who is also the carrier
already subject to the c. 2 withdrawal. -/
def recidivaConducenteC (violazioniTriennio : Nat) (conducenteEVettore : Bool) : Option MisuraArt66 :=
  recidivaConducente violazioniTriennio (conducenteEVettore && (recidivaVettore violazioniTriennio).isSome)

theorem infedeleDichiarazioneRedditiC_eq (a b : Euro) :
    infedeleDichiarazioneRedditiC a b = infedeleDichiarazioneRedditi (maggioreImposta a b) := rfl
theorem omessaDichiarazioneIvaC_eq (i : ImpostaIvaPeriodo) :
    omessaDichiarazioneIvaC i = omessaDichiarazioneIva (impostaDovutaIva i) := rfl
theorem infedeleIvaC_eq (a b : Euro) : infedeleIvaC a b = infedeleIva (impostaDovutaIvaAccertamento a b) := rfl
theorem divietiArt130C_eq (i : Euro) (s : SoggettoObbligato) :
    divietiArt130C i s = divietiArt130 i (soggettoQualificato s) := rfl
theorem recidivaConducenteC_eq (n : Nat) (b : Bool) :
    recidivaConducenteC n b = recidivaConducente n (b && (recidivaVettore n).isSome) := rfl

theorem esempi_ulteriori :
    infedeleDichiarazioneRedditiC (euro 5000) (euro 4000) = euro 700 ∧
    omessaDichiarazioneIvaC ⟨euro 10000, euro 6000, euro 1000, 0⟩ = euro 3600 ∧
    divietiArt130C (euro 1000) .banca = euro 1600 ∧
    recidivaConducenteC 3 true = none ∧ recidivaConducenteC 3 false = some (.sospensionePatente 15 3) := by
  decide

/-- A tax of the return for artt. 75–77: due and declared tax, prepayments,
theoretical tax from losses, undue refund requested and non-existent credits
shown (art. 73 c. 1 f) and g)). -/
structure ImpostaReato where
  dovuta : Euro
  dichiarata : Euro
  versataPrima : Euro := 0
  teoricaDaPerdite : Euro := 0
  rimborsoRichiesto : Euro := 0
  creditoInesistenteEsposto : Euro := 0

/-- @fonte tu_sanzioni 75 1 a
@fonte tu_sanzioni 76 1 a
@collega tu_sanzioni 73 1 f
@collega tu_sanzioni 73 1 g
«l'imposta evasa e' superiore, con riferimento a taluna delle singole
imposte»: the highest, among the taxes, of the evaded tax of art. 73 f)
increased as art. 73 g) requires. -/
def impostaEvasaMaxC (omessa : Bool) (imposte : List ImpostaReato) : Euro :=
  imposte.foldl (fun m i => max m (importoSoglia (impostaEvasa i.dovuta i.dichiarata i.versataPrima
    i.teoricaDaPerdite omessa) i.rimborsoRichiesto i.creditoInesistenteEsposto)) 0

/-- @fonte tu_sanzioni 74 3
@collega tu_sanzioni 73 1 f
@collega tu_sanzioni 73 1 g
The facts of artt. 75–76 with the evaded tax computed by art. 73. -/
def fattiDichiarazioneC (imposte : List ImpostaReato) (attiviSottratti attiviDichiarati
    creditiRitenuteFittizi imposta : Euro) : FattiDichiarazione :=
  ⟨impostaEvasaMaxC false imposte, attiviSottratti, attiviDichiarati, creditiRitenuteFittizi, imposta⟩

/-- IRES evaded 90,000 plus a 20,000 refund asked: 110,000 > 100,000, so the
art. 76 a) threshold is passed only thanks to art. 73 g). -/
theorem soglia_con_rimborso :
    soglia76a (impostaEvasaMaxC false [⟨euro 190000, euro 100000, 0, 0, euro 20000, 0⟩]) = true ∧
    soglia76a (impostaEvasaMaxC false [⟨euro 190000, euro 100000, 0, 0, 0, 0⟩]) = false := by decide

/-- @fonte tu_sanzioni 96 2
@collega tu_sanzioni 12 1
«soggetti indicati nell'articolo 12, comma 1»: the natural person jointly
liable under art. 12 c. 1 (`obbligatoSolidale`). -/
def responsabilitaAmministrativaPermaneC (f : FattiAutore) (personaFisicaConcorrente enteArt98c3 : Bool) : Bool :=
  responsabilitaAmministrativaPermane (obbligatoSolidale f) personaFisicaConcorrente enteArt98c3

theorem responsabilitaAmministrativaPermaneC_eq (f : FattiAutore) (a b : Bool) :
    responsabilitaAmministrativaPermaneC f a b = responsabilitaAmministrativaPermane (obbligatoSolidale f) a b := rfl

/-! ## Interactions: the 90-day line -/

/-- **Agreement: four provisions draw the same 90-day line for late
returns.** Art. 14 c. 1 h): ravvedimento «se questa viene presentata con
ritardo non superiore a novanta giorni»; art. 14 c. 6: reduction «esclusa
nel caso di presentazione della dichiarazione con un ritardo superiore a
novanta giorni»; art. 27 c. 2: the tripled art. 38 sanction for a return
filed «con ritardo superiore a novanta giorni»; art. 77 c. 3: «non si
considera omessa la dichiarazione presentata entro novanta giorni». At
90 days every one of them treats the return as timely-late; at 91 days every
one as beyond the line. -/
theorem soglia_90_giorni_coerente :
    (letteraHRedditi false 90).isSome = true ∧ riduzioneEsclusaRitardo 90 = false ∧
    tardivaOltre90Regolare ⟨some 90, true, false⟩ = false ∧ omessaAiFiniPenali (some 90) = false ∧
    (letteraHRedditi false 91).isSome = false ∧ riduzioneEsclusaRitardo 91 = true ∧
    tardivaOltre90Regolare ⟨some 91, true, false⟩ = true ∧ omessaAiFiniPenali (some 91) = true := by
  decide

/-- **Art. 27 cc. 1–2: a return filed 30 days late has no sanction of its
own.** Art. 27 c. 2: «Se la dichiarazione omessa e' presentata con ritardo
superiore a novanta giorni …» grades only the return filed beyond 90 days.
For one filed within 90 days, art. 14 c. 1 h) presupposes «quella prevista
per l'omissione della presentazione della dichiarazione», i.e. art. 27 c. 1
(«120 per cento dell'ammontare delle imposte dovute»), while art. 77 c. 3
says it «non si considera omessa» (for the crimes only); neither this act nor
the TU adempimenti contains the 90-day validity rule (it is in d.P.R.
322/1998, outside the testi unici). Read literally (as the art. 27 c. 2
encoding does), a return 30 days late with 10,000 euro of tax, not
regularised, costs 12,000 euro, more than one filed 120 days late
(3 × 25 % = 7,500 euro): the sanction is not monotone in the delay. -/
theorem tardiva_30_piu_grave_di_120 :
    dichiarazioneTardivaRedditi (euro 10000) false ⟨some 30, true, false⟩ = Forbice.fissa (euro 12000) ∧
    dichiarazioneTardivaRedditi (euro 10000) false ⟨some 120, true, false⟩ = Forbice.fissa (euro 7500) ∧
    omessaAiFiniPenali (some 30) = false := by decide

/-! ## Art. 14 c. 4 ← art. 38 c. 1: ravvedimento of a late payment -/

/-- @fonte tu_sanzioni 14 4
@collega tu_sanzioni 38 1
@collega tu_sanzioni 14 1
Ravvedimento of a late direct payment made `giorni` days after the deadline:
the reduction of c. 1 (from the facts, by `riduzioneRavvedimento`) applies to
«il minimo» of the sanction for the violation, which for a late payment is the
art. 38 c. 1 sanction for that delay («Salva l'applicazione dell'articolo 14»
of its third period: the two reductions stack); legal interest day by day.
`none` if ravvedimento is precluded (c. 2). -/
def ravvedimentoVersamentoC (tributo : Euro) (giorni : Nat) (f : FattiRavvedimento) (tassoLegale : Frazione) :
    Option VersamentoRavvedimento :=
  (riduzioneRavvedimento f).map fun r =>
    versamentoRavvedimento tributo (sanzioneArt38c1 tributo (some giorni)) r tassoLegale giorni

/-- The facts of a plain late payment of an Agenzia delle entrate tax with a
periodic return, regularized `giorni` days after the deadline, within the
return deadline of the year when `entroDichiarazione`, no notice received. -/
def fattiTardivoVersamento (giorni : Nat) (entroDichiarazione : Bool) (notifica : Bool := false) :
    FattiRavvedimento :=
  { constatata := false, accessiNoti := false, tributoEntrate := true, tributoDoganeAccise := false,
    notificaLiquidazioneOAccertamento := notifica, soloMancatoPagamento := true,
    giorniDallaViolazione := giorni, giorniDalTermineDichiarazione := none,
    entroTermineDichiarazioneAnno := entroDichiarazione, dichiarazionePeriodica := true,
    schemaAttoComunicato := false, verbaleConstatazione := false, schemaRelativoAlVerbale := false,
    istanzaAdesione := false, adesioneAlVerbale := false, esclusaLetteraF := false }

/-- 10,000 euro paid 10 days late, legal rate 2 %: art. 38 gives 833.33
(10/15 of half of 25 %), one tenth is 83.33, interest 5.47. -/
theorem ravvedimentoVersamentoC_esempio :
    ravvedimentoVersamentoC 1000000 10 (fattiTardivoVersamento 10 true) (2, 100) = some ⟨1000000, 547, 8333⟩ ∧
    ravvedimentoVersamentoC 1000000 10 (fattiTardivoVersamento 10 true true) (2, 100) = none := by decide

end LeanLeggi.Codice.Sanzioni.Collegamenti
