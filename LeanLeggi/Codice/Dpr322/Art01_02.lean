import LeanLeggi.Codice.Dpr322.Vocabolario
/-!
# D.P.R. 322/1998, artt. 1–2: drafting, signature and filing deadlines of
income-tax and IRAP returns

-/
namespace LeanLeggi.Codice.Dpr322
open LeanLeggi.Codice

/-! ## Art. 1 — Redazione e sottoscrizione -/

/-- @fonte dpr_322_1998 1 1
«le dichiarazioni sono redatte, a pena di nullita', su modelli conformi a
quelli approvati entro il mese di febbraio con provvedimento amministrativo».
The same deadline («entro il mese di febbraio dell'anno in cui i modelli
stessi devono essere utilizzati») holds for the art. 4 c. 1 withholding
models and the models of artt. 34 c. 4 and 37 D.Lgs. 241/1997. Deadline for
the models used in year `anno`. -/
def termineApprovazioneModelli (anno : Nat) : Data := ⟨anno, 2, giorniMese anno 2⟩

/-- @fonte dpr_322_1998 1 1
The models approved in year `a` serve the returns «relative all'anno
precedente ovvero, in caso di periodo di imposta non coincidente con l'anno
solare, … relative al periodo di imposta in corso alla data del 31 dicembre
dell'anno precedente»: the period that straddles 31 December of `a − 1`. -/
def modelloApplicabile (annoApprovazione : Nat) (inizioPeriodo finePeriodo : Data) : Bool :=
  let d := fineAnno (annoApprovazione - 1)
  inizioPeriodo.leB d && d.leB finePeriodo

/-- @fonte dpr_322_1998 1 1
A return drawn up on a model not conforming to the approved one is null. -/
def redazioneValida (modelloConforme : Bool) : Bool := modelloConforme

theorem modelli2027 : termineApprovazioneModelli 2028 = ⟨2028, 2, 29⟩ ∧
    modelloApplicabile 2027 ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ = true ∧
    modelloApplicabile 2027 ⟨2026, 7, 1⟩ ⟨2027, 6, 30⟩ = true ∧
    modelloApplicabile 2027 ⟨2027, 1, 1⟩ ⟨2027, 12, 31⟩ = false := by decide

/-- @fonte dpr_322_1998 1 2
«I modelli di dichiarazione sono resi disponibili in formato elettronico
dall'Agenzia delle entrate in via telematica.» (The periods on printed models
were suppressed by D.L. 34/2019.) The models reach taxpayers only this way. -/
def modelliDisponibili (formatoElettronico viaTelematica : Bool) : Bool :=
  formatoElettronico && viaTelematica

/-- Who signs a return. -/
inductive Firmatario
  | contribuente
  | rappresentanteLegale
  | rappresentanteNegoziale
  /-- «chi ne ha l'amministrazione anche di fatto» -/
  | amministratoreDiFatto
  | altro
  deriving DecidableEq, Repr

/-- @fonte dpr_322_1998 1 3
«La dichiarazione e' sottoscritta, a pena di nullita', dal contribuente o da
chi ne ha la rappresentanza legale o negoziale.» -/
def firmatarioPersonaFisicaIdoneo : Firmatario → Bool
  | .contribuente | .rappresentanteLegale | .rappresentanteNegoziale => true
  | _ => false

/-- @fonte dpr_322_1998 1 3
@fonte dpr_322_1998 1 4
«La nullita' e' sanata se il contribuente provvede alla sottoscrizione entro
trenta giorni dal ricevimento dell'invito da parte del competente ufficio
dell'Agenzia delle entrate.» -/
def nullitaSanata (ricevimentoInvito : Data) (sottoscrizioneSuccessiva : Option Data) : Bool :=
  match sottoscrizioneSuccessiva with
  | some s => entro s (ricevimentoInvito.piuGiorni 30)
  | none => false

/-- @fonte dpr_322_1998 1 3
Signature requirement of a natural person's return: valid if signed by a
proper signatory, or if the nullity was healed after the invitation. -/
def sottoscrizionePersonaFisicaValida (f : Option Firmatario) (invito : Option Data)
    (sottoscrizioneSuccessiva : Option Data) : Bool :=
  (f.map firmatarioPersonaFisicaIdoneo).getD false ||
    (invito.map fun i => nullitaSanata i sottoscrizioneSuccessiva).getD false

/-- @fonte dpr_322_1998 1 4
Other subjects: signed «dal rappresentante legale, e in mancanza da chi ne ha
l'amministrazione anche di fatto, o da un rappresentante negoziale». The de
facto administrator qualifies only when there is no legal representative. -/
def firmatarioEnteIdoneo (haRappresentanteLegale : Bool) : Firmatario → Bool
  | .rappresentanteLegale | .rappresentanteNegoziale => true
  | .amministratoreDiFatto => !haRappresentanteLegale
  | _ => false

/-- @fonte dpr_322_1998 1 4
Signature requirement for subjects other than natural persons, with the
thirty-day healing. -/
def sottoscrizioneEnteValida (haRappresentanteLegale : Bool) (f : Option Firmatario)
    (invito : Option Data) (sottoscrizioneSuccessiva : Option Data) : Bool :=
  (f.map (firmatarioEnteIdoneo haRappresentanteLegale)).getD false ||
    (invito.map fun i => nullitaSanata i sottoscrizioneSuccessiva).getD false

theorem sanatoria_trenta_giorni :
    nullitaSanata ⟨2027, 3, 1⟩ (some ⟨2027, 3, 31⟩) = true ∧
    nullitaSanata ⟨2027, 3, 1⟩ (some ⟨2027, 4, 1⟩) = false := by decide

/-- @fonte dpr_322_1998 1 5
The return of IRES companies and entities «sottoposti al controllo contabile
ai sensi del codice civile o di leggi speciali e' sottoscritta anche dai
soggetti che sottoscrivono la relazione di revisione». -/
def firmaRevisoreRichiesta (soggettoIres controlloContabile : Bool) : Bool :=
  soggettoIres && controlloContabile

/-- @fonte dpr_322_1998 1 5
«La dichiarazione priva di tale sottoscrizione e' valida, salva
l'applicazione della sanzione di cui all'articolo 9, comma 5, del decreto
legislativo 18 dicembre 1997, n. 471» (now TU sanzioni art. 34 c. 5). Returns
(valid, sanction applies). -/
def esitoFirmaRevisore (soggettoIres controlloContabile firmataDalRevisore : Bool) : Bool × Bool :=
  (true, firmaRevisoreRichiesta soggettoIres controlloContabile && !firmataDalRevisore)

/-- What the signature of cc. 3–5 is put on. -/
inductive OggettoSottoscrizione
  | dichiarazionePresentata
  /-- the copy the filer must keep (art. 3 c. 9) -/
  | copiaConservata
  deriving DecidableEq, Repr

/-- @fonte dpr_322_1998 1 6
«In caso di presentazione della dichiarazione in via telematica, le
disposizioni dei commi 3, 4 e 5 … si applicano con riferimento alla
dichiarazione che gli stessi soggetti sono tenuti a conservare.» -/
def oggettoSottoscrizione (telematica : Bool) : OggettoSottoscrizione :=
  if telematica then .copiaConservata else .dichiarazionePresentata

/-! ## Art. 2 — Termini di presentazione -/

/-- @fonte dpr_322_1998 2 1
Natural persons file «per il tramite di un ufficio delle Poste italiane
S.p.a. tra il 15 aprile ed il 30 giugno ovvero in via telematica tra il 15
aprile e il 31 ottobre dell'anno successivo a quello di chiusura del periodo
di imposta»; the partnerships of art. 5 TUIR «in via telematica tra il 15
aprile e il 31 ottobre». Window by filer and channel (`none`: the channel is
not available to that filer under this comma). -/
def finestraPresentazione (d : Dichiarante) (c : Canale) (annoChiusura : Nat) : Option (Data × Data) :=
  let y := annoChiusura + 1
  match d with
  | .personaFisica =>
    if c == .ufficioPostale then some (⟨y, 4, 15⟩, ⟨y, 6, 30⟩)
    else if c.telematico then some (⟨y, 4, 15⟩, ⟨y, 10, 31⟩)
    else none
  | .societaPersone => if c.telematico then some (⟨y, 4, 15⟩, ⟨y, 10, 31⟩) else none
  | _ => none

/-- @fonte dpr_322_1998 2 1
Deadline of the telematic return of natural persons and partnerships. -/
def termineTelematicoPersone (annoChiusura : Nat) : Data := ⟨annoChiusura + 1, 10, 31⟩

theorem finestre2026 :
    finestraPresentazione .personaFisica .ufficioPostale 2026 = some (⟨2027, 4, 15⟩, ⟨2027, 6, 30⟩) ∧
    finestraPresentazione .societaPersone .ufficioPostale 2026 = none ∧
    finestraPresentazione .societaPersone .telematicoIncaricato 2026 = some (⟨2027, 4, 15⟩, ⟨2027, 10, 31⟩) := by
  decide

/-- @fonte dpr_322_1998 2 2
IRES subjects file telematically «a partire dal 15 aprile dell'anno
successivo, se il periodo d'imposta coincide con l'anno solare, ed entro
l'ultimo giorno del decimo mese successivo a quello di chiusura del periodo
d'imposta». -/
def termineIres (chiusura : Data) : Data := ultimoGiornoMeseSuccessivo chiusura 10

/-- @fonte dpr_322_1998 2 2
Opening of the IRES window (only for periods that coincide with the
calendar year). -/
def inizioIres (chiusura : Data) (periodoSolare : Bool) : Option Data :=
  if periodoSolare then some ⟨chiusura.anno + 1, 4, 15⟩ else none

/-- @fonte dpr_322_1998 2 2
IRES filing is timely when telematic, not before the window opens and by the
deadline. -/
def presentazioneIresTempestiva (chiusura presentazione : Data) (periodoSolare : Bool) (c : Canale) : Bool :=
  c.telematico && entro presentazione (termineIres chiusura) &&
    ((inizioIres chiusura periodoSolare).map fun i => i.leB presentazione).getD true

theorem ires_scadenze : termineIres ⟨2026, 12, 31⟩ = ⟨2027, 10, 31⟩ ∧
    termineIres ⟨2027, 6, 30⟩ = ⟨2028, 4, 30⟩ := by decide

/-- @fonte dpr_322_1998 2 3
«I soggetti non tenuti alla presentazione della dichiarazione dei redditi
presentano la dichiarazione ai fini dell'imposta regionale sulle attivita'
produttive entro i termini previsti dal comma 2». -/
def termineSoloIrap (chiusura : Data) : Data := termineIres chiusura

/-- @fonte dpr_322_1998 2 3-bis
«I modelli di dichiarazione, le relative istruzioni e le specifiche tecniche
per la trasmissione telematica dei dati sono resi disponibili in formato
elettronico dall'Agenzia delle entrate entro il mese di febbraio.» -/
def termineDisponibilitaModelli (anno : Nat) : Data := ⟨anno, 2, giorniMese anno 2⟩

/-- @fonte dpr_322_1998 2 6
For interest and other proceeds of art. 26 cc. 1–3-bis DPR 600/1973 (and
those taxed by final withholding under its last comma and art. 7 cc. 1–2 D.L.
323/1996) and for the prizes and winnings of art. 30 DPR 600/1973, IRES
subjects «presentano la dichiarazione contestualmente alla dichiarazione dei
redditi propri». Deadline of that return, given the own-income one. -/
def termineDichiarazioneProventi (termineRedditiPropri : Data) : Data := termineRedditiPropri

/-- @fonte dpr_322_1998 2 7
«Sono considerate valide le dichiarazioni presentate entro novanta giorni
dalla scadenza del termine, salva restando l'applicazione delle sanzioni
amministrative per il ritardo. Le dichiarazioni presentate con ritardo
superiore a novanta giorni si considerano omesse, ma costituiscono,
comunque, titolo per la riscossione delle imposte dovute». -/
def esitoPresentazione (scadenza : Data) (presentazione : Option Data) : EsitoPresentazione :=
  match presentazione with
  | none => .omessa
  | some p =>
    if entro p scadenza then .tempestiva
    else if entro p (scadenza.piuGiorni 90) then .tardivaValida
    else .omessaTitoloRiscossione

/-- @fonte dpr_322_1998 2 7
A return counts as filed (valid) when timely or late by at most ninety days. -/
def dichiarazioneValida (e : EsitoPresentazione) : Bool :=
  e == .tempestiva || e == .tardivaValida

/-- @fonte dpr_322_1998 2 7
Any return actually filed, even if deemed omitted, is a title for collecting
the taxes and withholdings shown in it. -/
def titoloPerRiscossione (e : EsitoPresentazione) : Bool := e != .omessa

theorem novanta_giorni :
    esitoPresentazione ⟨2027, 10, 31⟩ (some ⟨2028, 1, 29⟩) = .tardivaValida ∧
    esitoPresentazione ⟨2027, 10, 31⟩ (some ⟨2028, 1, 30⟩) = .omessaTitoloRiscossione := by decide

/-- @fonte dpr_322_1998 2 8
Income-tax, IRAP and withholding returns «possono essere integrate per
correggere errori od omissioni», in favour or against the taxpayer. -/
def integrabileArt2c8 : TipoDichiarazione → Bool
  | .redditi | .irap | .sostituti => true
  | _ => false

/-- @fonte dpr_322_1998 2 8
The supplementary return is filed under art. 3, «utilizzando modelli
conformi a quelli approvati per il periodo d'imposta cui si riferisce la
dichiarazione, non oltre i termini stabiliti dall'articolo 43 del decreto del
Presidente della Repubblica 29 settembre 1973, n. 600» (now TU adempimenti
art. 293); sanctions and the ravvedimento (art. 13 D.Lgs. 472/1997, now TU
sanzioni art. 14) are unaffected. The assessment deadline is an input. -/
def integrativaAmmessa (t : TipoDichiarazione) (presentazione termineAccertamento : Data)
    (modelloDelPeriodo : Bool) : Bool :=
  integrabileArt2c8 t && modelloDelPeriodo && entro presentazione termineAccertamento

/-- A supplementary return in the taxpayer's favour (art. 2 c. 8-bis). -/
structure IntegrativaFavore where
  /-- tax period in which the supplementary return is filed -/
  periodoPresentazione : Nat
  /-- filed after the deadline of the return for the period following the
  corrected one -/
  oltreTermineSuccessivo : Bool
  /-- corrects accounting errors of timing («errori contabili di competenza») -/
  erroriContabiliCompetenza : Bool := false
  deriving Repr

/-- @fonte dpr_322_1998 2 8-bis
The credit from a supplementary return in favour «puo' essere utilizzato in
compensazione ai sensi dell'articolo 17 del decreto legislativo 9 luglio
1997, n. 241» (now TU versamenti art. 3). If it is filed beyond the deadline
of the following period's return (and does not correct timing errors), it
offsets only «debiti maturati a partire dal periodo d'imposta successivo a
quello in cui e' stata presentata la dichiarazione integrativa». First period
whose debts the credit may pay (`none`: no restriction). -/
def primoPeriodoCompensabile (i : IntegrativaFavore) : Option Nat :=
  if i.oltreTermineSuccessivo && !i.erroriContabiliCompetenza then some (i.periodoPresentazione + 1)
  else none

/-- @fonte dpr_322_1998 2 8-bis
In the restricted case the credit «e' indicato» in the return for the period
in which the supplementary return is filed. -/
def periodoIndicazioneCredito (i : IntegrativaFavore) : Option Nat :=
  if i.oltreTermineSuccessivo && !i.erroriContabiliCompetenza then some i.periodoPresentazione else none

/-- @fonte dpr_322_1998 2 8-bis
Third period: the taxpayer may always raise, «anche in sede di accertamento o
di giudizio», errors of fact or law that increased the taxable amount or the
tax, or reduced the credit. -/
def erroreEccepibile (incideSullObbligazione aSfavoreDelContribuente : Bool) : Bool :=
  incideSullObbligazione && aSfavoreDelContribuente

theorem integrativa_tardiva_favore :
    primoPeriodoCompensabile ⟨2028, true, false⟩ = some 2029 ∧
    primoPeriodoCompensabile ⟨2028, true, true⟩ = none ∧
    primoPeriodoCompensabile ⟨2028, false, false⟩ = none := by decide

/-- @fonte dpr_322_1998 2 8-ter
Income and IRAP returns may be supplemented «per modificare la originaria
richiesta di rimborso dell'eccedenza d'imposta esclusivamente per la scelta
della compensazione, sempreche' il rimborso stesso non sia stato gia'
erogato anche in parte, mediante dichiarazione da presentare entro 120 giorni
dalla scadenza del termine ordinario di presentazione». -/
def integrativaRimborsoACompensazione (t : TipoDichiarazione) (scadenzaOrdinaria presentazione : Data)
    (rimborsoErogatoAncheInParte modelloDelPeriodo : Bool) : Bool :=
  (t == .redditi || t == .irap) && !rimborsoErogatoAncheInParte && modelloDelPeriodo &&
    entro presentazione (scadenzaOrdinaria.piuGiorni 120)

/-- First day after `d` that is neither a Sunday nor a holiday (`festivo` is
an input: the calendar of public holidays is outside this act); the search
looks at the next ten days. -/
def primoFerialeDopo (festivo : Data → Bool) (d : Data) : Data :=
  match (List.range 10).find? (fun k =>
      let s := d.piuGiorni (k + 1)
      !(s.giornoSettimana == 6 || festivo s)) with
  | some k => d.piuGiorni (k + 1)
  | none => d

/-- @fonte dpr_322_1998 2 9
«I termini di presentazione della dichiarazione che scadono di sabato sono
prorogati d'ufficio al primo giorno feriale successivo.» (Sundays and
holidays are covered by art. 2963 c.c., recalled by TU adempimenti art.
272.) -/
def scadenzaProrogata (festivo : Data → Bool) (scadenza : Data) : Data :=
  if scadenza.giornoSettimana == 5 then primoFerialeDopo festivo scadenza else scadenza

/-- 30 June 2029 is a Saturday: the paper return is due Monday 2 July. -/
theorem sabato_2029 : scadenzaProrogata (fun _ => false) ⟨2029, 6, 30⟩ = ⟨2029, 7, 2⟩ := by decide

end LeanLeggi.Codice.Dpr322
