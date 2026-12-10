import LeanLeggi.Codice.Dpr322.Art04
/-!
# D.P.R. 322/1998, artt. 5, 5-bis, 5-ter: returns in liquidation,
bankruptcy, transformation, merger, demerger and vacant estates
-/
namespace LeanLeggi.Codice.Dpr322
open LeanLeggi.Codice

/-! ## Art. 5 — Dichiarazione nei casi di liquidazione -/

/-- Who must file in a liquidation or insolvency procedure. -/
inductive Obbligato
  | liquidatore | rappresentanteLegale | curatore | commissarioLiquidatore
  deriving DecidableEq, Repr

/-- @fonte dpr_322_1998 5 1
In the liquidation of IRES companies or entities, of art. 5 TUIR partnerships
and of sole proprietorships, «il liquidatore o, in mancanza, il
rappresentante legale» files the returns. -/
def obbligatoLiquidazione (liquidatoreNominato : Bool) : Obbligato :=
  if liquidatoreNominato then .liquidatore else .rappresentanteLegale

/-- @fonte dpr_322_1998 5 1
The return for the period from the start of the tax period to «la data in
cui si determinano gli effetti dello scioglimento della societa' ai sensi
degli articoli 2484 e 2485 del codice civile, ovvero per le imprese
individuali la data indicata nella dichiarazione di cui all'articolo 35» DPR
633/1972 is due «entro l'ultimo giorno del nono mese successivo a tale data
in via telematica». -/
def termineDichiarazioneAnteLiquidazione (dataEffetti : Data) : Data := ultimoGiornoMeseSuccessivo dataEffetti 9

/-- @fonte dpr_322_1998 5 1
The liquidator files the return on the final result «entro nove mesi
successivi alla chiusura della liquidazione stessa o al deposito del bilancio
finale, se prescritto, in via telematica». -/
def termineDichiarazioneFinaleLiquidazione (chiusura : Data) (depositoBilancioFinale : Option Data) : Data :=
  (depositoBilancioFinale.getD chiusura).piuMesi 9

theorem liquidazione_esempio :
    termineDichiarazioneAnteLiquidazione ⟨2027, 5, 10⟩ = ⟨2028, 2, 29⟩ ∧
    termineDichiarazioneFinaleLiquidazione ⟨2028, 3, 31⟩ (some ⟨2028, 4, 20⟩) = ⟨2029, 1, 20⟩ := by decide

/-- @fonte dpr_322_1998 5 3
«Se la liquidazione si prolunga oltre il periodo d'imposta in corso alla
data indicata nel comma 1» the returns for the residual fraction of that
period and for each later period are filed «nei termini stabiliti
dall'articolo 2». Deadline for a period closing on `chiusuraPeriodo`. -/
def termineFrazioniSuccessive (d : Dichiarante) (chiusuraPeriodo : Data) : Option Data :=
  match d with
  | .soggettoIres | .soloIrap => some (termineIres chiusuraPeriodo)
  | .societaPersone | .personaFisica => some (termineTelematicoPersone chiusuraPeriodo.anno)

/-- @fonte dpr_322_1998 5 3
The c. 3 returns are due only if the liquidation outlasts the period in
progress at the date of c. 1. -/
def liquidazioneOltrePeriodo (finePeriodoInCorso chiusuraLiquidazione : Data) : Bool :=
  finePeriodoInCorso.ltB chiusuraLiquidazione

/-- @fonte dpr_322_1998 5 3-bis
If the revocation of the liquidation takes effect «prima del termine di
presentazione delle dichiarazioni di cui ai precedenti commi 1, primo
periodo, e 3», the liquidator or legal representative «non e' tenuto a
presentare le medesime dichiarazioni». -/
def esoneroPerRevoca (effettoRevoca termineDichiarazione : Data) : Bool := effettoRevoca.ltB termineDichiarazione

/-- @fonte dpr_322_1998 5 3-bis
Returns already filed before the revocation keep their effects, «ad
eccezione dell'ipotesi in cui la revoca abbia effetto prima della
presentazione della dichiarazione relativa alla residua frazione del periodo
d'imposta in cui si verifica l'inizio della liquidazione». -/
def effettiDichiarazioneFermi (presentazione effettoRevoca : Data) (presentazioneFrazioneResidua : Option Data) :
    Bool :=
  presentazione.ltB effettoRevoca &&
    match presentazioneFrazioneResidua with
    | some p => p.leB effettoRevoca
    | none => false

/-- @fonte dpr_322_1998 5 4
In bankruptcy (liquidazione giudiziale) or compulsory administrative
liquidation the c. 1 returns are filed, «anche se si tratta di imprese
individuali, dal curatore o dal commissario liquidatore», via Entratel
directly or through art. 3 c. 3 intermediaries, «entro l'ultimo giorno del
nono mese successivo a quello, rispettivamente, della nomina … e della
chiusura». Deadlines (initial, final). -/
def terminiProceduraConcorsuale (nomina chiusura : Data) : Data × Data :=
  (ultimoGiornoMeseSuccessivo nomina 9, ultimoGiornoMeseSuccessivo chiusura 9)

/-- @fonte dpr_322_1998 5 4
Who files in an insolvency procedure. -/
def obbligatoProcedura (liquidazioneCoatta : Bool) : Obbligato :=
  if liquidazioneCoatta then .commissarioLiquidatore else .curatore

/-- @fonte dpr_322_1998 5 4
The c. 3 returns during the procedure are filed «esclusivamente ai fini
dell'imposta regionale sulle attivita' produttive e soltanto se vi e' stato
esercizio provvisorio». -/
def dichiarazioniIntermedieProcedura (esercizioProvvisorio : Bool) : List TipoDichiarazione :=
  if esercizioProvvisorio then [.irap] else []

/-- Which business income a return of the procedure shows. -/
inductive RedditoProcedura
  /-- income from the start of the year to the declaration (TU redditi art. 181 c. 1) -/
  | anteProcedura
  /-- income of the whole procedure (TU redditi art. 181 cc. 2–3) -/
  | interaProcedura
  deriving DecidableEq, Repr

/-- @fonte dpr_322_1998 5 4
Second period: the business income of art. 183 c. 1 TUIR and that of its cc.
2–3 (now TU redditi art. 181) «risultano dalle dichiarazioni iniziale e
finale». -/
def redditoNellaDichiarazione (finale : Bool) : RedditoProcedura :=
  if finale then .interaProcedura else .anteProcedura

/-- @fonte dpr_322_1998 5 4
Third period: before the final return the curator or commissioner «deve
provvedere al versamento, se la societa' fallita o liquidata vi e' soggetta,
dell'imposta sul reddito delle societa'». -/
def versamentoIresTempestivo (soggettaIres : Bool) (versamento : Option Data) (presentazioneFinale : Data) : Bool :=
  !soggettaIres || (versamento.map fun v => v.leB presentazioneFinale).getD false

/-- @fonte dpr_322_1998 5 4
Fourth period: for sole proprietorships, s.n.c. and s.a.s. the curator,
«contemporaneamente alla presentazione delle dichiarazioni iniziale e
finale», hands or sends by registered mail a copy to the entrepreneur, each
participating family member or each partner. Recipients of the copy. -/
def destinatariCopia (impresaIndividualeOSncSas : Bool) (imprenditoreFamiliariOSoci : List String) : List String :=
  if impresaIndividualeOSncSas then imprenditoreFamiliariOSoci else []

/-- @fonte dpr_322_1998 5 4
Fifth period: for each building of art. 183 c. 4 second period TUIR the
curator files «nel termine di un mese dalla vendita … apposita dichiarazione
ai fini dell'imposta locale sui redditi». ILOR was abolished from 1998 (D.Lgs.
446/1997) and TU redditi art. 181 has no c. 4: see
`Anomalie.dichiarazioneIlor_inapplicabile`.
@parziale the tax it serves no longer exists -/
def termineDichiarazioneIlorImmobile (vendita : Data) : Data := vendita.piuMesi 1

/-- @fonte dpr_322_1998 5 5
«Resta fermo, anche durante la liquidazione, l'obbligo di presentare le
dichiarazioni dei sostituti d'imposta.» -/
def obbligoSostitutiInLiquidazione (f : FattiSostituto) (_inLiquidazione : Bool) : Bool :=
  tenutoDichiarazioneSostituti f

/-! ## Art. 5-bis — Trasformazione, fusione, scissione -/

/-- @fonte dpr_322_1998 5-bis 1
Transformation of a non-IRES company into an IRES one, or vice versa, during
the period: the return for the fraction up to the effective date is due
«entro l'ultimo giorno del nono mese successivo a tale data in via
telematica». -/
def termineTrasformazione (effetto : Data) (daIresANonIresOViceversa : Bool) : Option Data :=
  if daIresANonIresOViceversa then some (ultimoGiornoMeseSuccessivo effetto 9) else none

/-- @fonte dpr_322_1998 5-bis 2
Merger: the resulting or incorporating company files the return for the
fraction of the merged companies up to the effective date «entro l'ultimo
giorno del nono mese successivo a tale data». -/
def termineFusione (effetto : Data) : Data := ultimoGiornoMeseSuccessivo effetto 9

/-- @fonte dpr_322_1998 5-bis 3
Total demerger: the designated company files the return for the fraction of
the demerged company with the c. 1 modalities and terms «decorrenti dalla
data in cui e' stata eseguita l'ultima delle iscrizioni prescritte
dall'articolo 2504 del codice civile, indipendentemente da eventuali effetti
retroattivi». The designation rule cited («comma 14 dell'articolo 123-bis»
TUIR) is discussed in `Anomalie`. -/
def termineScissioneTotale (ultimaIscrizione : Data) (_effettoRetroattivo : Option Data) : Data :=
  ultimoGiornoMeseSuccessivo ultimaIscrizione 9

/-- @fonte dpr_322_1998 5-bis 4
The article applies «in quanto applicabili» also to transformations and
mergers of entities other than companies (not to demergers). -/
def ambitoArt5bis (societa : Bool) (scissione : Bool) : Bool := societa || !scissione

theorem fusione_esempio : termineFusione ⟨2027, 7, 1⟩ = ⟨2028, 4, 30⟩ := by decide

/-! ## Art. 5-ter — Curatori e amministratori di eredità -/

/-- @fonte dpr_322_1998 5-ter 1
Besides the art. 187 TUIR returns (now TU redditi art. 367) «da presentare
nei termini ordinari» for the periods from the one in which they took office
up to the one before the end of their office, curators of vacant estates and
administrators of estates under suspensive condition or for the unborn file
«entro 6 mesi dalla data di assunzione delle funzioni» the returns of
lettere a) and b). -/
def termineCuratoreEredita (assunzione : Data) : Data := assunzione.piuMesi 6

/-- @fonte dpr_322_1998 5-ter 1
Periods filed in ordinary terms: from the period of taking office to the one
before the period in which the office ends. -/
def periodiTerminiOrdinari (annoAssunzione annoCessazione : Nat) : List Nat :=
  List.range' annoAssunzione (annoCessazione - annoAssunzione)

/-- @fonte dpr_322_1998 5-ter 1 a
«le dichiarazioni dei predetti redditi relative al periodo d'imposta nel
quale si e' aperta la successione, se anteriore a quello nel quale hanno
assunto le funzioni, e agli altri periodi d'imposta gia' decorsi anteriormente
a quest'ultimo». -/
def periodiLetteraA (annoApertura annoAssunzione : Nat) : List Nat :=
  List.range' annoApertura (annoAssunzione - annoApertura)

/-- @fonte dpr_322_1998 5-ter 1 b
«la dichiarazione dei redditi posseduti nell'ultimo periodo d'imposta dal
contribuente deceduto e, se il relativo termine non era scaduto alla data del
decesso, quella dei redditi posseduti nel periodo d'imposta precedente». -/
def periodiLetteraB (annoDecesso : Nat) (terminePrecedenteNonScaduto : Bool) : List Nat :=
  (if terminePrecedenteNonScaduto then [annoDecesso - 1] else []) ++ [annoDecesso]

theorem eredita_esempio : periodiLetteraA 2025 2027 = [2025, 2026] ∧ periodiLetteraB 2025 true = [2024, 2025] ∧
    periodiTerminiOrdinari 2027 2030 = [2027, 2028, 2029] := by decide

/-- @fonte dpr_322_1998 5-ter 2 a
For the periods of the c. 1 alinea, «se nell'asse ereditario sono comprese
aziende commerciali o agricole», the bookkeeping and withholding-agent
obligations of DPR 600/1973. -/
def obblighiContabiliCuratore (aziendaNellAsse : Bool) : Bool := aziendaNellAsse

/-- @fonte dpr_322_1998 5-ter 2 b
Withholding returns for payments made in the periods of c. 1 a) and b),
«entro 6 mesi dalla data di assunzione delle funzioni». -/
def termineSostitutiCuratore (assunzione : Data) : Data := assunzione.piuMesi 6

/-- @fonte dpr_322_1998 5-ter 2 c
They notify by registered mail to the Agency office, «entro 60 giorni»,
taking up and ending their office; the notice of cessation states the heirs
and their shares. Deadline from the event, and required content. -/
def comunicazioneCuratore (evento : Data) (cessazione : Bool) : Data × List String :=
  (evento.piuGiorni 60, if cessazione then ["dati identificativi degli eredi", "quote ereditarie"] else [])

/-- @fonte dpr_322_1998 5-ter 3
In the return for the period in which the curatorship ends the heir states it,
the office of the deceased's fiscal domicile, the curator's and the other
heirs' data and his own share. -/
def contenutoDichiarazioneErede : List String :=
  ["cessazione della curatela o amministrazione", "ufficio del domicilio fiscale del defunto",
    "dati del curatore o amministratore", "dati degli altri eredi", "propria quota di eredita'"]

/-- @fonte dpr_322_1998 5-ter 3
In the same return the heir may exercise, for each year whose art. 187 TUIR
income was determined provisionally, «la facolta' prevista nell'articolo
17, comma 3, dello stesso testo unico» (ordinary instead of separate
taxation). Years open to the option. -/
def anniOpzioneErede (anniDeterminazioneProvvisoria : List Nat) : List Nat := anniDeterminazioneProvvisoria

/-- @fonte dpr_322_1998 5-ter 4
The term for the definitive liquidation of the art. 187 TUIR taxes runs
«dalla data di presentazione della dichiarazione di cui al comma 3, o, in
mancanza, dalla data in cui avrebbe dovuto essere presentata». -/
def decorrenzaLiquidazioneDefinitiva (presentazione : Option Data) (termine : Data) : Data :=
  presentazione.getD termine

/-- @fonte dpr_322_1998 5-ter 5
For the curator or administrator, except as provided in c. 1, the terms
pending at the opening of the succession and those beginning before he takes
office «sono sospesi fino a tale data e sono prorogati di 6 mesi». A term
running from `inizio` to `scadenza`: the days between the later of opening
and start, and the taking of office, are added, then six months. -/
def terminePerCuratore (inizio scadenza apertura assunzione : Data) : Data :=
  let pendente := inizio.leB apertura && apertura.leB scadenza
  let iniziatoPrima := apertura.leB inizio && inizio.ltB assunzione
  if pendente || iniziatoPrima then
    let da := if inizio.leB apertura then apertura else inizio
    (scadenza.piuGiorni (assunzione.ordinale - da.ordinale)).piuMesi 6
  else scadenza

theorem curatore_esempio :
    terminePerCuratore ⟨2027, 4, 15⟩ ⟨2027, 10, 31⟩ ⟨2027, 6, 1⟩ ⟨2027, 7, 1⟩ = ⟨2028, 5, 30⟩ := by decide

end LeanLeggi.Codice.Dpr322
