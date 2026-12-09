import LeanLeggi.Codice.GiustiziaTributaria.Art060_074
/-!
# TU giustizia tributaria (D.Lgs. 175/2024), artt. 75–95
Procedimento davanti alla corte di primo grado: esame preliminare,
trattazione, decisione, sentenza, sospensione, interruzione, estinzione.
-/
namespace LeanLeggi.Codice.GiustiziaTributaria
open LeanLeggi.Codice

/-- «giorni liberi» between an act on day `d` and the event on day `t`:
neither end day counts. -/
def giorniLiberi (d t : Giorno) : Int := t - d - 1

/-- Form of a measure. -/
inductive FormaProvvedimento
  | decreto | ordinanza | sentenza
  deriving DecidableEq, Repr

/-! ## Art. 75 — Esame preliminare -/

/-- Outcomes of the preliminary examination. -/
inductive EsitoPreliminare
  | inammissibilita | sospensione | interruzione | estinzione | fissazione
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 75 1
After the terms to appear, the section president declares inadmissibility
«nei casi espressamente previsti, se manifesta».
@fonte tu_giustizia_trib 75 2
He also declares suspension, interruption and extinction if their
conditions exist. -/
def esamePreliminare (terminiScaduti inammissibilitaManifesta sosp interr estinz : Bool) : EsitoPreliminare :=
  if !terminiScaduti then .fissazione
  else if inammissibilitaManifesta then .inammissibilita
  else if estinz then .estinzione
  else if interr then .interruzione
  else if sosp then .sospensione
  else .fissazione

/-- @fonte tu_giustizia_trib 75 3
These measures take the form of a decree subject to complaint to the court. -/
def formaPreliminare (_e : EsitoPreliminare) : FormaProvvedimento := .decreto

/-! ## Art. 76 — Reclamo -/

/-- @fonte tu_giustizia_trib 76 1
Complaint served on the other parties «entro il termine perentorio di giorni
trenta dalla loro comunicazione». -/
def reclamoNotificatoInTempo (comunicazione notifica : Giorno) : Bool := decide (notifica ≤ comunicazione + 30)

/-- @fonte tu_giustizia_trib 76 2
Filing within 15 days of the last service, on pain of inadmissibility raised
ex officio. -/
def reclamoDepositatoInTempo (ultimaNotifica deposito : Giorno) : Bool := decide (deposito ≤ ultimaNotifica + 15)

/-- @fonte tu_giustizia_trib 76 3
Other parties may file briefs within the following 15 days from service. -/
def memorieReclamoInTempo (notifica memoria : Giorno) : Bool := decide (memoria ≤ notifica + 15)

/-- @fonte tu_giustizia_trib 76 4
Once the terms expire the court decides at once in chamber. -/
def decisioneReclamoPossibile (notifica oggi : Giorno) : Bool := decide (oggi > notifica + 15)

/-- @fonte tu_giustizia_trib 76 5
Judgment if it declares inadmissibility or extinction; otherwise an
unappealable order with directions to continue. -/
def formaDecisioneReclamo (inammissibilitaOEstinzione : Bool) : FormaProvvedimento :=
  if inammissibilitaOEstinzione then .sentenza else .ordinanza

/-! ## Art. 77 — Riunione -/

/-- @fonte tu_giustizia_trib 77 1
At any time the section president joins, by decree, appeals with the same
object or connected. -/
def riunibili (stessoOggetto connessi stessaSezione : Bool) : Bool := (stessoOggetto || connessi) && stessaSezione

/-- @fonte tu_giustizia_trib 77 2
Across sections, the court president designates by decree the section. -/
def organoRiunione (stessaSezione : Bool) (g : Grado) : Organo :=
  if stessaSezione then .presidenteSezione else .presidenteCorte g

/-- @fonte tu_giustizia_trib 77 3
Separation by reasoned order if joining delays or burdens the cases. -/
def separazioneAmmessa (ritardaOAggrava : Bool) : Bool := ritardaOAggrava

/-! ## Art. 78 — Relatore e data -/

/-- @fonte tu_giustizia_trib 78 1
Unless he adopts art. 75 measures, after the terms to appear the president
fixes the hearing and appoints the rapporteur. -/
def fissazionePossibile (terminiCostituzioneScaduti provvedimentoArt75 : Bool) : Bool :=
  terminiCostituzioneScaduti && !provvedimentoArt75

/-- Kind of reserved hearing. -/
inductive UdienzaRiservata
  | grandiImporti | societaPersonalitaGiuridicaOAbusoDiritto | ordinaria
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 78 2
At least one hearing a month per section for disputes where taxes plus
surcharges and penalties are «non … inferiore ad euro 51.645,69»; another
for companies with legal personality and art. 10-bis L. 212/2000 (abuse). -/
def udienzaRiservata (tributiESanzioni : Euro) (societaPG abusoDiritto : Bool) : UdienzaRiservata :=
  if tributiESanzioni ≥ 5164569 then .grandiImporti
  else if societaPG || abusoDiritto then .societaPersonalitaGiuridicaOAbusoDiritto
  else .ordinaria

/-! ## Art. 79 — Avviso di trattazione -/

/-- @fonte tu_giustizia_trib 79 1
Notice of the date «almeno trenta giorni liberi prima». -/
def avvisoTrattazioneTempestivo (avviso trattazione : Giorno) : Bool :=
  decide (giorniLiberi avviso trattazione ≥ 30)

/-- @fonte tu_giustizia_trib 79 2
Same notice when the president postpones for justified impediment of the
rapporteur (not replaceable) or a party, or service needs. -/
def nuovoAvvisoDovuto (rinvioPresidenziale : Bool) : Bool := rinvioPresidenziale

theorem avviso_31 : avvisoTrattazioneTempestivo 0 31 = true := by decide
theorem avviso_30 : avvisoTrattazioneTempestivo 0 30 = false := by decide

/-! ## Art. 80 — Documenti e memorie -/

/-- @fonte tu_giustizia_trib 80 1
Documents «fino a venti giorni liberi prima». -/
def documentiTempestivi (deposito trattazione : Giorno) : Bool := decide (giorniLiberi deposito trattazione ≥ 20)

/-- @fonte tu_giustizia_trib 80 2
Briefs «fino a dieci giorni liberi prima». -/
def memorieIllustrativeTempestive (deposito trattazione : Giorno) : Bool := decide (giorniLiberi deposito trattazione ≥ 10)

/-- @fonte tu_giustizia_trib 80 3
Only in chamber hearings, short written replies «fino a cinque giorni liberi
prima». -/
def replicheAmmesse (cameraDiConsiglio : Bool) (deposito trattazione : Giorno) : Bool :=
  cameraDiConsiglio && decide (giorniLiberi deposito trattazione ≥ 5)

/-! ## Artt. 81–83 — Trattazione -/

/-- Hearing modes. -/
inductive ModoTrattazione
  | cameraDiConsiglio | pubblicaInPresenza | pubblicaDaRemoto
  deriving DecidableEq, Repr

/-- A party's request for a public hearing. -/
inductive RichiestaUdienza
  | nessuna | presenza | remoto
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 81 1
Chamber unless a party asks for a public hearing (in person or remote) by a
request served within the art. 80 c. 2 term and filed with proof; if one
asks in person and another remote, in person (the latter may still connect);
judges and staff are then present. -/
def modoTrattazione (richieste : List RichiestaUdienza) : ModoTrattazione :=
  if richieste.contains .presenza then .pubblicaInPresenza
  else if richieste.contains .remoto then .pubblicaDaRemoto
  else .cameraDiConsiglio

/-- @fonte tu_giustizia_trib 81 1 -/
def istanzaUdienzaTempestiva (notifica trattazione : Giorno) (provaDepositata : Bool) : Bool :=
  memorieIllustrativeTempestive notifica trattazione && provaDepositata

/-- @fonte tu_giustizia_trib 81 2
In chamber the rapporteur reports «senza la presenza delle parti». -/
def partiPresentiInCamera : Bool := false

/-- @fonte tu_giustizia_trib 81 3
The secretary minutes the chamber hearing.
@fonte tu_giustizia_trib 82 2
The secretary minutes the public hearing. -/
def verbalizzante : String := "segretario"

/-- @fonte tu_giustizia_trib 82 1
At the public hearing the rapporteur reports, then the president admits the
parties present to discussion. -/
def ordineUdienzaPubblica : List String := ["relazione", "discussione delle parti presenti"]

/-- @fonte tu_giustizia_trib 82 3
Postponement to a fixed hearing on request when timely defence is made
particularly difficult by others' documents or questions; art. 79 c. 2
notice unless ordered at the hearing with all parties present. -/
def differimentoAmmesso (istanza difesaParticolarmenteDifficile : Bool) : Bool := istanza && difesaParticolarmenteDifficile

/-- @fonte tu_giustizia_trib 82 3 -/
def avvisoDifferimentoDovuto (inUdienzaTuttiPresenti : Bool) : Bool := !inUdienzaTuttiPresenti

/-- @fonte tu_giustizia_trib 83 1
Remote participation: requested in the appeal, first defence or a request
served within the art. 80 c. 2 term; connection notice at least three days
before; decisions deemed taken in the comune of the court; the place of
connection is a courtroom. -/
def avvisoCollegamentoTempestivo (avviso udienza : Giorno) : Bool := decide (avviso + 3 ≤ udienza)

/-- @fonte tu_giustizia_trib 83 1 -/
def richiestaRemotoValida (nelRicorsoOPrimoAtto : Bool) (istanza : Option Giorno) (trattazione : Giorno) : Bool :=
  nelRicorsoOPrimoAtto || match istanza with
    | some d => memorieIllustrativeTempestive d trattazione
    | none => false

/-- @fonte tu_giustizia_trib 83 1 -/
def luogoDecisioneRemota (comuneSedeUfficio : String) : String := comuneSedeUfficio

/-! ## Art. 84 — Deliberazioni -/

/-- @fonte tu_giustizia_trib 84 1
Secret deliberation right after discussion; the president reads the
operative part at once, or the court reserves its filing and communication
«entro il termine perentorio dei successivi sette giorni». -/
def dispositivoTempestivo (deliberazione depositoDispositivo : Giorno) (letturaImmediata : Bool) : Bool :=
  letturaImmediata || decide (depositoDispositivo ≤ deliberazione + 7)

/-- @fonte tu_giustizia_trib 84 2
Deliberation may be postponed «di non oltre trenta giorni». -/
def rinvioDeliberazioneAmmesso (giorni : Nat) : Bool := decide (giorni ≤ 30)

/-- @fonte tu_giustizia_trib 84 3
Artt. 276 ff. c.p.c. apply, but non-final or partial judgments are not
admitted. -/
def sentenzaAmmessa (definitiva suTutteLeDomande : Bool) : Bool := definitiva && suTutteLeDomande

/-! ## Art. 85 — Contenuto della sentenza -/

/-- @fonte tu_giustizia_trib 85 1
«in nome del popolo italiano … intestata alla Repubblica italiana». -/
def intestazioneSentenza : String × String := ("Repubblica italiana", "in nome del popolo italiano")

/-- Judgment contents. -/
structure Sentenza where
  composizionePartiDifensori : Bool   -- a)
  svolgimentoProcesso : Bool          -- b)
  richieste : Bool                    -- c)
  motivi : Bool                       -- d)
  dispositivo : Bool                  -- e)
  dataDeliberazione : Bool            -- c. 3
  firmaPresidente : Bool              -- c. 3
  firmaEstensore : Bool               -- c. 3

/-- @fonte tu_giustizia_trib 85 2
Contents a)–e). -/
def contenutoSentenzaCompleto (s : Sentenza) : Bool :=
  s.composizionePartiDifensori && s.svolgimentoProcesso && s.richieste && s.motivi && s.dispositivo

/-- @fonte tu_giustizia_trib 85 3
Date of deliberation, signatures of president and drafter. -/
def sentenzaFormalmenteCompleta (s : Sentenza) : Bool :=
  contenutoSentenzaCompleto s && s.dataDeliberazione && s.firmaPresidente && s.firmaEstensore

/-! ## Artt. 86–87 — Pubblicazione, copie, notificazione -/

/-- @fonte tu_giustizia_trib 86 1
Published by online filing «entro trenta giorni dalla data della
deliberazione»; the secretary signs, dates and communicates «entro tre giorni
dal deposito». -/
def pubblicazioneTempestiva (deliberazione deposito comunicazione : Giorno) : Bool :=
  decide (deposito ≤ deliberazione + 30) && decide (comunicazione ≤ deposito + 3)

/-- @fonte tu_giustizia_trib 87 1
Certified copies issued «entro cinque giorni dalla richiesta», costs paid. -/
def copieTempestive (richiesta rilascio : Giorno) : Bool := decide (rilascio ≤ richiesta + 5)

/-- @fonte tu_giustizia_trib 87 2
Parties serve the judgment themselves under art. 60, filing the served
original or certified copy within the next thirty days. -/
def depositoNotificaSentenzaTempestivo (notifica deposito : Giorno) : Bool := decide (deposito ≤ notifica + 30)

/-- Term regime for appeal. -/
inductive TermineImpugnazione
  | breve | lungoArt327
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 87 3
If nobody serves the judgment, art. 327 c. 1 c.p.c. (long term) applies,
except for a non-appearing party who proves it did not know of the case
because service of the appeal and the hearing notice were null. -/
def regimeTermine (notificata : Bool) (contumaceIgnaroPerNullita : Bool) : Option TermineImpugnazione :=
  if notificata then some .breve
  else if contumaceIgnaroPerNullita then none
  else some .lungoArt327

/-! ## Art. 88 — Sospensione -/

/-- Grounds for suspension. -/
structure FattiSospensione where
  querelaDiFalso : Bool := false
  pregiudizialeStatoCapacita : Bool := false   -- other than capacity to sue
  pregiudizialeTributaria : Bool := false
  /-- a) MAP under treaties / 90/436/CEE with conforming request of the parties -/
  mapConvenzioniRichiestaConforme : Bool := false
  /-- b) MAP under directive 2017/1852 on the taxpayer's request -/
  mapDirettivaRichiestaContribuente : Bool := false

/-- @fonte tu_giustizia_trib 88 1
Suspended on forgery complaint or a preliminary question on status or
capacity of persons (other than capacity to sue).
@fonte tu_giustizia_trib 88 2
Also whenever the decision depends on another tax dispute.
@fonte tu_giustizia_trib 88 3
Also a) MAP under treaties on conforming request of the parties; b) MAP under
directive 2017/1852 on the taxpayer's request. -/
def processoSospeso (f : FattiSospensione) : Bool :=
  f.querelaDiFalso || f.pregiudizialeStatoCapacita || f.pregiudizialeTributaria ||
  f.mapConvenzioniRichiestaConforme || f.mapDirettivaRichiestaContribuente

/-! ## Art. 89 — Interruzione -/

/-- Interrupting events. -/
inductive EventoInterruttivo
  | a_morteOIncapacitaParte (parteUfficio : Bool)
  | a_cessazioneRappresentanza (parteUfficio : Bool)
  | b_morteRadiazioneSospensioneDifensore
  deriving DecidableEq, Repr

/-- @fonte tu_giustizia_trib 89 1
Interruption after the appeal for a) death, loss of capacity of a party
other than the tax office, or of its representative, or end of
representation; b) death, striking-off or suspension of counsel. -/
def interrompe : EventoInterruttivo → Bool
  | .a_morteOIncapacitaParte u | .a_cessazioneRappresentanza u => !u
  | .b_morteRadiazioneSospensioneDifensore => true

/-- @fonte tu_giustizia_trib 89 2
Effective at the event if the party acts personally and in b); otherwise when
declared at the hearing or communicated in writing by counsel. -/
def momentoInterruzione (e : EventoInterruttivo) (personalmente : Bool) (evento : Giorno)
    (dichiarazione : Option Giorno) : Option Giorno :=
  match e with
  | .b_morteRadiazioneSospensioneDifensore => some evento
  | _ => if personalmente then some evento else dichiarazione

/-- @fonte tu_giustizia_trib 89 3
Events after the last day for briefs (chamber) or after the close of the
public discussion have no effect. -/
def eventoRilevante (evento ultimoTermine : Giorno) : Bool := decide (evento ≤ ultimoTermine)

/-- @fonte tu_giustizia_trib 89 4
An a) event during the term to appeal extends it by six months from the
event (plus the summer suspension of L. 742/1969). Returns the new deadline
in days given the original one.
@parziale six months approximated as 180 days; the L. 742/1969 summer
suspension is not added -/
def termineProrogato (scadenza evento : Giorno) (eventoA : Bool) : Giorno :=
  if eventoA && evento ≤ scadenza then max scadenza (evento + 180) else scadenza

/-! ## Artt. 90–92 — Provvedimenti, effetti, ripresa -/

/-- @fonte tu_giustizia_trib 90 1
Suspension ordered / interruption declared by the section president by
decree or by the court by order. -/
def formaSospensione (dalPresidente : Bool) : FormaProvvedimento :=
  if dalPresidente then .decreto else .ordinanza

/-- @fonte tu_giustizia_trib 90 2
The president's decree is subject to art. 76 complaint. -/
def reclamabile (f : FormaProvvedimento) : Bool := f == .decreto

/-- @fonte tu_giustizia_trib 91 1
No procedural act during suspension or interruption. -/
def attoAmmesso (sospesoOInterrotto : Bool) : Bool := !sospesoOInterrotto

/-- @fonte tu_giustizia_trib 91 2
Running terms are interrupted and start again from the art. 92 request.
Days left of a term `durata` that started at `inizio`, when resumed at
`istanza`: the whole term again. -/
def nuovaScadenza (durata : Int) (istanza : Giorno) : Giorno := istanza + durata

/-- @fonte tu_giustizia_trib 92 1
After the cause of suspension ends, the case continues if a party files a
request within six months; otherwise (art. 94) it lapses.
@fonte tu_giustizia_trib 92 2
After interruption, within six months of its declaration, by the affected
party, successors or any other party. -/
def ripresaTempestiva (cessazioneCausa istanza : Mese) : Bool :=
  decide (istanza.indice ≤ (cessazioneCausa.piu 6).indice)

/-- @fonte tu_giustizia_trib 92 3
Notice to the affected party or successors personally; within one year of
death, to the heirs collectively at the elected domicile or declared
residence. -/
def comunicazioneErediCollettiva (morte comunicazione : Giorno) : Bool := decide (comunicazione ≤ morte + 365)

/-! ## Art. 93 — Rinuncia -/

/-- @fonte tu_giustizia_trib 93 1
«Il processo si estingue per rinuncia al ricorso» (if effective, c. 3).
@fonte tu_giustizia_trib 93 3
No effect unless accepted by parties with actual interest in continuing.
@fonte tu_giustizia_trib 93 4
Signed by the parties personally or special attorneys and counsel, filed.
@fonte tu_giustizia_trib 93 5
If regular, extinction is declared. -/
def estintoPerRinuncia (rinuncia firmataRegolarmente depositata : Bool) (accettazioni : List (Bool × Bool)) : Bool :=
  -- accettazioni: (interesse effettivo, accettato)
  rinuncia && firmataRegolarmente && depositata && accettazioni.all (fun (i, a) => !i || a)

/-- @fonte tu_giustizia_trib 93 2
The renouncing appellant repays costs unless otherwise agreed; liquidated by
unappealable order. -/
def speseRinuncia (spese : Euro) (accordoDiverso : Option Euro) : Euro := accordoDiverso.getD spese

/-! ## Art. 94 — Inattività -/

/-- @fonte tu_giustizia_trib 94 1
Extinction when the party bound to continue, resume or integrate fails to do
so within the peremptory term. -/
def estintoPerInattivita (termine : Giorno) (atto : Option Giorno) : Bool :=
  match atto with
  | some a => decide (a > termine)
  | none => true

/-- @fonte tu_giustizia_trib 94 2
Costs stay with those who advanced them. -/
def speseEstinzioneInattivita (anticipate : Euro) : Euro := anticipate

/-- @fonte tu_giustizia_trib 94 3
Raised also ex officio «solo nel grado di giudizio in cui si verifica»; acts
done become ineffective. -/
def estinzioneRilevabile (gradoEvento gradoAttuale : Grado) : Bool := gradoEvento == gradoAttuale

/-- @fonte tu_giustizia_trib 94 4
Declared by the section president by decree (complaint under art. 76) or by
the court by judgment. -/
def formaEstinzione (dalPresidente : Bool) : FormaProvvedimento :=
  if dalPresidente then .decreto else .sentenza

/-! ## Art. 95 — Cessazione della materia del contendere -/

/-- @fonte tu_giustizia_trib 95 1
Extinction, in whole or part, for statutory settlements and any other end of
the matter in dispute. -/
def estintoPerCessazione (definizioneAgevolata altraCessazione : Bool) : Bool :=
  definizioneAgevolata || altraCessazione

/-- @fonte tu_giustizia_trib 95 2
Declared by presidential decree (reclamabile) or by judgment. -/
def formaCessazione (dalPresidente : Bool) : FormaProvvedimento := formaEstinzione dalPresidente

/-- @fonte tu_giustizia_trib 95 3
In statutory settlements costs stay with whoever advanced them. -/
def speseCessazione (definizioneAgevolata : Bool) (anticipate liquidate : Euro) : Euro :=
  if definizioneAgevolata then anticipate else liquidate

end LeanLeggi.Codice.GiustiziaTributaria
