import LeanLeggi.Codice.Adempimenti.Art109_119
/-!
# TU adempimenti e accertamento, artt. 120–129: procedura amichevole UE —
concorso di istanze, istruttoria, decisione, procedura, ricorsi, Commissione
consultiva e Commissione per la risoluzione alternativa

@nonnormativo tu_adempimenti 128 4 delegation: procedures for the national list set by ministerial decree
@nonnormativo tu_adempimenti 129 4 renvoi: operating rules decided under art. 130
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-- Legal bases for a MAP application. -/
inductive BaseIstanza | sezioneUE | convenzione90_436 | trattatoBilaterale deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 120 1
If applications are filed under several bases, only the one under this
section is followed. -/
def istanzaSeguita (basi : List BaseIstanza) : Option BaseIstanza :=
  if basi.contains .sezioneUE then some .sezioneUE else basi.head?

/-- @fonte tu_adempimenti 120 2
After withdrawal or any end of the section procedures, the person may file
under a treaty or the 90/436 Convention, on their terms. -/
def istanzaAlternativaAmmessa (proceduraSezioneCessata : Bool) : Bool := proceduraSezioneCessata

/-- @fonte tu_adempimenti 120 3
Filing ends any other pending procedure on the same issue, as of the first
receipt by any authority. -/
def altriProcedimentiTerminati (primaRicezione oggi : Data) : Bool := primaRicezione.leB oggi

/-! ## Art. 121 — Istruttoria -/

/-- @fonte tu_adempimenti 121 1
The Agency may request specific further information «entro tre mesi» from
receipt. -/
def richiestaInformazioniTempestiva (ricezioneIstanza richiesta : Data) : Bool :=
  entroMesi ricezioneIstanza richiesta 3

/-- @fonte tu_adempimenti 121 2
Reply «entro tre mesi», copying the other authorities (c. 12 persons reply to
the Agency only); deemed received by all on receipt. -/
def rispostaTempestiva (ricezioneRichiesta risposta : Data) : Bool := entroMesi ricezioneRichiesta risposta 3

/-- @fonte tu_adempimenti 121 3
Within six months of the application or of the information, the Agency may
solve the issue unilaterally; then the section procedures are not pursued. -/
def soluzioneUnilateraleTempestiva (decorrenza decisione : Data) : Bool := entroMesi decorrenza decisione 6

/-! ## Art. 122 — Decisione sull'istanza -/

/-- @fonte tu_adempimenti 122 1
Decision on acceptance or rejection «entro sei mesi» from the application or
the further information. -/
def scadenzaDecisioneIstanza (decorrenza : Data) : Data := decorrenza.piuMesi 6

/-- Grounds for rejection. -/
structure MotiviRigetto where
  informazioniMancantiOTardive : Bool   -- a)
  nessunaQuestione : Bool               -- b)
  istanzaTardiva : Bool                 -- c)
  giudicatoOConciliazione : Bool        -- d)

/-- @fonte tu_adempimenti 122 2 a
Missing information or supplementary information not sent in time. -/
def rig122a (m : MotiviRigetto) : Bool := m.informazioniMancantiOTardive
/-- @fonte tu_adempimenti 122 2 b
No disputed question. -/
def rig122b (m : MotiviRigetto) : Bool := m.nessunaQuestione
/-- @fonte tu_adempimenti 122 2 c
Application not filed within the three years of art. 119 c. 1. -/
def rig122c (m : MotiviRigetto) : Bool := m.istanzaTardiva
/-- @fonte tu_adempimenti 122 2 d
Final judgment or court settlement. -/
def rig122d (m : MotiviRigetto) : Bool := m.giudicatoOConciliazione

/-- @fonte tu_adempimenti 122 2
The application «e' rigettata» in cases a)–d). -/
def deveRigettare (m : MotiviRigetto) : Bool := rig122a m || rig122b m || rig122c m || rig122d m

/-- @fonte tu_adempimenti 122 3
A rejection must state its reasons. -/
def rigettoRegolare (motivato : Bool) : Bool := motivato

/-- Outcome of the application. -/
inductive EsitoIstanza | accolta | rigettata deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 122 4
No decision notified within the c. 1 term: «si considera accolta». -/
def esitoIstanza (decorrenza : Data) (decisione : Option (Data × EsitoIstanza)) : EsitoIstanza :=
  match decisione with
  | some (d, e) => if entro d (scadenzaDecisioneIstanza decorrenza) then e else .accolta
  | none => .accolta

/-! ## Art. 123 — Procedura amichevole -/

/-- @fonte tu_adempimenti 123 1
Resolve within two years of the last notification of acceptance. -/
def scadenzaProcedura (ultimaNotificaAccoglimento : Data) (proroga : Bool) : Data :=
  let d := ultimaNotificaAccoglimento
  { d with anno := d.anno + 2 + (if proroga then 1 else 0) }

/-- @fonte tu_adempimenti 123 2
Extension «fino a un anno» on a reasoned written request of an authority. -/
def prorogaAmmessa (richiestaScrittaMotivata : Bool) : Bool := richiestaScrittaMotivata

/-- @fonte tu_adempimenti 123 3
The Agency may request further information during the procedure. -/
def richiestaInformazioniAmmessa (ritenutaNecessaria : Bool) : Bool := ritenutaNecessaria

/-- @fonte tu_adempimenti 123 4
A final judgment or court settlement before agreement ends the procedure from
the Agency's notification to the other authorities. -/
def proceduraTerminata (giudicatoPrimaAccordo : Bool) (notifica : Option Data) (oggi : Data) : Bool :=
  giudicatoPrimaAccordo && notifica.any (fun n => n.leB oggi)

/-- @fonte tu_adempimenti 123 5
The decision is communicated «entro trenta giorni» from the agreement; if no
agreement in time, the general reasons are communicated. -/
def comunicazioneDecisioneTempestiva (accordo comunicazione : Data) : Bool := entroGiorni accordo comunicazione 30

/-- @fonte tu_adempimenti 123 6
If the issue came from an Italian audit already settled (also by reduced-rate
settlement), the Agency redetermines the tax up or down after the procedure. -/
def impostaRideterminata (definizioneAvvenuta : Bool) (impostaDefinita impostaDaAccordo : Euro) : Euro :=
  if definizioneAvvenuta then impostaDaAccordo else impostaDefinita

/-! ## Art. 124 — Ricorso contro il rigetto -/

/-- @fonte tu_adempimenti 124 1
Appeal to the tax court when both the Agency and the other authorities
rejected the application. -/
def ricorsoControRigettoAmmesso (rigettoItalia rigettoTuttiAltri : Bool) : Bool := rigettoItalia && rigettoTuttiAltri

/-- @fonte tu_adempimenti 124 2
No request for an advisory commission if the appeal is pending, the rejection
can still be challenged, or it was confirmed by a final judgment. -/
def richiestaCommissioneAmmessaDopoRicorso (pendente impugnabile confermato : Bool) : Bool :=
  !pendente && !impugnabile && !confermato

/-- @fonte tu_adempimenti 124 2 a
Appeal pending. -/
def preclusione124a (pendente : Bool) : Bool := pendente
/-- @fonte tu_adempimenti 124 2 b
Rejection still challengeable. -/
def preclusione124b (impugnabile : Bool) : Bool := impugnabile
/-- @fonte tu_adempimenti 124 2 c
Rejection confirmed by final decision. -/
def preclusione124c (confermato : Bool) : Bool := confermato

/-! ## Art. 125 — Richiesta di Commissione consultiva -/

/-- @fonte tu_adempimenti 125 1
Request to the Agency and the other authorities. -/
def destinatariRichiestaCommissione (soloAgenzia : Bool) : List String :=
  if soloAgenzia then ["Agenzia delle entrate"] else ["Agenzia delle entrate", "altre Autorita' competenti"]

/-- @fonte tu_adempimenti 125 2
c. 12 persons file with the Agency only; notified to others within two
months, deemed filed with all at that date. -/
def notificaRichiestaTempestiva (ricezione notifica : Data) : Bool := entroMesi ricezione notifica 2

/-- Facts on the state of the procedure. -/
structure StatoProcedura where
  rigettiAltri : Nat        -- rejections by the other authorities
  numeroAltri : Nat
  rigettoItalia : Bool
  sentenzaFavorevole : Bool
  accoltaSenzaAccordo : Bool

/-- @fonte tu_adempimenti 125 3 a
Rejected by «almeno una, ma non da tutte» the other authorities. -/
def casoCommissioneA (s : StatoProcedura) : Bool := s.rigettiAltri ≥ 1 && s.rigettiAltri < s.numeroAltri
/-- @fonte tu_adempimenti 125 3 b
Rejected by all and a court ruled for the person on appeal. -/
def casoCommissioneB (s : StatoProcedura) : Bool :=
  s.rigettoItalia && s.rigettiAltri == s.numeroAltri && s.sentenzaFavorevole
/-- @fonte tu_adempimenti 125 3 c
Accepted but no agreement within art. 123 cc. 1–2. -/
def casoCommissioneC (s : StatoProcedura) : Bool := s.accoltaSenzaAccordo

/-- @fonte tu_adempimenti 125 3
The advisory commission is set up in cases a)–c). -/
def commissioneIstituibile (s : StatoProcedura) : Bool :=
  casoCommissioneA s || casoCommissioneB s || casoCommissioneC s

/-- @fonte tu_adempimenti 125 4 a
In case 3 a): no appeal available against the rejection. -/
def cond125a (nonImpugnabile : Bool) : Bool := nonImpugnabile
/-- @fonte tu_adempimenti 125 4 b
No pending litigation. -/
def cond125b (contenziosoPendente : Bool) : Bool := !contenziosoPendente
/-- @fonte tu_adempimenti 125 4 c
Formal written waiver of appeal. -/
def cond125c (rinuncia : Bool) : Bool := rinuncia

/-- @fonte tu_adempimenti 125 4
In case a) the request is admissible «solo se» a), b) and c) hold. -/
def richiestaCasoAAmmessa (nonImpugnabile contenziosoPendente rinuncia : Bool) : Bool :=
  cond125a nonImpugnabile && cond125b contenziosoPendente && cond125c rinuncia

/-- @fonte tu_adempimenti 125 5
Written request «entro cinquanta giorni» from the art. 122 c. 1 / 123 c. 5
communication or the c. 3 b) court decision. -/
def richiestaCommissioneTempestiva (comunicazione richiesta : Data) : Bool := entroGiorni comunicazione richiesta 50

/-- @fonte tu_adempimenti 125 6
A final judgment or settlement before a 3 c) request: the Agency informs the
others of its preclusive effect. -/
def accessoPreclusoDaGiudicato (giudicatoPrimaRichiesta : Bool) : Bool := giudicatoPrimaRichiesta

/-- @fonte tu_adempimenti 125 7
Access refused if penalties were imposed for the crimes of TU sanzioni artt.
74–85 on the adjusted income. -/
def accessoRifiutatoObbligatorio (condannaArt74_85 : Bool) : Bool := condannaArt74_85

/-- @fonte tu_adempimenti 125 8
Access may be refused if there is no double taxation. -/
def accessoRifiutabile (doppiaImposizione : Bool) : Bool := !doppiaImposizione

/-! ## Art. 126 — Composizione della Commissione consultiva -/

/-- @fonte tu_adempimenti 126 1
Set up «entro centoventi giorni» from the request. -/
def scadenzaIstituzione (richiesta : Data) : Data := richiesta.piuGiorni 120

/-- Composition of an advisory commission. -/
structure Commissione where
  presidente : Bool
  rappresentantiPerAutorita : Nat
  indipendentiPerAutorita : Nat
  accordoAutorita : Bool

/-- @fonte tu_adempimenti 126 2 a
A chair. -/
def comp126a (c : Commissione) : Bool := c.presidente
/-- @fonte tu_adempimenti 126 2 b
One representative per authority (two if agreed). -/
def comp126b (c : Commissione) : Bool :=
  c.rappresentantiPerAutorita == 1 || (c.accordoAutorita && c.rappresentantiPerAutorita == 2)
/-- @fonte tu_adempimenti 126 2 c
One independent person per authority from the art. 128 list (two if agreed). -/
def comp126c (c : Commissione) : Bool :=
  c.indipendentiPerAutorita == 1 || (c.accordoAutorita && c.indipendentiPerAutorita == 2)

/-- @fonte tu_adempimenti 126 2
Regular composition. -/
def commissioneRegolare (c : Commissione) : Bool := comp126a c && comp126b c && comp126c c

/-- @fonte tu_adempimenti 126 3
Appointment rules agreed between authorities; one substitute per independent
person. -/
def sostitutiNecessari (indipendenti : Nat) : Nat := indipendenti

/-- How independent persons are appointed. -/
inductive ModoNomina | regoleConcordate | sorteggio deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 126 4
Without agreed rules: «mediante sorteggio». -/
def modoNomina (regoleConcordate : Bool) : ModoNomina :=
  if regoleConcordate then .regoleConcordate else .sorteggio

/-- Grounds for objection, c. 5. -/
structure IncompatibilitaIndipendente where
  anniDaAmministrazioneFiscale : Option Nat   -- a) years since leaving (0 = still)
  anniDaLegameSoggetto : Option Nat           -- b)
  scarsaObiettivita : Bool                    -- c)
  anniDaConsulenzaFiscale : Option Nat        -- d)
  motivoConcordato : Bool

/-- @fonte tu_adempimenti 126 5 a
Belongs or belonged to a tax administration in the three previous years. -/
def opp126a (i : IncompatibilitaIndipendente) : Bool := i.anniDaAmministrazioneFiscale.any (· < 3)
/-- @fonte tu_adempimenti 126 5 b
Holds or held a significant stake/vote, or was employee/adviser of a person
concerned, in the last five years. -/
def opp126b (i : IncompatibilitaIndipendente) : Bool := i.anniDaLegameSoggetto.any (· < 5)
/-- @fonte tu_adempimenti 126 5 c
Insufficient guarantees of objectivity. -/
def opp126c (i : IncompatibilitaIndipendente) : Bool := i.scarsaObiettivita
/-- @fonte tu_adempimenti 126 5 d
Tax adviser (or employed by one) within at least three years before. -/
def opp126d (i : IncompatibilitaIndipendente) : Bool := i.anniDaConsulenzaFiscale.any (· < 3)

/-- @fonte tu_adempimenti 126 5
The Agency may object (unless appointed by a court or national body) for an
agreed reason or a)–d). -/
def opposizioneAmmessa (i : IncompatibilitaIndipendente) (nominaGiudiziale : Bool) : Bool :=
  !nominaGiudiziale && (i.motivoConcordato || opp126a i || opp126b i || opp126c i || opp126d i)

/-- @fonte tu_adempimenti 126 6
Disclosure may be requested; for twelve months after the opinion the person
must not be in a situation that would have allowed objection. -/
def incompatibilitaSuccessivaVietata (opinione oggi : Data) : Bool := entroMesi opinione oggi 12

/-- @fonte tu_adempimenti 126 7
Representatives and independent persons appoint the chair from the list;
unless otherwise agreed, «il presidente e' un giudice». -/
def presidenteDeveEssereGiudice (diversamenteConvenuto : Bool) : Bool := !diversamenteConvenuto

/-! ## Art. 127 — Nomina giudiziale -/

/-- What the person may ask the President of the CGT di secondo grado del
Lazio. -/
inductive RicorsoNomina | istituzione | nominaIndipendenteItalia | nominaEntrambi deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 127 1
Commission not set up within 120 days: request to the President of the Lazio
second-instance tax court. -/
def ricorso127c1 (istituita : Bool) : Option RicorsoNomina := if istituita then none else some .istituzione

/-- @fonte tu_adempimenti 127 2
The Agency did not appoint an independent person and substitute. -/
def ricorso127c2 (nominatoDaAgenzia : Bool) : Option RicorsoNomina :=
  if nominatoDaAgenzia then none else some .nominaIndipendenteItalia

/-- @fonte tu_adempimenti 127 3
All authorities failed: appeal in each State for the two independent persons,
who draw the chair by lot. -/
def ricorso127c3 (tutteOmesse : Bool) : Option RicorsoNomina := if tutteOmesse then some .nominaEntrambi else none

/-- @fonte tu_adempimenti 127 4
Requests go to each State of residence (several persons) or to the defaulting
States (single person). -/
def statiRichiesta (piuSoggetti : Bool) (statiResidenza statiInadempienti : List String) : List String :=
  if piuSoggetti then statiResidenza else statiInadempienti

/-- @fonte tu_adempimenti 127 5
Only after the 120 days of art. 126 c. 1 and «entro trenta giorni» from then. -/
def ricorsoNominaTempestivo (richiesta ricorso : Data) : Bool :=
  let fine := scadenzaIstituzione richiesta
  fine.ltB ricorso && entroGiorni fine ricorso 30

/-- @fonte tu_adempimenti 127 6
The President decides by order open to complaint (TU giustizia art. 76); the
court notifies it and informs the Agency. -/
def rimedioControNomina : String := "reclamo ai sensi dell'art. 76 TU giustizia tributaria"

/-- @fonte tu_adempimenti 127 7
Otherwise, c.p.c. rules on appointing arbitrators (Book IV, Title VIII) apply
as compatible. -/
def normeSuppletive : String := "c.p.c. libro IV titolo VIII (nomina degli arbitri)"

/-! ## Art. 128 — Elenco -/

/-- @fonte tu_adempimenti 128 1
The list comprises all independent persons appointed by Member States. -/
def elenco (nominePerStato : List (List String)) : List String := nominePerStato.foldl (· ++ ·) []

/-- @fonte tu_adempimenti 128 2
The Ministry appoints «almeno tre persone» competent and independent. -/
def nomineItaliaSufficienti (nominati : Nat) : Bool := nominati ≥ 3

/-- @fonte tu_adempimenti 128 3
Also serving ordinary judges with ≥ 5 years in supreme-court functions and tax
experience, indicated by the CSM. -/
def magistratoNominabile (anniLegittimita : Nat) (esperienzaTributaria indicatoCsm : Bool) : Bool :=
  anniLegittimita ≥ 5 && esperienzaTributaria && indicatoCsm

/-! ## Art. 129 — Commissione per la risoluzione alternativa -/

/-- @fonte tu_adempimenti 129 1
Authorities may agree an alternative commission (also a standing committee)
instead of the advisory one. -/
def tipoCommissione (accordoAlternativa : Bool) : String :=
  if accordoAlternativa then "Commissione per la risoluzione alternativa" else "Commissione consultiva"

/-- @fonte tu_adempimenti 129 2
It may differ in composition and form, but art. 126 cc. 5–6 apply. -/
def indipendenzaRichiesta (i : IncompatibilitaIndipendente) : Bool := !opposizioneAmmessa i false

/-- @fonte tu_adempimenti 129 3
It may use binding techniques, including final-offer arbitration. -/
def procedureAmmesse (alternativa : Bool) : List TipoProcedura :=
  if alternativa then [.parereIndipendente, .offertaFinale] else [.parereIndipendente]

/-- @fonte tu_adempimenti 129 5
Unless the operating rules provide otherwise, artt. 131–133 apply to it. -/
def art131_133Applicabili (deroga : Bool) : Bool := !deroga

end LeanLeggi.Codice.Adempimenti
