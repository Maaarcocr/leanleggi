import LeanLeggi.Codice.Adempimenti.VocabolarioA
/-!
# TU adempimenti e accertamento, artt. 173–180: cooperazione amministrativa
internazionale, controlli simultanei, verifiche congiunte, comunicazione di
violazioni tributarie, scambio di informazioni UE (oggetto e definizioni)

@nonnormativo tu_adempimenti 174 1 programmatic: the administration uses advanced cooperation tools
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-- Counterpart jurisdictions. -/
inductive Giurisdizione
  | statoMembroUE
  | terzaConTrattato   -- treaty providing exchange of information / the relevant tool
  | terzaSenzaTrattato
  deriving DecidableEq, Repr

/-! ## Art. 173 — Scambio su richiesta -/

/-- @fonte tu_adempimenti 173 1
Exchange with EU authorities and third jurisdictions with an exchange treaty,
for taxes of any kind levied by or for the State and local authorities. -/
def scambioAmmesso (g : Giurisdizione) : Bool := g != .terzaSenzaTrattato

/-- @fonte tu_adempimenti 173 2
Information is gathered with the modalities and limits of income-tax
assessment. -/
def raccoltaEntroPoteriAccertamento (poteriImposteRedditi : Bool) : Bool := poteriImposteRedditi

/-- @fonte tu_adempimenti 173 3
Within the terms of EU law and applicable treaties. -/
def scambioTempestivo (richiesta risposta termine : Data) : Bool := richiesta.leB risposta && entro risposta termine

/-- @fonte tu_adempimenti 173 4
Not transmitted if revealing a trade, industrial or professional secret or
contrary to public policy; may be refused if the requester cannot give the
same kind of information. Returns (must refuse, may refuse). -/
def rifiutoScambio (segretoOOrdinePubblico richiedenteNonReciproco : Bool) : Bool × Bool :=
  (segretoOOrdinePubblico, richiedenteNonReciproco)

/-- @fonte tu_adempimenti 173 5
Information kept secret under chapters IV and VI of Directive 2011/16/EU. -/
def regimeRiservatezza : String := "direttiva 2011/16/UE capi IV e VI"

/-- @fonte tu_adempimenti 173 6
Communication to other Member States of information for income, capital, VAT
and indirect taxes is not a breach of official secrecy. -/
def violazioneSegreto (comunicazioneAStatoMembroPerAccertamento : Bool) : Bool :=
  !comunicazioneAStatoMembroPerAccertamento

/-- @fonte tu_adempimenti 173 7
The article applies, as compatible, to other forms of administrative
cooperation. -/
def art173Applicabile (scambioSuRichiesta compatibile : Bool) : Bool := scambioSuRichiesta || compatibile

/-! ## Artt. 174–175 -/

/-- @fonte tu_adempimenti 174 2
With EU Member States, Directive 2011/16/EU chapter III always applies. -/
def disciplinaCooperazioneUE : String := "direttiva 2011/16/UE capo III"

/-- @fonte tu_adempimenti 174 3
With third jurisdictions, only within applicable treaties. -/
def cooperazioneAvanzataAttivabile (g : Giurisdizione) (previstaDalTrattato : Bool) : Bool :=
  match g with
  | .statoMembroUE => true
  | .terzaConTrattato => previstaDalTrattato
  | .terzaSenzaTrattato => false

/-- @fonte tu_adempimenti 175 1
Foreign officials may be authorised to be present in Italy (EU, or third
jurisdictions with a permitting treaty). -/
def presenzaAutorizzabile (g : Giurisdizione) : Bool := g != .terzaSenzaTrattato

/-- @fonte tu_adempimenti 175 2
Presence and participation (also electronic) of EU officials: Directive art.
11, or specific arrangements with third jurisdictions. -/
def basePresenza (g : Giurisdizione) : Option String :=
  match g with
  | .statoMembroUE => some "art. 11 direttiva 2011/16/UE"
  | .terzaConTrattato => some "intese specifiche"
  | .terzaSenzaTrattato => none

/-- @fonte tu_adempimenti 175 3
In the presence of Italian coordinating officials, foreign officials may ask
for data and examine documents, subject to reciprocity and agreement. -/
def funzionarioEsteroPuoChiedere (presenzaFunzionarioItaliano reciprocita accordo : Bool) : Bool :=
  presenzaFunzionarioItaliano && reciprocita && accordo

/-- @fonte tu_adempimenti 175 4
Italian officials use directly the information exchanged in investigations
abroad. -/
def informazioneUtilizzabile (scambiataInIndagineEstera : Bool) : Bool := scambiataInIndagineEstera

/-! ## Art. 176 — Controlli simultanei -/

/-- @fonte tu_adempimenti 176 1
Simultaneous controls with other Member States, each in its territory, when
of common or complementary interest and more effective than a single one. -/
def controlloSimultaneoAmmesso (interesseComune piuEfficace : Bool) : Bool := interesseComune && piuEfficace

/-- @fonte tu_adempimenti 176 2
The administration selects cases autonomously, informing the other
authorities with reasons, information and a deadline. -/
structure PropostaSimultaneo where
  motivi : Bool
  informazioni : Bool
  termine : Option Data

def propostaRegolare (p : PropostaSimultaneo) : Bool := p.termine.isSome

/-- @fonte tu_adempimenti 176 3
On a foreign proposal, acceptance or reasoned refusal «entro sessanta giorni».
-/
def rispostaPropostaTempestiva (ricevimento risposta : Data) (rifiuto motivato : Bool) : Bool :=
  entroGiorni ricevimento risposta 60 && (!rifiuto || motivato)

/-- @fonte tu_adempimenti 176 4
On acceptance, a representative is designated to direct and coordinate. -/
def rappresentanteDesignato (adesione designato : Bool) : Bool := !adesione || designato

/-- @fonte tu_adempimenti 176 5
Also with third jurisdictions under a permitting treaty, with their agreement;
cc. 2–4 apply. -/
def controlloSimultaneoTerzi (g : Giurisdizione) (adesioneEstera interesseComune piuEfficace : Bool) : Bool :=
  g == .terzaConTrattato && adesioneEstera && controlloSimultaneoAmmesso interesseComune piuEfficace

/-! ## Art. 177 — Verifiche congiunte -/

/-- @fonte tu_adempimenti 177 1
The administration may request a joint audit with one or more Member States
when there is common or complementary interest. -/
def richiestaVerificaCongiunta (interesseComune : Bool) : Bool := interesseComune

/-- @fonte tu_adempimenti 177 2
Reply to foreign proposals within 60 days, reasons for refusal. -/
def rispostaVerificaTempestiva := rispostaPropostaTempestiva

/-- @fonte tu_adempimenti 177 3
Conducted under the law of the State where the activity takes place; foreign
officials cannot exceed the powers of their own law. -/
def poteriFunzionarioEstero (poteriLeggeNazionale poteriLeggeLuogo : Nat) : Nat :=
  min poteriLeggeNazionale poteriLeggeLuogo

/-- @fonte tu_adempimenti 177 4 a
Foreign officials may ask for data and examine documents with Italian ones. -/
def misura177a : String := "richiesta dati ed esame documenti da parte dei funzionari esteri"
/-- @fonte tu_adempimenti 177 4 b
Evidence assessed (also on admissibility) as in ordinary audits. -/
def provaAmmissibile (ammissibileInVerificaOrdinaria : Bool) : Bool := ammissibileInVerificaOrdinaria
/-- @fonte tu_adempimenti 177 4 c
Audited persons have rights and duties as in ordinary audits. -/
def dirittiNellaVerificaCongiunta (dirittiVerificaOrdinaria : List String) : List String := dirittiVerificaOrdinaria

/-- @fonte tu_adempimenti 177 4
In Italy a representative directs and coordinates, ensuring a)–c). -/
def misureVerificaInItalia : List String := [misura177a, "valutazione prove", "diritti equiparati"]

/-- @fonte tu_adempimenti 177 5
Final report; outcome notified by processo verbale «entro sessanta giorni
dall'emissione della relazione», with a copy of the report. -/
def notificaEsitoTempestiva (relazione notifica : Data) (copiaRelazione : Bool) : Bool :=
  copiaRelazione && entroGiorni relazione notifica 60

/-- @fonte tu_adempimenti 177 6
With third jurisdictions, by specific arrangements under a permitting treaty;
cc. 3–5 apply. -/
def verificaCongiuntaTerzi (g : Giurisdizione) (intesa : Bool) : Bool := g == .terzaConTrattato && intesa

/-! ## Art. 178 — Comunicazione di violazioni tributarie -/

/-- Bodies bound by art. 178. -/
inductive OrganoArt178
  | ispettivoOVigilanza | giurisdizionale | poliziaGiudiziaria (autorizzata : Bool) | altro
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 178 1
Inspecting and supervisory bodies, courts (prosecuting and judging) and,
with authorisation, judicial police who learn in office of facts that may be
tax violations must communicate them to the GdF command of the place, with
documentation. Returns the recipient, if the duty arises. -/
def obbligoComunicazioneViolazione (o : OrganoArt178) (conosciutoPerFunzioni : Bool) : Option Destinatario :=
  let obbligato := match o with
    | .ispettivoOVigilanza | .giurisdizionale => true
    | .poliziaGiudiziaria a => a
    | .altro => false
  if obbligato && conosciutoPerFunzioni then some .guardiaDiFinanza else none

/-! ## Art. 179 — Ambito dello scambio UE -/

/-- @fonte tu_adempimenti 179 1
Exchange with EU authorities of foreseeably relevant information on the c. 3
taxes. -/
def informazioneScambiabile (prevedibilmentePertinente impostaC3 : Bool) : Bool :=
  prevedibilmentePertinente && impostaC3

/-- @fonte tu_adempimenti 179 2
Criminal judicial assistance and wider treaty cooperation are unaffected. -/
def cooperazioneApplicabile (regoleSezione accordoPiuAmpio : Bool) : Bool := regoleSezione || accordoPiuAmpio

/-- Kinds of levy for c. 3/c. 5. -/
inductive Prelievo
  | impostaGenerica | contributoPrevidenziale | iva | daziDoganali | accise
  | dirittoCertificato | tassaContrattuale
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 179 3
Taxes of any kind levied by or for the State and territorial bodies. -/
def impostaInAmbito (p : Prelievo) : Bool := p == .impostaGenerica

/-- @fonte tu_adempimenti 179 4
Levied within the territory where the Treaties apply (TEU art. 52). -/
def territorioApplicabile (nelTerritorioTrattati : Bool) : Bool := nelTerritorioTrattati

/-- @fonte tu_adempimenti 179 5 a
Excluded: compulsory social-security contributions. -/
def escluso179a (p : Prelievo) : Bool := p == .contributoPrevidenziale
/-- @fonte tu_adempimenti 179 5 b
Excluded: VAT, customs duties, excise. -/
def escluso179b (p : Prelievo) : Bool := p == .iva || p == .daziDoganali || p == .accise
/-- @fonte tu_adempimenti 179 5 c
Excluded: fees for certificates and documents. -/
def escluso179c (p : Prelievo) : Bool := p == .dirittoCertificato
/-- @fonte tu_adempimenti 179 5 d
Excluded: contractual charges for public services. -/
def escluso179d (p : Prelievo) : Bool := p == .tassaContrattuale

/-- @fonte tu_adempimenti 179 5
The section does not apply to a)–d). -/
def sezioneApplicabileA (p : Prelievo) (territorio : Bool) : Bool :=
  !(escluso179a p || escluso179b p || escluso179c p || escluso179d p) && impostaInAmbito p && territorioApplicabile territorio

/-! ## Art. 180 — Definizioni -/

/-- @fonte tu_adempimenti 180 1 a
«Autorita' competente»: the authority designated by the State or, by
delegation, the central liaison office. -/
def autoritaCompetente180 (delegaUfficioCentrale : Bool) : String :=
  if delegaUfficioCentrale then "ufficio centrale di collegamento" else "Autorita' designata"
/-- @fonte tu_adempimenti 180 1 b
«ufficio centrale di collegamento»: main contact office for cooperation. -/
def ufficioCentrale : String := "ufficio centrale di collegamento"
/-- @fonte tu_adempimenti 180 1 c
«servizio di collegamento»: other office designated for direct exchanges. -/
def servizioCollegamento (designatoScambiDiretti nonCentrale : Bool) : Bool := designatoScambiDiretti && nonCentrale
/-- @fonte tu_adempimenti 180 1 d
«funzionario competente»: official authorised to exchange directly. -/
def funzionarioCompetente (autorizzato : Bool) : Bool := autorizzato

/-- Role of an office in a request. -/
inductive RuoloUfficio | richiedente | interpellata deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 180 1 e
«Autorita' richiedente»: central office or liaison service making a request. -/
def ruoloE : RuoloUfficio := .richiedente
/-- @fonte tu_adempimenti 180 1 f
«Autorita' interpellata»: central office or liaison service receiving it. -/
def ruoloF : RuoloUfficio := .interpellata
/-- @fonte tu_adempimenti 180 1 g
«indagine amministrativa»: controls, checks and actions to ensure correct
application of tax law. -/
def indagineAmministrativa (finalitaCorrettaApplicazione : Bool) : Bool := finalitaCorrettaApplicazione

/-- @fonte tu_adempimenti 180 1 h
«persona»: 1) natural person; 2) legal person or, where provided, association
with capacity but no personality; 3) any other legal arrangement holding or
managing assets subject to an art. 179 c. 3 tax. -/
inductive Persona180
  | personaFisica
  | personaGiuridicaOAssociazione
  | altroIstitutoConBeniTassati
  deriving DecidableEq, Repr

/-- Sources of a cross-border ruling. -/
inductive FonteRuling
  | accordoArt115NonTP           -- 1)
  | accordoPatentBox             -- 2) L. 190/2014 c. 37–45, cross-border
  | interpelloArt11AC            -- 3) L. 212/2000 art. 11 c. 1 a), c), cross-border
  | interpelloArt146             -- 4)
  | interpelloArt142             -- 5)
  | altroDopo23Marzo2017         -- 6)
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 180 1 i
«ruling preventivo transfrontaliero»: items 1)–6), each concerning a
cross-border operation (6: similar rulings under rules after 23 March 2017). -/
def rulingTransfrontaliero (f : FonteRuling) (operazioneTransfrontaliera : Bool) : Bool :=
  match f with
  | .accordoArt115NonTP => true
  | .altro => false
  | _ => operazioneTransfrontaliera

/-- @fonte tu_adempimenti 180 1 l
«accordo preventivo sui prezzi di trasferimento»: art. 115 c. 1 a) and b)
agreements. -/
def accordoPrezziTrasferimento (letteraAoB : Bool) : Bool := letteraAoB

/-- Parties to an operation. -/
structure ParteOperazione where
  residenteItalia : Bool
  residenteAncheAltrove : Bool
  tramiteSOEstera : Bool

/-- @fonte tu_adempimenti 180 1 m
«operazione transfrontaliera», alternatively: 1) not all parties resident in
Italy; 2) a party dual resident; 3) a party acting abroad through a PE and the
operation belongs to it; 4) a cross-border impact. -/
def operazioneTransfrontaliera (parti : List ParteOperazione) (operazioneDellaSO impattoTransfrontaliero : Bool) : Bool :=
  parti.any (fun p => !p.residenteItalia) ||
  parti.any (fun p => p.residenteItalia && p.residenteAncheAltrove) ||
  (parti.any (fun p => p.tramiteSOEstera) && operazioneDellaSO) ||
  impattoTransfrontaliero

/-- @fonte tu_adempimenti 180 1 n
«registro centrale sicuro»: Commission register for information under
Directive art. 8-bis §§ 1–2. -/
def registroCentrale : String := "registro centrale sicuro (art. 8-bis dir. 2011/16/UE)"
/-- @fonte tu_adempimenti 180 1 o
«con mezzi elettronici»: electronic processing and storage via wire, radio,
optical or other electromagnetic means. -/
def mezziElettronici (trattamentoElettronico trasmissioneElettromagnetica : Bool) : Bool :=
  trattamentoElettronico && trasmissioneElettromagnetica
/-- @fonte tu_adempimenti 180 1 p
«rete CCN»: the EU common communication network and interface. -/
def reteCCN : String := "CCN/CSI"
/-- @fonte tu_adempimenti 180 1 q
«violazione dei dati»: security breach leading to destruction, loss,
alteration or unauthorised access, disclosure or use, by intentional acts,
negligence or accidents; may affect confidentiality, availability, integrity. -/
def violazioneDati (distruzione perdita alterazione accessoNonAutorizzato : Bool) : Bool :=
  distruzione || perdita || alterazione || accessoNonAutorizzato

/-- @fonte tu_adempimenti 180 1
Definitions for the section a)–q). -/
def definizioniArt180 : List String :=
  ["Autorita' competente", "ufficio centrale di collegamento", "servizio di collegamento",
   "funzionario competente", "Autorita' richiedente", "Autorita' interpellata",
   "indagine amministrativa", "persona", "ruling preventivo transfrontaliero",
   "accordo preventivo sui prezzi di trasferimento", "operazione transfrontaliera",
   "registro centrale sicuro", "con mezzi elettronici", "rete CCN", "violazione dei dati"]

end LeanLeggi.Codice.Adempimenti
