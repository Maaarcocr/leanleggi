import LeanLeggi.Codice.Adempimenti.Art201_209
/-!
# TU adempimenti — Allegato 2 (art. 202)
The hallmarks («elementi distintivi», art. 202 c. 1 f)) of reportable
cross-border arrangements (DAC6).

Item numbering: `<categoria>.<numero>[.<lettera>[.<numero>]]` as in the text
(e.g. `C.1.b.2`). A hallmark is the numbered entry (A.1 … E.3); its lettere
are the alternative (A.2, C.1, D.1) or cumulative (D.2, E.2) conditions.

Categories A and B are headed «collegati al criterio del vantaggio
principale»: they count only when that test is met. The TU does not define
the test (art. 202 c. 1 i) defines «vantaggio fiscale»; art. 205 c. 2
delegates to a decree «i criteri in base ai quali verificare quando i
suddetti meccanismi sono diretti ad ottenere un vantaggio fiscale»): whether
it is met is an input.
-/
namespace LeanLeggi.Codice.Adempimenti.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.Adempimenti.ParteB

/-- The hallmarks of Allegato 2. -/
inductive ElementoDistintivo
  | A1 | A2 | A3 | B1 | B2 | B3 | C1 | C2 | C3 | C4 | D1 | D2 | E1 | E2 | E3
  deriving DecidableEq, Repr

def elementiDistintivi : List ElementoDistintivo :=
  [.A1, .A2, .A3, .B1, .B2, .B3, .C1, .C2, .C3, .C4, .D1, .D2, .E1, .E2, .E3]

/-- The hallmark's number as written in the annex (used for
`Schema.elementiDistintivi`). -/
def ElementoDistintivo.nome : ElementoDistintivo → String
  | .A1 => "A.1" | .A2 => "A.2" | .A3 => "A.3" | .B1 => "B.1" | .B2 => "B.2" | .B3 => "B.3"
  | .C1 => "C.1" | .C2 => "C.2" | .C3 => "C.3" | .C4 => "C.4" | .D1 => "D.1" | .D2 => "D.2"
  | .E1 => "E.1" | .E2 => "E.2" | .E3 => "E.3"

/-- Facts about the recipient of a deductible cross-border payment (C.1). -/
structure DestinatarioPagamento where
  /-- resident for tax purposes in some jurisdiction -/
  residenteInQualcheGiurisdizione : Bool
  /-- that jurisdiction imposes no corporate tax or one at a rate of zero or
  almost zero -/
  impostaSocietaZeroOQuasi : Bool := false
  /-- that jurisdiction is on a list of non-cooperative third-country
  jurisdictions assessed by the Member States or within the OECD -/
  giurisdizioneNonCooperativa : Bool := false
  /-- the payment is fully exempt there -/
  esenzioneTotale : Bool := false
  /-- the payment benefits from a preferential regime there -/
  regimePreferenziale : Bool := false
  deriving DecidableEq, Repr

/-- Facts about an arrangement relevant to the hallmarks. Every field is a
fact about the arrangement as described in the annex. -/
structure Meccanismo where
  /-- the main benefit test is met (decree of art. 205 c. 2) -/
  criterioVantaggioPrincipale : Bool := false
  -- A
  condizioneRiservatezza : Bool := false
  commissioneSuEntitaVantaggio : Bool := false
  commissioneSuVantaggioConseguito : Bool := false
  documentazioneStandardizzata : Bool := false
  -- B
  acquisizioneSocietaInPerdita : Bool := false
  interruzioneAttivitaPrincipale : Bool := false
  utilizzoPerdite : Bool := false
  conversioneRedditoTassatoMeno : Bool := false
  operazioniCircolari : Bool := false
  -- C
  pagamentoTransfrontalieroDeducibile : Bool := false
  /-- link between payer and recipient (art. 202 c. 1 e)) -/
  legamePagatoreDestinatario : Option Legame := none
  destinatario : Option DestinatarioPagamento := none
  stessoAmmortamentoPiuGiurisdizioni : Bool := false
  doppioSgravioStessoReddito : Bool := false
  trasferimentoAttiviDifferenzaSignificativa : Bool := false
  -- D
  effettoComprometteScambioConti : Bool := false
  d1a_prodottoSimileContoFinanziario : Bool := false
  d1b_trasferimentoGiurisdizioniNonVincolate : Bool := false
  d1c_riclassificazioneRedditi : Bool := false
  d1d_conversioneIstituzioneOConto : Bool := false
  d1e_soggettiEliminanoComunicazione : Bool := false
  d1f_comprometteAdeguataVerifica : Bool := false
  catenaTitolaritaNonTrasparente : Bool := false
  d2a_senzaAttivitaSostanziale : Bool := false
  d2b_giurisdizioneDiversaTitolari : Bool := false
  d2c_titolariNonIdentificabili : Bool := false
  -- E
  safeHarbourUnilaterale : Bool := false
  trasferimentoBeniImmateriali : Bool := false
  e2a_nessunaTransazioneComparabile : Bool := false
  e2b_proiezioniAltamenteIncerte : Bool := false
  trasferimentoInfragruppoFunzioniRischi : Bool := false
  /-- annual EBIT forecast of the transferor(s) in the three years after the
  transfer, and the forecast absent the transfer -/
  ebitPrevistoDopoTrasferimento : Euro := 0
  ebitPrevistoSenzaTrasferimento : Euro := 0

/-- @fonte tu_adempimenti all.2 A.1
«Un meccanismo in cui almeno un partecipante al meccanismo si impegna a
rispettare una condizione di riservatezza che puo' comportare la non
comunicazione ad altri intermediari o alle autorita' fiscali delle modalita'
con cui il meccanismo potrebbe garantire un vantaggio fiscale.» -/
def hallmarkA1 (m : Meccanismo) : Bool := m.condizioneRiservatezza

/-- @fonte tu_adempimenti all.2 A.2
«Un meccanismo in cui l'intermediario e' autorizzato a ricevere una
commissione … e tale commissione e' fissata in riferimento:
@fonte tu_adempimenti all.2 A.2.a
a) all'entita' del vantaggio fiscale derivante dal meccanismo; oppure
@fonte tu_adempimenti all.2 A.2.b
b) al fatto che dal meccanismo sia effettivamente derivato un vantaggio
fiscale», including a duty to refund the fee if the advantage is not
obtained. -/
def hallmarkA2 (m : Meccanismo) : Bool :=
  m.commissioneSuEntitaVantaggio || m.commissioneSuVantaggioConseguito

/-- @fonte tu_adempimenti all.2 A.3
«Un meccanismo che ha una documentazione e/o una struttura sostanzialmente
standardizzate ed e' a disposizione di piu' contribuenti pertinenti senza
bisogno di personalizzarne in modo sostanziale l'attuazione.» -/
def hallmarkA3 (m : Meccanismo) : Bool := m.documentazioneStandardizzata

/-- @fonte tu_adempimenti all.2 B.1
«… acquisire una societa' in perdita, interromperne l'attivita' principale e
utilizzarne le perdite per ridurre il suo debito d'imposta …» (the three
steps together). -/
def hallmarkB1 (m : Meccanismo) : Bool :=
  m.acquisizioneSocietaInPerdita && m.interruzioneAttivitaPrincipale && m.utilizzoPerdite

/-- @fonte tu_adempimenti all.2 B.2
«Un meccanismo che ha come effetto la conversione del reddito in capitale,
doni o altre categorie di reddito tassate a un livello inferiore o esenti da
imposta.» -/
def hallmarkB2 (m : Meccanismo) : Bool := m.conversioneRedditoTassatoMeno

/-- @fonte tu_adempimenti all.2 B.3
«Un meccanismo comprendente operazioni circolari che si traducono in un
«carosello» di fondi («roundtripping») …» -/
def hallmarkB3 (m : Meccanismo) : Bool := m.operazioniCircolari

/-- @fonte tu_adempimenti all.2 C.1
«Un meccanismo che prevede pagamenti transfrontalieri deducibili effettuati
tra due o piu' imprese associate, dove si verifica almeno una delle
condizioni seguenti:
@fonte tu_adempimenti all.2 C.1.a
a) il destinatario non e' residente a fini fiscali in alcuna giurisdizione;
@fonte tu_adempimenti all.2 C.1.b
b) nonostante il destinatario sia residente a fini fiscali in una
giurisdizione, quest'ultima:
@fonte tu_adempimenti all.2 C.1.b.1
1) non impone alcuna imposta sul reddito delle societa' o impone un'imposta
… il cui tasso e' pari o prossimo a zero; oppure
@fonte tu_adempimenti all.2 C.1.b.2
2) e' inserita in un elenco di giurisdizioni di paesi terzi … non
cooperative;
@fonte tu_adempimenti all.2 C.1.c
c) il pagamento beneficia di un'esenzione totale dalle imposte nella
giurisdizione in cui il destinatario e' residente a fini fiscali;
@fonte tu_adempimenti all.2 C.1.d
d) il pagamento beneficia di un regime fiscale preferenziale nella
giurisdizione in cui il destinatario e' residente a fini fiscali.»
Association is tested with art. 202 c. 1 e) (`impresaAssociata`). -/
def hallmarkC1 (m : Meccanismo) : Bool :=
  m.pagamentoTransfrontalieroDeducibile &&
  (match m.legamePagatoreDestinatario with | some l => impresaAssociata l | none => false) &&
  match m.destinatario with
  | none => false
  | some d =>
      !d.residenteInQualcheGiurisdizione ||
      (d.residenteInQualcheGiurisdizione &&
        (d.impostaSocietaZeroOQuasi || d.giurisdizioneNonCooperativa || d.esenzioneTotale ||
         d.regimePreferenziale))

/-- @fonte tu_adempimenti all.2 C.2
«Per lo stesso ammortamento sul patrimonio sono chieste detrazioni in piu'
di una giurisdizione.» -/
def hallmarkC2 (m : Meccanismo) : Bool := m.stessoAmmortamentoPiuGiurisdizioni

/-- @fonte tu_adempimenti all.2 C.3
«E' chiesto lo sgravio dalla doppia tassazione rispetto allo stesso elemento
di reddito o capitale in piu' di una giurisdizione.» -/
def hallmarkC3 (m : Meccanismo) : Bool := m.doppioSgravioStessoReddito

/-- @fonte tu_adempimenti all.2 C.4
«Esiste un meccanismo che include trasferimenti di attivi e in cui vi e' una
differenza significativa nell'importo considerato dovuto come contropartita
degli attivi nelle giurisdizioni interessate.» -/
def hallmarkC4 (m : Meccanismo) : Bool := m.trasferimentoAttiviDifferenzaSignificativa

/-- @fonte tu_adempimenti all.2 D.1
«Un meccanismo che puo' avere come effetto di compromettere l'obbligo di
comunicazione imposto dalle leggi che attuano la normativa dell'Unione o
eventuali accordi equivalenti sullo scambio automatico di informazioni sui
conti finanziari …, o che trae vantaggio dall'assenza di tale normativa o
tali accordi. Detti meccanismi includono almeno uno degli elementi
seguenti:» (read: the lettere are cases that are always included)
@fonte tu_adempimenti all.2 D.1.a
«a) l'uso di un conto, prodotto o investimento che non e' un conto
finanziario, o non appare come tale, ma ha caratteristiche sostanzialmente
simili a quelle di un contro finanziario;»
@fonte tu_adempimenti all.2 D.1.b
«b) il trasferimento di conti o attivita' finanziari in giurisdizioni che non
sono vincolate dallo scambio automatico …, o l'utilizzo di tali
giurisdizioni;»
@fonte tu_adempimenti all.2 D.1.c
«c) la riclassificazione di redditi e capitali come prodotti o pagamenti che
non sono soggetti allo scambio automatico …;»
@fonte tu_adempimenti all.2 D.1.d
«d) il trasferimento o la conversione di un'istituzione finanziaria, o di un
conto finanziario o delle relative attivita' in … non soggetti a
comunicazione …;»
@fonte tu_adempimenti all.2 D.1.e
«e) il ricorso a soggetti, meccanismi o strutture giuridici che eliminano o
hanno lo scopo di eliminare la comunicazione di informazioni su uno o piu'
titolari di conti o persone che esercitano il controllo …;»
@fonte tu_adempimenti all.2 D.1.f
«f) meccanismi che compromettono le procedure di adeguata verifica … o ne
sfruttano le debolezze …». -/
def hallmarkD1 (m : Meccanismo) : Bool :=
  m.effettoComprometteScambioConti || m.d1a_prodottoSimileContoFinanziario ||
  m.d1b_trasferimentoGiurisdizioniNonVincolate || m.d1c_riclassificazioneRedditi ||
  m.d1d_conversioneIstituzioneOConto || m.d1e_soggettiEliminanoComunicazione ||
  m.d1f_comprometteAdeguataVerifica

/-- @fonte tu_adempimenti all.2 D.2
«Un meccanismo che comporta una catena di titolarita' legale o effettiva non
trasparente, con l'utilizzo di persone, dispositivi giuridici o strutture
giuridiche:
@fonte tu_adempimenti all.2 D.2.a
a) che non svolgono un'attivita' economica sostanziale supportata da
personale, attrezzatura, attivita' e locali adeguati; e
@fonte tu_adempimenti all.2 D.2.b
b) che sono costituiti, gestiti, residenti, controllati o stabiliti in una
giurisdizione diversa dalla giurisdizione di residenza di uno o piu' dei
titolari effettivi …; e
@fonte tu_adempimenti all.2 D.2.c
c) in cui i titolari effettivi … quali definiti dal decreto legislativo 21
novembre 2007, n. 231, sono resi non identificabili.» -/
def hallmarkD2 (m : Meccanismo) : Bool :=
  m.catenaTitolaritaNonTrasparente && m.d2a_senzaAttivitaSostanziale &&
    m.d2b_giurisdizioneDiversaTitolari && m.d2c_titolariNonIdentificabili

/-- @fonte tu_adempimenti all.2 E.1
«Un meccanismo che comporta l'uso di norme «porto sicuro» (safe harbour)
unilaterali.» -/
def hallmarkE1 (m : Meccanismo) : Bool := m.safeHarbourUnilaterale

/-- @fonte tu_adempimenti all.2 E.2
«Un meccanismo che comporta il trasferimento di beni immateriali di difficile
valutazione. Si intende per «beni immateriali di difficile valutazione» …
quei beni immateriali o i diritti su beni immateriali, per i quali al
momento del loro trasferimento tra imprese associate:
@fonte tu_adempimenti all.2 E.2.a
a) non esistono affidabili transazioni comparabili; e
@fonte tu_adempimenti all.2 E.2.b
b) al momento della definizione dell'accordo, le proiezioni dei flussi di
cassa futuri o del reddito … sono altamente incerte …» -/
def hallmarkE2 (m : Meccanismo) : Bool :=
  m.trasferimentoBeniImmateriali && m.e2a_nessunaTransazioneComparabile && m.e2b_proiezioniAltamenteIncerte

/-- @fonte tu_adempimenti all.2 E.3
«Un meccanismo che implica un trasferimento transfrontaliero infragruppo di
funzioni e/o rischi e/o attivita', se la previsione annuale degli utili del
cedente o dei cedenti al lordo di interessi e imposte (EBIT), nel periodo di
tre anni successivo al trasferimento, e' inferiore al 50 per cento della
previsione annuale degli EBIT del cedente o cedenti in questione in
mancanza.» (the sentence ends at «in mancanza»: read as «in mancanza del
trasferimento») -/
def hallmarkE3 (m : Meccanismo) : Bool :=
  m.trasferimentoInfragruppoFunzioniRischi &&
    2 * m.ebitPrevistoDopoTrasferimento < m.ebitPrevistoSenzaTrasferimento

/-- The facts of hallmark `e`. -/
def presente (m : Meccanismo) : ElementoDistintivo → Bool
  | .A1 => hallmarkA1 m | .A2 => hallmarkA2 m | .A3 => hallmarkA3 m
  | .B1 => hallmarkB1 m | .B2 => hallmarkB2 m | .B3 => hallmarkB3 m
  | .C1 => hallmarkC1 m | .C2 => hallmarkC2 m | .C3 => hallmarkC3 m | .C4 => hallmarkC4 m
  | .D1 => hallmarkD1 m | .D2 => hallmarkD2 m
  | .E1 => hallmarkE1 m | .E2 => hallmarkE2 m | .E3 => hallmarkE3 m

/-- Headings «A. Elementi distintivi generici collegati al criterio del
vantaggio principale» and «B. Elementi distintivi specifici collegati al
criterio del vantaggio principale»; C, D and E carry no such link. -/
def collegatoVantaggioPrincipale : ElementoDistintivo → Bool
  | .A1 | .A2 | .A3 | .B1 | .B2 | .B3 => true
  | _ => false

/-- A hallmark counts if present and, for A and B, if the main benefit test
is met. -/
def sussiste (m : Meccanismo) (e : ElementoDistintivo) : Bool :=
  presente m e && (!collegatoVantaggioPrincipale e || m.criterioVantaggioPrincipale)

/-- The hallmarks of the arrangement. -/
def elementiDelMeccanismo (m : Meccanismo) : List ElementoDistintivo :=
  elementiDistintivi.filter (sussiste m)

/-- @fonte tu_adempimenti 202 1 f
«elemento distintivo: un indice di rischio di elusione o evasione fiscale di
cui all'allegato 2». The scheme's hallmarks, computed with Allegato 2 and
written by their numbers in `Schema.elementiDistintivi`.
@fonte tu_adempimenti 205 1
«Il meccanismo transfrontaliero e' soggetto all'obbligo di comunicazione se
sussiste almeno uno degli elementi distintivi.» -/
def conElementiAllegato2 (s : Schema) (m : Meccanismo) : Schema :=
  { s with elementiDistintivi := (elementiDelMeccanismo m).map ElementoDistintivo.nome }

def daComunicareAllegato2 (s : Schema) (m : Meccanismo) : Bool :=
  meccanismoDaComunicare (conElementiAllegato2 s m)

/-- A confidentiality clause alone is not a hallmark unless the main benefit
test is met; a unilateral safe harbour always is. -/
theorem riservatezza_vs_safe_harbour :
    elementiDelMeccanismo { condizioneRiservatezza := true } = [] ∧
    elementiDelMeccanismo { condizioneRiservatezza := true, criterioVantaggioPrincipale := true } = [.A1] ∧
    elementiDelMeccanismo { safeHarbourUnilaterale := true } = [.E1] := by decide

def destinatarioZero : DestinatarioPagamento :=
  { residenteInQualcheGiurisdizione := true, impostaSocietaZeroOQuasi := true }

def pagamentoA (l : Legame) : Meccanismo :=
  { pagamentoTransfrontalieroDeducibile := true, destinatario := some destinatarioZero,
    legamePagatoreDestinatario := some l }

/-- A deductible payment to a 30 %-owned affiliate resident in a zero-tax
jurisdiction is hallmark C.1; to a 20 %-owned company it is not. -/
theorem pagamento_giurisdizione_zero :
    elementiDelMeccanismo (pagamentoA ⟨false, 30, 0, 0, 0, 0⟩) = [.C1] ∧
    elementiDelMeccanismo (pagamentoA ⟨false, 20, 0, 20, 0, 20⟩) = [] := by decide

/-- E.3: forecast EBIT of 40 against 100 absent the transfer triggers it; 50
against 100 does not («inferiore al 50 per cento»). -/
theorem ebit_50 :
    hallmarkE3 { trasferimentoInfragruppoFunzioniRischi := true,
                 ebitPrevistoDopoTrasferimento := 40, ebitPrevistoSenzaTrasferimento := 100 } = true ∧
    hallmarkE3 { trasferimentoInfragruppoFunzioniRischi := true,
                 ebitPrevistoDopoTrasferimento := 50, ebitPrevistoSenzaTrasferimento := 100 } = false := by decide

/-- A cross-border scheme with a resident participant and a non-resident one,
using a unilateral safe harbour, is reportable. -/
theorem schema_safe_harbour :
    daComunicareAllegato2 ⟨true, [⟨true, false, false, false⟩, ⟨false, true, false, false⟩], false, [], false⟩
      { safeHarbourUnilaterale := true } = true := by decide

end LeanLeggi.Codice.Adempimenti.Allegati
