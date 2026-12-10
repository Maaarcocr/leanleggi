import LeanLeggi.Codice.Adempimenti.VocabolarioA
/-!
# TU adempimenti e accertamento, artt. 151–159: polizia tributaria, analisi
del rischio, poteri degli uffici dell'Agenzia delle entrate

@nonnormativo tu_adempimenti 158 4 delegation: GDPR limitations a)-c) set by ministerial regulation
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-! ## Artt. 151–157 — Violazioni finanziarie e polizia tributaria -/

/-- @fonte tu_adempimenti 151 1
Violations of financial laws «sono constatate mediante processo verbale». -/
def formaConstatazione : String := "processo verbale"

/-- @fonte tu_adempimenti 152 1
No seizure of books required by the civil code or commercial usage, save where
financial laws provide or the violation is a crime; the authority may copy
them at the taxpayer's expense, sign or stamp them, and prevent tampering. -/
def sequestroLibriAmmesso (previstoDaLeggeFinanziaria delitto : Bool) : Bool :=
  previstoDaLeggeFinanziaria || delitto

/-- Who ascertains financial violations. -/
inductive Accertatore
  | poliziaTributaria | poliziaGiudiziariaOrdinaria | altroOrganoDiLegge
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 153 1 a
Officers and agents of the tax police. -/
def accertatore153a : Accertatore := .poliziaTributaria
/-- @fonte tu_adempimenti 153 1 b
Officers and agents of the ordinary judicial police. -/
def accertatore153b : Accertatore := .poliziaGiudiziariaOrdinaria

/-- @fonte tu_adempimenti 153 1
Crimes under financial laws are ascertained by a) or b). -/
def competenteReato (a : Accertatore) : Bool := a != .altroOrganoDiLegge

/-- Ranks of the Guardia di finanza. -/
inductive RuoloGdF | ufficiale | ispettore | sovrintendente | appuntatoOFinanziere deriving DecidableEq, Repr

/-- Tax-police qualification. -/
inductive QualificaPT | ufficialePT | agentePT deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 154 1
Officers of the tax police: GdF officers, «ispettori» and «sovrintendenti». -/
def ufficialePT (r : RuoloGdF) : Bool := r != .appuntatoOFinanziere

/-- @fonte tu_adempimenti 154 2
Agents: the «appuntati e finanzieri». -/
def qualificaGdF (r : RuoloGdF) : QualificaPT := if ufficialePT r then .ufficialePT else .agentePT

/-- @fonte tu_adempimenti 154 3
Administration officials given the ascertainment of crimes by a financial law
acquire the tax-police quality within their service, shown by a special card. -/
def qualificaFunzionario (attribuzioneDiLegge entroServizio : Bool) (funzionario : Bool) : Option QualificaPT :=
  if attribuzioneDiLegge && entroServizio then some (if funzionario then .ufficialePT else .agentePT) else none

/-- @fonte tu_adempimenti 155 1
Ordinary police aware of such a crime must alert the tax police and preserve
the scene; they may act if the tax police cannot intervene and traces risk
being lost; they assist on request. -/
def poliziaOrdinariaPuoProcedere (interventoPTImmediatoPossibile rischioDispersione : Bool) : Bool :=
  !interventoPTImmediatoPossibile && rischioDispersione

/-- @fonte tu_adempimenti 156 1
Non-criminal violations are ascertained by the tax police and other bodies
named by the laws. -/
def competenteViolazioneNonPenale (a : Accertatore) : Bool := a != .poliziaGiudiziariaOrdinaria

/-- @fonte tu_adempimenti 157 1
The tax police may enter at any hour public establishments and industrial or
commercial premises to verify compliance. -/
def accessoPTAmmesso (esercizioPubblicoOLocaleAziendale : Bool) (_ora : Nat) : Bool :=
  esercizioPubblicoOLocaleAziendale

/-! ## Art. 158 — Analisi del rischio -/

/-- @fonte tu_adempimenti 158 1 a
«analisi del rischio»: process associating, by deterministic or probabilistic
techniques on administration or public data, a probability of occurrence to a
tax risk (and, where possible, its consequences). -/
structure AnalisiRischio where
  deterministica : Bool
  probabilistica : Bool
  datiAmministrazioneOPubblici : Bool
  rispettaPrivacy : Bool

def analisiRischioValida (a : AnalisiRischio) : Bool :=
  (a.deterministica || a.probabilistica) && a.datiAmministrazioneOPubblici && a.rispettaPrivacy

/-- @fonte tu_adempimenti 158 1 b
«rischio fiscale»: acting, negligently or wilfully, in breach of tax rules or
against their principles or purposes. -/
def rischioFiscale158 (violazione contrastoPrincipi : Bool) : Bool := violazione || contrastoPrincipi

/-- @fonte tu_adempimenti 158 1 c
«criterio selettivo»: typified single- or multi-subject conduct capable of
realising a tax risk. -/
structure CriterioSelettivo where
  condotta : String
  plurisoggettiva : Bool

/-- @fonte tu_adempimenti 158 1 d
«indicatore di rischio desunto o derivato»: result of profiling. -/
structure IndicatoreRischio where
  profilo : String

/-- @fonte tu_adempimenti 158 1 e
«analisi deterministica»: non-probabilistic comparisons on one or more
taxpayers or periods, risk definable before the analysis. -/
def deterministica (relazioniNonProbabilistiche rischioDefinitoAPriori : Bool) : Bool :=
  relazioniNonProbabilistiche && rischioDefinitoAPriori

/-- @fonte tu_adempimenti 158 1 f
«analisi probabilistica»: AI or inferential statistics isolating risks (also
unknown) or assigning probabilities to known ones. -/
def probabilistica (iaOStatisticaInferenziale : Bool) : Bool := iaOStatisticaInferenziale

/-- @fonte tu_adempimenti 158 2
Results may be used also for preventive controls. -/
def usoRisultati : List String := ["contrasto all'evasione", "adempimento spontaneo", "controlli preventivi"]

/-- @fonte tu_adempimenti 158 3
All Agency databases (also the financial archive and TU IVA art. 77 c. 7
data), except those under D.Lgs. 51/2018, may be used and interconnected for
risk analysis, control, compliance and services. -/
def bancaDatiUsabile (soggettaDlgs51 : Bool) : Bool := !soggettaDlgs51

/-- @fonte tu_adempimenti 158 5
cc. 3–4 apply also to the Guardia di finanza for TU IVA art. 77 c. 7
purposes. -/
def bancaDatiUsabileGdF := bancaDatiUsabile

/-- @fonte tu_adempimenti 158 6
Agency and GdF may share all information and IT resources by protocols
(not D.Lgs. 51/2018 data), also in integrated units. -/
def condivisioneAmmessa (protocollo soggettaDlgs51 : Bool) : Bool := protocollo && !soggettaDlgs51

/-! ## Art. 159 — Poteri degli uffici -/

/-- @fonte tu_adempimenti 159 1
Offices check returns and payments, liquidate, assess and collect taxes,
supervise invoicing and bookkeeping, impose penalties and report crimes, using
risk analysis. -/
inductive CompitoUfficio
  | controlloDichiarazioni | liquidazione | accertamento | riscossione | vigilanza
  | irrogazioneSanzioni | rapportoAG
  deriving DecidableEq, Repr

def compitiUfficio : List CompitoUfficio :=
  [.controlloDichiarazioni, .liquidazione, .accertamento, .riscossione, .vigilanza, .irrogazioneSanzioni, .rapportoAG]

/-- @fonte tu_adempimenti 159 2 a
Accesses, inspections and audits under art. 161. -/
def potere159a : String := "accessi, ispezioni e verifiche (art. 161)"

/-- A bank movement for the presumption of c. 2 b). -/
structure Movimento where
  data : Data
  prelevamento : Bool
  importo : Euro
  giustificato : Bool           -- taken into account in income / not relevant
  beneficiarioIndicato : Bool
  inScritture : Bool

/-- A withdrawal the presumption can reach: not accounted for, beneficiary not
stated, not in the books. -/
def prelevamentoNonGiustificato (m : Movimento) : Bool :=
  m.prelevamento && !m.giustificato && !m.beneficiarioIndicato && !m.inScritture

/-- Daily and monthly totals of unjustified withdrawals. -/
def totaleGiorno (ms : List Movimento) (d : Data) : Euro :=
  (ms.filter (fun m => prelevamentoNonGiustificato m && m.data == d)).foldl (fun s m => s + m.importo) 0

def totaleMese (ms : List Movimento) (anno mese : Nat) : Euro :=
  (ms.filter (fun m => prelevamentoNonGiustificato m && m.data.anno == anno && m.data.mese == mese)).foldl
    (fun s m => s + m.importo) 0

/-- @fonte tu_adempimenti 159 2 b
Invitation to appear and give data; bank data acquired under l) or art. 161
cc. 1 and 13 are the basis of adjustments (artt. 253, 254, 256, 258, 283, 285)
unless the taxpayer proves they were accounted for: 1) deposits as income;
withdrawals as revenue if the beneficiary is not stated and not in the books,
«per importi superiori a euro 1.000 giornalieri e, comunque, a euro 5.000
mensili»; 2) for VAT at the prevailing rate. Returns whether a withdrawal is
presumed revenue. «superiori a euro 1.000 giornalieri e, comunque, a euro
5.000 mensili»: both thresholds must be exceeded (a day above 1,000 in a
month whose total stays within 5,000 is not reached). -/
def prelevamentoPresuntoRicavo (ms : List Movimento) (m : Movimento) : Bool :=
  prelevamentoNonGiustificato m &&
  (totaleGiorno ms m.data > 100000 && totaleMese ms m.data.anno m.data.mese > 500000)

/-- VAT side (c. 2 b) 2)): unexplained operations are taxed «all'aliquota in
prevalenza rispettivamente applicata o che avrebbe dovuto essere applicata»;
the prevailing rate is the one with the largest share of the taxpayer's
operations. `operazioni` lists the total amount per rate. -/
def aliquotaPrevalente (operazioni : List (Nat × Euro)) : Option Nat :=
  (operazioni.foldl (fun (acc : Option (Nat × Euro)) o =>
    match acc with
    | none => some o
    | some a => if o.2 > a.2 then some o else some a) none).map (·.1)

theorem prelievo_1500_un_giorno_non_presunto :
    let m : Movimento := ⟨⟨2026, 3, 2⟩, true, 150000, false, false, false⟩
    prelevamentoPresuntoRicavo [m] m = false := by decide

/-- Deposits presumed income unless accounted for. -/
def versamentoPresuntoReddito (m : Movimento) : Bool := !m.prelevamento && !m.giustificato

/-- @fonte tu_adempimenti 159 2 c
Invitation to show or send documents; bookkeepers may be asked for accounts
and books; retention «per un periodo non superiore a sessanta giorni», never
chronological records in use. -/
def trattenimentoAmmesso (ricezione oggi : Data) (scritturaCronologicaInUso : Bool) : Bool :=
  !scritturaCronologicaInUso && entroGiorni ricezione oggi 60

/-- @fonte tu_adempimenti 159 2 d
Questionnaires to businesses, professionals and art. 19 subjects, also on
clients and suppliers. -/
def questionario159d (impresaOProfessionistaOArt19 : Bool) : Bool := impresaOProfessionistaOArt19

/-- @fonte tu_adempimenti 159 2 e
Questionnaires to taxpayers, also about counterparties. -/
def questionario159eAmmesso (datiSpecifici rilevantiAccertamento : Bool) : Bool :=
  datiSpecifici && rilevantiAccertamento

/-- @fonte tu_adempimenti 159 2 f
Any person may be asked for documents on specific dealings with the taxpayer
(income tax) or supplies received (VAT). -/
def richiesta159f (rapportoSpecifico : Bool) : Bool := rapportoSpecifico

/-- @fonte tu_adempimenti 159 2 g
Requests to State bodies, non-economic public bodies, insurers (life: only
duration, premium, payer) and collection agents; not to ISTAT, labour
inspectorates, and (save l)) banks and financial intermediaries. -/
inductive DestinatarioRichiesta
  | organoStatale | entePubblicoNonEconomico | assicurazione | riscossorePerTerzi
  | istat | ispettoratoLavoro | intermediarioFinanziario
  deriving DecidableEq, Repr

def richiesta159gAmmessa : DestinatarioRichiesta → Bool
  | .istat | .ispettoratoLavoro | .intermediarioFinanziario => false
  | _ => true

def datiVitaRichiedibili : List String := ["durata del contratto", "ammontare del premio", "soggetto tenuto al pagamento"]

/-- @fonte tu_adempimenti 159 2 h
Copies from notaries and registrars, certified and «rilasciate
gratuitamente». -/
def costoCopie : Euro := 0

/-- Who authorises the financial requests of i), l), m). -/
inductive Autorizzazione | ufficioCentrale | direttoreRegionale | comandanteRegionaleGdF | nessuna
  deriving DecidableEq, Repr

def autorizzato (a : Autorizzazione) (gdf : Bool) : Bool :=
  match a with
  | .nessuna => false
  | .comandanteRegionaleGdF => gdf
  | _ => !gdf

/-- @fonte tu_adempimenti 159 2 i
With authorisation, the audited person may be asked to declare relationships
with financial operators in course or ended «da non piu' di cinque anni». -/
def rapportoDaDichiarare (estinzione : Option Data) (richiesta : Data) : Bool :=
  match estinzione with
  | none => true
  | some e => entro richiesta { e with anno := e.anno + 5 }

/-- @fonte tu_adempimenti 159 2 l
With authorisation, financial operators may be asked any data on clients'
relationships, operations and guarantees; trust companies the identity of
principals; request to the central unit, which informs the client. -/
def richiesta159lAmmessa (a : Autorizzazione) (gdf : Bool) : Bool := autorizzato a gdf

/-- @fonte tu_adempimenti 159 2 m
With authorisation and by ministerial decree agreed with the supervisor,
requests to authorities for supervisory financial information. -/
def richiesta159mAmmessa (a : Autorizzazione) (gdf decretoAdottato : Bool) : Bool :=
  autorizzato a gdf && decretoAdottato

/-- @fonte tu_adempimenti 159 2 n
Condominium administrators: data on condominium management, for income
taxes. -/
def richiesta159n (ambitoImposteRedditi : Bool) : Bool := ambitoImposteRedditi

/-- @fonte tu_adempimenti 159 2 o
Risk-analysis activities. -/
def potere159o : String := "analisi del rischio"

/-- @fonte tu_adempimenti 159 2
Offices may exercise powers a)–o). -/
def poteriUffici : List String := [potere159a, potere159o]

/-- @fonte tu_adempimenti 159 3
Notified under artt. 266 and 268; term «non puo' essere inferiore a quindici
giorni» (30 for l)), extendable by 20 days for financial operators; l)
requests and answers only telematic. -/
def termineMinimoAdempimento (letteraL : Bool) : Nat := if letteraL then 30 else 15

def termineFissatoValido (letteraL : Bool) (giorni : Nat) : Bool := giorni ≥ termineMinimoAdempimento letteraL

def termineConProroga (giorni : Nat) (prorogaConcessa : Bool) : Nat := giorni + (if prorogaConcessa then 20 else 0)

/-- @fonte tu_adempimenti 159 4
Data and documents not produced on request cannot be used in the taxpayer's
favour in administrative and judicial assessment; the office must warn. -/
def utilizzabileAFavore (esibito : Bool) (avvertimentoDato : Bool) (depositoC5 : Bool) : Bool :=
  esibito || !avvertimentoDato || depositoC5

/-- @fonte tu_adempimenti 159 5
Not if deposited with the first-instance appeal, declaring the failure was not
the taxpayer's fault. -/
def esimenteDeposito (allegatoAlRicorso causaNonImputabileDichiarata : Bool) : Bool :=
  allegatoAlRicorso && causaNonImputabileDichiarata

/-- @fonte tu_adempimenti 159 6
On the prosecutor's communication (disp. att. c.p.p. art. 129 c. 3-quater),
the Agency replies without delay on the status of the tax violation, also to
the GdF. -/
def rispostaPM (comunicazioneRicevuta : Bool) : List Destinatario :=
  if comunicazioneRicevuta then [.guardiaDiFinanza] else []

end LeanLeggi.Codice.Adempimenti
