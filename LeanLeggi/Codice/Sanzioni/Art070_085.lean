import LeanLeggi.Codice.Sanzioni.VocabolarioA
/-!
# TU sanzioni tributarie (D.Lgs. 173/2024): artt. 70–85

Tax crimes: instigation not to pay, obstruction, definitions, fraudulent and
unfaithful returns, omitted return, attempt, false invoices, concealment of
records, omitted payment of withholdings and VAT, undue offsetting,
fraudulent evasion of collection.

A crime is encoded as a predicate on facts plus the imprisonment range
(`Reclusione`, in months) that follows; `none` means not punishable under
that provision.
-/
namespace LeanLeggi.Codice.Sanzioni
open LeanLeggi.Codice

/-! ## Art. 70 — Istigazione a violare gli obblighi di pagamento -/

/-- @fonte tu_sanzioni 70 1
Promoting and organizing agreements among taxpayers to delay, suspend or
not make tax payments: «reclusione da sei mesi a cinque anni», unless a crime
with a higher penalty. -/
def accordiNonPagamento (promuoveEOrganizza reatoPiuGrave : Bool) : Option Reclusione :=
  if promuoveEOrganizza && !reatoPiuGrave then some ⟨6, 60⟩ else none

/-- @fonte tu_sanzioni 70 2
Same penalty for publicly (or in meetings deemed public under art. 18 TULPS)
instigating taxpayers not to pay. -/
def istigazionePubblica (istigaPubblicamente : Bool) : Option Reclusione :=
  if istigaPubblicamente then some ⟨6, 60⟩ else none

/-- @fonte tu_sanzioni 70 3
If the agreement or instigation achieved its effect, «il minimo delle pene …
e' portato ad un anno». -/
def effettoConseguito (r : Reclusione) (conseguito : Bool) : Reclusione :=
  if conseguito then ⟨max r.minMesi 12, r.maxMesi⟩ else r

/-! ## Art. 71 — Turbativa -/

/-- @fonte tu_sanzioni 71 1
Outside art. 70, causing an interruption or disturbing the regularity of
assessment and collection services: «reclusione da tre mesi a due anni». -/
def turbativa (cagionaInterruzione casoArt70 : Bool) : Option Reclusione :=
  if cagionaInterruzione && !casoArt70 then some ⟨3, 24⟩ else none

/-- @fonte tu_sanzioni 71 2
«I capi promotori e organizzatori sono puniti con la reclusione da uno a sei
anni.» -/
def turbativaCapi : Reclusione := Reclusione.anni 1 6

/-! ## Art. 72 — Omissioni del pubblico ufficiale -/

/-- @fonte tu_sanzioni 72 1
Public official or person in charge of a public service refusing, omitting or
delaying acts to interrupt or disturb assessment and collection: «reclusione
da un anno a sei anni». -/
def omissionePubblicoUfficiale (rifiutaOmetteRitarda finalitaTurbativa : Bool) : Option Reclusione :=
  if rifiutaOmetteRitarda && finalitaTurbativa then some (Reclusione.anni 1 6) else none

/-! ## Art. 73 — Definizioni -/

/-- @fonte tu_sanzioni 73 1
The definitions apply «ai fini degli articoli da 74 a 85». -/
def ambitoDefinizioni (articolo : Nat) : Bool := decide (74 ≤ articolo) && decide (articolo ≤ 85)

/-- @fonte tu_sanzioni 73 1 a
«fatture o altri documenti per operazioni inesistenti»: documents with
analogous probative value issued for operations not really carried out in
whole or part, or showing higher consideration or VAT than real, or referring
the operation to persons other than the actual ones. -/
def documentoOperazioniInesistenti (rilievoProbatorio operazioneNonEffettuata importiSuperiori
    soggettiDiversi : Bool) : Bool :=
  rilievoProbatorio && (operazioneNonEffettuata || importiSuperiori || soggettiDiversi)

/-- @fonte tu_sanzioni 73 1 b
«elementi attivi o passivi»: figures concurring positively or negatively to
income or taxable bases for income tax or VAT, and those affecting the tax
due. -/
def elementoAttivoOPassivo (espressoInCifra concorreAllaBaseOImposta : Bool) : Bool :=
  espressoInCifra && concorreAllaBaseOImposta

/-- @fonte tu_sanzioni 73 1 c
«dichiarazioni» include those filed as director, liquidator or
representative of companies, entities or persons, or as withholding agent. -/
def dichiarazioneRilevante (propria comeRappresentanteOSostituto : Bool) : Bool :=
  propria || comeRappresentanteOSostituto

/-- @fonte tu_sanzioni 73 1 d
The «fine di evadere» includes obtaining an undue refund or a non-existent
credit (and enabling third parties to do so). -/
def fineDiEvadere (evadere rimborsoIndebito creditoInesistente : Bool) : Bool :=
  evadere || rimborsoIndebito || creditoInesistente

/-- @fonte tu_sanzioni 73 1 e
For representatives, the purpose of evading or avoiding payment refers to the
company, entity or person on whose behalf they act: the beneficiary whose
evasion matters. -/
def beneficiarioFine (agente rappresentato : Nat) (agisceComeRappresentante : Bool) : Nat :=
  if agisceComeRappresentante then rappresentato else agente

/-- @fonte tu_sanzioni 73 1 f
«imposta evasa»: tax actually due minus tax declared (the whole tax if no
return), net of advances, withholdings and payments before filing or the
deadline; theoretical tax from a downward adjustment of usable losses is not
evaded tax. -/
def impostaEvasa (dovuta dichiarata versataPrima teoricaDaPerdite : Euro) (omessa : Bool) : Euro :=
  let base := if omessa then dovuta else dovuta - dichiarata
  max 0 (base - versataPrima - teoricaDaPerdite)

/-- @fonte tu_sanzioni 73 1 g
Thresholds on evaded tax also cover the undue refund requested or the
non-existent credit shown. -/
def importoSoglia (evasa rimborsoRichiesto creditoInesistenteEsposto : Euro) : Euro :=
  evasa + rimborsoRichiesto + creditoInesistenteEsposto

/-- @fonte tu_sanzioni 73 1 h
«operazioni simulate oggettivamente o soggettivamente»: apparent operations,
other than abuse of law (art. 10-bis L. 212/2000), made with the will not to
carry them out, or referred to fictitiously interposed persons. -/
def operazioneSimulata (apparente abusoDelDiritto interposizioneFittizia : Bool) : Bool :=
  !abusoDelDiritto && (apparente || interposizioneFittizia)

/-- @fonte tu_sanzioni 73 1 i
«mezzi fraudolenti»: active artificial conduct, or omissions breaching a
specific legal duty, producing a false representation of reality. -/
def mezzoFraudolento (condottaArtificiosaAttiva omissioneObbligoSpecifico falsaRappresentazione : Bool) : Bool :=
  (condottaArtificiosaAttiva || omissioneObbligoSpecifico) && falsaRappresentazione

/-- @fonte tu_sanzioni 73 1 l
«crediti inesistenti»: 1) lacking in whole or part the objective or
subjective requirements; 2) whose requirements are fraudulently represented
by false documents, simulation or artifice. Returns the number (1 or 2). -/
def creditoInesistenteNumero (requisitiMancanti rappresentazioneFraudolenta : Bool) : Option Nat :=
  if rappresentazioneFraudolenta then some 2 else if requisitiMancanti then some 1 else none

/-- @fonte tu_sanzioni 73 1 m
«crediti non spettanti»: 1) used against the rules of use, or the excess
over the allowed measure; 2) with the requirements but based on facts
outside the granting rules for lack of further elements; 3) used without
formalities required on pain of forfeiture. -/
def creditoNonSpettante_070_085 (violaModalitaOEccedenza fattiNonRientranti adempimentoADecadenzaMancante : Bool) : Bool :=
  violaModalitaOEccedenza || fattiNonRientranti || adempimentoADecadenzaMancante

/-! ## Art. 74 — Dichiarazione fraudolenta con fatture false -/

/-- @fonte tu_sanzioni 74 2
The fact is committed «avvalendosi» of false invoices when they are recorded
in the mandatory books or held as evidence towards the administration. -/
def avvalimento (registrateNelleScritture detenuteAFineDiProva : Bool) : Bool :=
  registrateNelleScritture || detenuteAFineDiProva

/-- @fonte tu_sanzioni 74 1
To evade income tax or VAT, using invoices for non-existent operations,
indicating fictitious passive elements in a return: «reclusione da quattro a
otto anni» (no threshold). -/
def dichiarazioneFraudolentaFatture (fineEvasione usaFattureFalse passiviFittiziInDichiarazione : Bool)
    (passiviFittizi : Euro) : Option Reclusione :=
  if fineEvasione && usaFattureFalse && passiviFittiziInDichiarazione then
    some (if passiviFittizi < euro 100000 then ⟨18, 72⟩ else Reclusione.anni 4 8)
  else none

/-- @fonte tu_sanzioni 74 3
Fictitious passive elements «inferiore a euro 100.000»: «reclusione da un anno
e sei mesi a sei anni». -/
theorem fatture_sotto_soglia :
    dichiarazioneFraudolentaFatture true true true (euro 99999) = some ⟨18, 72⟩ := by decide

/-! ## Art. 75 — Dichiarazione fraudolenta mediante altri artifici -/

/-- Facts for artt. 75–76. -/
structure FattiDichiarazione where
  /-- evaded tax, for the single tax with the highest evasion -/
  impostaEvasaMax : Euro
  /-- active elements withheld from taxation (also via fictitious passives) -/
  attiviSottratti : Euro
  /-- active elements indicated in the return -/
  attiviDichiarati : Euro
  /-- fictitious credits and withholdings reducing the tax -/
  creditiRitenuteFittizi : Euro
  /-- the tax itself -/
  imposta : Euro

/-- @fonte tu_sanzioni 75 1 a
«l'imposta evasa e' superiore, con riferimento a taluna delle singole
imposte, a euro 30.000». -/
def soglia75a (f : FattiDichiarazione) : Bool := decide (f.impostaEvasaMax > euro 30000)

/-- @fonte tu_sanzioni 75 1 b
Withheld active elements above 5 % of those declared or above 1.5 million
euro; or fictitious credits and withholdings above 5 % of the tax or above
30,000 euro. -/
def soglia75b (f : FattiDichiarazione) : Bool :=
  (decide (100 * f.attiviSottratti > 5 * f.attiviDichiarati) || decide (f.attiviSottratti > euro 1500000)) ||
  (decide (100 * f.creditiRitenuteFittizi > 5 * f.imposta) || decide (f.creditiRitenuteFittizi > euro 30000))

/-- @fonte tu_sanzioni 75 3
Not fraudulent means: «la mera violazione degli obblighi di fatturazione e di
annotazione … o la sola indicazione … di elementi attivi inferiori a quelli
reali». -/
def mezzoFraudolentoArt75 (mezzo soloViolazioneFatturazioneOAnnotazione : Bool) : Bool :=
  mezzo && !soloViolazioneFatturazioneOAnnotazione

/-- @fonte tu_sanzioni 75 2
False documents count when recorded in the mandatory books or held as
evidence. -/
def documentiFalsiRilevanti (registratiNelleScritture detenutiAFineDiProva : Bool) : Bool :=
  registratiNelleScritture || detenutiAFineDiProva

/-- @fonte tu_sanzioni 75 1
Outside art. 74, with simulated operations, false documents or other
fraudulent means hindering assessment, under-declaring actives or showing
fictitious passives, credits or withholdings, when a) and b) jointly hold:
«reclusione da tre a otto anni». -/
def dichiarazioneFraudolentaArtifici (casoArt74 fineEvasione artificio : Bool) (f : FattiDichiarazione) :
    Option Reclusione :=
  if !casoArt74 && fineEvasione && artificio && soglia75a f && soglia75b f
  then some (Reclusione.anni 3 8) else none

/-! ## Art. 76 — Dichiarazione infedele -/

/-- @fonte tu_sanzioni 76 1 a
«l'imposta evasa e' superiore, con riferimento a taluna delle singole
imposte, a euro 100.000». -/
def soglia76a (impostaEvasaMax : Euro) : Bool := decide (impostaEvasaMax > euro 100000)

/-- @fonte tu_sanzioni 76 1 b
Withheld active elements above 10 % of those declared «o, comunque, e'
superiore a euro 2 milioni». -/
def soglia76b (attiviSottratti attiviDichiarati : Euro) : Bool :=
  decide (100 * attiviSottratti > 10 * attiviDichiarati) || decide (attiviSottratti > euro 2000000)

/-- @fonte tu_sanzioni 76 2
Not counted: misclassification, valuation of existing items whose criteria
were disclosed, accrual-period errors, non-inherence, non-deductibility of
real passives. Returns the withheld amount still relevant. -/
def sottrattiRilevanti76 (sottrattiTotali esclusiC2 : Euro) : Euro := max 0 (sottrattiTotali - esclusiC2)

/-- @fonte tu_sanzioni 76 3
Outside c. 2, valuations differing overall «in misura inferiore al 10 per
cento» from the correct ones are not punishable, and their amounts are left
out of the thresholds. -/
def valutazioniIrrilevanti (valutazioneAdottata valutazioneCorretta : Euro) : Bool :=
  decide ((valutazioneAdottata - valutazioneCorretta).natAbs * 10 < valutazioneCorretta.natAbs)

/-- @fonte tu_sanzioni 76 1
Outside artt. 74–75, under-declaring actives or showing non-existent
passives in an annual return to evade, when a) and b) jointly hold:
«reclusione da due anni a quattro anni e sei mesi». -/
def dichiarazioneInfedelePenale (casoArt74o75 fineEvasione : Bool) (impostaEvasaMax attiviSottratti
    attiviDichiarati : Euro) : Option Reclusione :=
  if !casoArt74o75 && fineEvasione && soglia76a impostaEvasaMax && soglia76b attiviSottratti attiviDichiarati
  then some ⟨24, 54⟩ else none

/-! ## Art. 77 — Omessa dichiarazione -/

/-- @fonte tu_sanzioni 77 3
Not omitted: a return filed «entro novanta giorni dalla scadenza», or not
signed, or not on the prescribed form. -/
def omessaAiFiniPenali (giorniRitardo : Option Nat) : Bool :=
  match giorniRitardo with
  | some g => decide (g > 90)
  | none => true

/-- @fonte tu_sanzioni 77 1
Not filing an income-tax or VAT return to evade, with evaded tax above 50,000
euro for one tax: «reclusione da due a cinque anni». -/
def omessaDichiarazionePenale (fineEvasione : Bool) (giorniRitardo : Option Nat) (impostaEvasaMax : Euro) :
    Option Reclusione :=
  if fineEvasione && omessaAiFiniPenali giorniRitardo && impostaEvasaMax > euro 50000
  then some (Reclusione.anni 2 5) else none

/-- @fonte tu_sanzioni 77 2
Not filing the withholding-agent return with unpaid withholdings above
50,000 euro: «reclusione da due a cinque anni». -/
def omessaDichiarazioneSostitutoPenale (giorniRitardo : Option Nat) (ritenuteNonVersate : Euro) :
    Option Reclusione :=
  if omessaAiFiniPenali giorniRitardo && ritenuteNonVersate > euro 50000
  then some (Reclusione.anni 2 5) else none

/-! ## Art. 78 — Tentativo -/

/-- @fonte tu_sanzioni 78 1
Crimes of artt. 74, 75, 76 «non sono punibili a titolo di tentativo», save
c. 2. -/
def tentativoEscluso (articolo : Nat) : Bool := articolo == 74 || articolo == 75 || articolo == 76

/-- @fonte tu_sanzioni 78 2
Attempt punishable for art. 76 (and, outside complicity in art. 79, for artt.
74–75) when the conduct aims at VAT evasion in cross-border fraud schemes
involving another member state with damage «pari o superiore a euro
10.000.000». -/
def tentativoPunibile (articolo : Nat) (frodeTransfrontalieraIva : Bool) (danno : Euro)
    (concorsoArt79 : Bool) : Bool :=
  frodeTransfrontalieraIva && decide (danno ≥ euro 10000000) &&
    (articolo == 76 || ((articolo == 74 || articolo == 75) && !concorsoArt79))

/-! ## Art. 79 — Emissione di fatture false -/

/-- @fonte tu_sanzioni 79 1
Issuing invoices for non-existent operations to let third parties evade:
«reclusione da quattro a otto anni»; by c. 3, if the untrue amount per
period is below 100,000 euro, «da un anno e sei mesi a sei anni». -/
def emissioneFattureFalse (fineConsentireEvasione emette : Bool) (importoNonVeroPeriodo : Euro) :
    Option Reclusione :=
  if fineConsentireEvasione && emette then
    some (if importoNonVeroPeriodo < euro 100000 then ⟨18, 72⟩ else Reclusione.anni 4 8)
  else none

/-- @fonte tu_sanzioni 79 2
Several false invoices in the same tax period count «come un solo reato»:
number of crimes = number of distinct periods. -/
def numeroReatiEmissione (periodiFatture : List Nat) : Nat := periodiFatture.eraseDups.length

/-- @fonte tu_sanzioni 79 3
Threshold of c. 3 measured per tax period. -/
def importoPerPeriodo (importi : List (Nat × Euro)) (periodo : Nat) : Euro :=
  (importi.filter (·.1 == periodo)).foldl (fun s p => s + p.2) 0

/-! ## Art. 80 — Concorso di persone -/

/-- @fonte tu_sanzioni 80 1 a
The issuer (and accomplices) «non e' punibile a titolo di concorso nel reato
previsto dall'articolo 74». -/
def emittenteConcorre74 (emittenteOConcorrente : Bool) : Bool := !emittenteOConcorrente

/-- @fonte tu_sanzioni 80 1 b
The user (and accomplices) «non e' punibile a titolo di concorso nel reato
previsto dall'articolo 79». -/
def utilizzatoreConcorre79 (utilizzatoreOConcorrente : Bool) : Bool := !utilizzatoreOConcorrente

/-! ## Art. 81 — Occultamento o distruzione di documenti contabili -/

/-- @fonte tu_sanzioni 81 1
Unless a more serious crime, concealing or destroying mandatory records so as
to prevent reconstruction of income or turnover, to evade or let others
evade: «reclusione da tre a sette anni». -/
def occultamentoScritture (fine occultaODistrugge ricostruzioneImpedita piuGrave : Bool) : Option Reclusione :=
  if fine && occultaODistrugge && ricostruzioneImpedita && !piuGrave then some (Reclusione.anni 3 7) else none

/-! ## Art. 82 — Omesso versamento di ritenute certificate -/

/-- Facts for omitted payment crimes (artt. 82–83). -/
structure FattiOmessoVersamento where
  /-- amount not paid by 31 December of the year after the return -/
  nonVersato : Euro
  /-- debt being extinguished by instalments (art. 292 cc. 7–11 TU adempimenti) -/
  rateazioneInCorso : Bool
  /-- lost the instalment benefit (art. 96 TU versamenti): residual debt -/
  decadutoResiduo : Option Euro

/-- Common structure: threshold if no instalments; residual threshold after
losing the instalment benefit. -/
def omessoVersamentoPunibile (f : FattiOmessoVersamento) (soglia sogliaResiduo : Euro) : Bool :=
  match f.decadutoResiduo with
  | some r => decide (r > sogliaResiduo)
  | none => !f.rateazioneInCorso && decide (f.nonVersato > soglia)

/-- @fonte tu_sanzioni 82 1
Certified withholdings not paid by 31 December of the year after the
withholding-agent return, above «150.000 euro per ciascun periodo
d'imposta», unless in instalments; after losing the instalment benefit, if
the residual debt exceeds 50,000 euro: «reclusione da sei mesi a due anni». -/
def omessoVersamentoRitenute (f : FattiOmessoVersamento) : Option Reclusione :=
  if omessoVersamentoPunibile f (euro 150000) (euro 50000) then some ⟨6, 24⟩ else none

/-! ## Art. 83 — Omesso versamento di IVA -/

/-- @fonte tu_sanzioni 83 1
VAT due on the annual return not paid by 31 December of the following year,
above «euro 250.000 per ciascun periodo d'imposta», unless in instalments;
after losing the benefit, residual above 75,000 euro: «reclusione da sei mesi
a due anni». -/
def omessoVersamentoIva (f : FattiOmessoVersamento) : Option Reclusione :=
  if omessoVersamentoPunibile f (euro 250000) (euro 75000) then some ⟨6, 24⟩ else none

theorem iva_sotto_soglia : omessoVersamentoIva ⟨euro 250000, false, none⟩ = none := by decide

/-! ## Art. 84 — Indebita compensazione -/

/-- @fonte tu_sanzioni 84 3
Not punishable under c. 1 when, also for the technical nature of the
assessments, «sussistono condizioni di obiettiva incertezza» on the elements
founding the credit. -/
def incertezzaCredito (obiettivaIncertezza : Bool) : Bool := obiettivaIncertezza

/-- @fonte tu_sanzioni 84 1
Offsetting (art. 3 TU versamenti) credits not due above 50,000 euro a year:
«reclusione da sei mesi a due anni». -/
def compensazioneNonSpettanti (importoAnnuo : Euro) (obiettivaIncertezza : Bool) : Option Reclusione :=
  if importoAnnuo > euro 50000 && !incertezzaCredito obiettivaIncertezza then some ⟨6, 24⟩ else none

/-- @fonte tu_sanzioni 84 2
Offsetting non-existent credits above 50,000 euro a year: «reclusione da un
anno e sei mesi a sei anni». -/
def compensazioneInesistenti (importoAnnuo : Euro) : Option Reclusione :=
  if importoAnnuo > euro 50000 then some ⟨18, 72⟩ else none

/-! ## Art. 85 — Sottrazione fraudolenta al pagamento di imposte -/

/-- @fonte tu_sanzioni 85 1
Simulated sales or other fraudulent acts making enforced collection
ineffective, to avoid paying taxes, interest or sanctions above 50,000 euro:
«reclusione da sei mesi a quattro anni»; above 200,000: «da un anno a sei
anni». -/
def sottrazioneFraudolenta (attoFraudolento : Bool) (debito : Euro) : Option Reclusione :=
  if !attoFraudolento || debito ≤ euro 50000 then none
  else if debito > euro 200000 then some (Reclusione.anni 1 6) else some ⟨6, 48⟩

/-- @fonte tu_sanzioni 85 2
False elements in the documents of the tax settlement procedure (transazione
fiscale) above 50,000 euro: six months to four years; above 200,000: one to
six years. -/
def transazioneFiscaleFalsa (falsita : Bool) (importo : Euro) : Option Reclusione :=
  sottrazioneFraudolenta falsita importo

end LeanLeggi.Codice.Sanzioni
