import LeanLeggi.Codice.Sanzioni.VocabolarioA
/-!
# TU sanzioni tributarie (D.Lgs. 173/2024): artt. 1–13

Principles of the administrative tax sanctions: kinds of sanction, legality,
imputability, culpability, non-punishability, sanctions for offences reported
to the judicial authority, criteria of determination, persons liable,
concurrence of violations.
-/
namespace LeanLeggi.Codice.Sanzioni
open LeanLeggi.Codice

/-! ## Art. 1 — Sanzioni amministrative -/

/-- Kinds of administrative tax sanction. -/
inductive TipoSanzione
  | pecuniaria
  | accessoria
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 1 1
«Le sanzioni amministrative … sono la sanzione pecuniaria … e le sanzioni
accessorie, indicate nell'articolo 23, che possono essere irrogate solo nei
casi espressamente previsti.» Whether a sanction of kind `t` may be imposed. -/
def irrogabile (t : TipoSanzione) (casoEspressamentePrevisto : Bool) : Bool :=
  match t with
  | .pecuniaria => true
  | .accessoria => casoEspressamentePrevisto

/-- @fonte tu_sanzioni 1 2
«La sanzione e' riferibile alla persona fisica che ha commesso o concorso a
commettere la violazione.» (Derogated for companies by art. 10.) -/
def sanzioneRiferibile (personaFisica haCommesso haConcorso : Bool) : Bool :=
  personaFisica && (haCommesso || haConcorso)

/-- @fonte tu_sanzioni 1 3
«La somma irrogata a titolo di sanzione non produce interessi.» The interest
accrued on a sanction, whatever the time elapsed, is zero. -/
def interessiSuSanzione (_sanzione : Euro) (_giorni : Nat) : Euro := 0

/-- @fonte tu_sanzioni 1 4
Triennial update of minimum, maximum and fixed amounts «in misura pari
all'intera variazione accertata dall'ISTAT» over the three preceding years.
The ISTAT variation is an input (fraction); the ministerial decree is due
«entro il 30 giugno successivo al compimento del triennio». -/
def misuraAggiornata (misura : Euro) (variazioneIstat : Frazione) : Euro :=
  misura + frazione misura variazioneIstat

/-- @fonte tu_sanzioni 1 4
Deadline of the update decree for a triennium ending in year `annoFine`. -/
def termineDecretoAggiornamento (annoFine : Nat) : Data := ⟨annoFine + 1, 6, 30⟩

/-! ## Art. 2 — Principio di legalita' e proporzionalita' -/

/-- @fonte tu_sanzioni 2 1
«Nessuno puo' essere assoggettato a sanzioni se non in forza di una legge
entrata in vigore prima della commissione della violazione.» -/
def legalita (vigoreLegge commissione : Giorno) : Bool := decide (vigoreLegge < commissione)

/-- Outcome of a later law that no longer punishes the fact. -/
structure EffettoAbolitio where
  sanzionabile : Bool
  debitoResiduo : Euro
  rimborso : Euro
  deriving Repr, DecidableEq

/-- @fonte tu_sanzioni 2 2
«Salvo diversa previsione di legge, nessuno puo' essere assoggettato a
sanzioni per un fatto che, secondo una legge posteriore, non costituisce
violazione punibile. Se la sanzione e' gia' stata irrogata con provvedimento
definitivo, il debito residuo si estingue, ma non e' ammessa ripetizione di
quanto pagato.» -/
def abolitio (diversaPrevisione nonPiuPunibile : Bool) (irrogata pagato : Euro) : EffettoAbolitio :=
  if nonPiuPunibile && !diversaPrevisione then ⟨false, 0, 0⟩
  else ⟨true, irrogata - pagato, 0⟩

/-- @fonte tu_sanzioni 2 3
Favor rei: if the law at the time of the violation and later laws provide
sanctions of different amount, the most favourable applies, unless the
imposing measure is final. `sanzioni` lists the amount due for the concrete
fact under each law, the first being the law in force at the time. -/
def leggePiuFavorevole (sanzioneOriginaria : Euro) (successive : List Euro)
    (provvedimentoDefinitivo : Bool) : Euro :=
  if provvedimentoDefinitivo then sanzioneOriginaria
  else successive.foldl min sanzioneOriginaria

/-- Guiding principles of the sanctioning system. -/
inductive Principio
  | proporzionalita | offensivita
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 2 4
«La disciplina delle violazioni e sanzioni tributarie e' improntata ai
principi di proporzionalita' e di offensivita'.»
@parziale a guiding principle with no computable content of its own; the
operative consequences are in artt. 5 c. 6, 7 cc. 1 and 4, 13 c. 7. -/
def principiDisciplina : List Principio := [.proporzionalita, .offensivita]

/-! ## Art. 3 — Imputabilita' -/

/-- @fonte tu_sanzioni 3 1
No sanction on whoever, when acting, lacked «la capacita' di intendere e di
volere» under the criteria of the penal code (an input). -/
def imputabile (capacitaIntendereVolere : Bool) : Bool := capacitaIntendereVolere

/-! ## Art. 4 — Colpevolezza -/

/-- @fonte tu_sanzioni 4 1
«ciascuno risponde della propria azione od omissione, cosciente e volontaria,
sia essa dolosa o colposa»; violations in tax consultancy involving
«problemi di speciale difficolta'» are punishable «solo in caso di dolo o
colpa grave». -/
def colpevole (coscienteVolontaria : Bool) (e : Elemento)
    (consulenzaSpecialeDifficolta : Bool) : Bool :=
  coscienteVolontaria &&
    (if consulenzaSpecialeDifficolta then e == .dolo || e == .colpaGrave
     else e != .nessuno)

/-- Facts for the gross-negligence test of art. 4 c. 2. -/
structure FattiColpa where
  imperiziaONegligenzaIndiscutibili : Bool
  dubbioRagionevoleSullaNorma : Bool
  inosservanzaMacroscopicaElementari : Bool
  inadempimentoOccasionaleVersamento : Bool

/-- @fonte tu_sanzioni 4 2
«La colpa e' grave quando l'imperizia o la negligenza … sono indiscutibili e
non e' possibile dubitare ragionevolmente del significato e della portata
della norma violata e, di conseguenza, risulta evidente la macroscopica
inosservanza di elementari obblighi tributari. Non si considera determinato
da colpa grave l'inadempimento occasionale ad obblighi di versamento.» -/
def colpaGrave (f : FattiColpa) : Bool :=
  f.imperiziaONegligenzaIndiscutibili && !f.dubbioRagionevoleSullaNorma &&
    f.inosservanzaMacroscopicaElementari && !f.inadempimentoOccasionaleVersamento

/-- @fonte tu_sanzioni 4 3
«E' dolosa la violazione attuata con l'intento di pregiudicare la
determinazione dell'imponibile o dell'imposta ovvero diretta ad ostacolare
l'attivita' amministrativa di accertamento.» -/
def dolosa (intentoPregiudicareImponibile direttaAdOstacolareAccertamento : Bool) : Bool :=
  intentoPregiudicareImponibile || direttaAdOstacolareAccertamento

/-! ## Art. 5 — Cause di non punibilita' -/

/-- @fonte tu_sanzioni 5 1
Error of fact not due to negligence excludes liability; entries respecting
continuity of balance values and correct accounting criteria, and estimates
by correct criteria, are not punishable violations. -/
def nonPunibileErroreOValutazione (erroreSulFatto erroreColposo
    rilevazioniCorrette valutazioniCorrette : Bool) : Bool :=
  (erroreSulFatto && !erroreColposo) || rilevazioniCorrette || valutazioniCorrette

/-- @fonte tu_sanzioni 5 1
«non si considerano colpose le violazioni conseguenti a valutazioni
estimative … se differiscono da quelle accertate in misura non eccedente il 5
per cento.» The difference is measured against the assessed value. -/
def valutazioneNonColposa (dichiarata accertata : Euro) : Bool :=
  decide ((dichiarata - accertata).natAbs * 100 ≤ 5 * accertata.natAbs)

theorem valutazione_entro_5pc : valutazioneNonColposa 95 100 = true := by decide
theorem valutazione_oltre_5pc : valutazioneNonColposa 94 100 = false := by decide

/-- @fonte tu_sanzioni 5 2
Not punishable when the violation is due to «obiettive condizioni di
incertezza sulla portata e sull'ambito di applicazione delle disposizioni» or
to «indeterminatezza delle richieste di informazioni o dei modelli». -/
def nonPunibileIncertezza (incertezzaObiettiva indeterminatezzaModelli : Bool) : Bool :=
  incertezzaObiettiva || indeterminatezzaModelli

/-- @fonte tu_sanzioni 5 3
Taxpayer, substitute and responsible not punishable if they prove that the
tax was not paid «per fatto denunciato all'autorita' giudiziaria e
addebitabile esclusivamente a terzi». -/
def nonPunibileFattoTerzi (fattoDenunciato addebitabileSoloATerzi provato : Bool) : Bool :=
  fattoDenunciato && addebitabileSoloATerzi && provato

/-- @fonte tu_sanzioni 5 4
«L'ignoranza della legge tributaria non rileva se non si tratta di ignoranza
inevitabile.» Whether ignorance of the law excuses. -/
def ignoranzaScusante (ignoranza inevitabile : Bool) : Bool := ignoranza && inevitabile

/-- @fonte tu_sanzioni 5 5
«Non e' punibile chi ha commesso il fatto per forza maggiore.» -/
def nonPunibileForzaMaggiore (forzaMaggiore : Bool) : Bool := forzaMaggiore

/-- @fonte tu_sanzioni 5 6
Violations not punishable when they cause no concrete prejudice to controls
«e non incidono sulla determinazione della base imponibile, dell'imposta e
sul versamento del tributo» (the violazioni meramente formali). -/
def violazioneMeramenteFormale (pregiudizioControlli incideBase incideImposta
    incideVersamento : Bool) : Bool :=
  !pregiudizioControlli && !incideBase && !incideImposta && !incideVersamento

/-- @fonte tu_sanzioni 5 7
Not punishable the taxpayer who conforms to the administration's practice
documents (art. 10-sexies c. 1 a)–b) L. 212/2000) by filing the supplementary
return and paying the tax «entro i successivi sessanta giorni dalla data di
pubblicazione», provided the violation arose from objective uncertainty. -/
def nonPunibileAdeguamentoPrassi (documentoPrassiAB : Bool)
    (giorniDaPubblicazioneIntegrativa giorniDaPubblicazioneVersamento : Nat)
    (incertezzaObiettiva : Bool) : Bool :=
  documentoPrassiAB && entroGiorni giorniDaPubblicazioneIntegrativa 60 &&
    entroGiorni giorniDaPubblicazioneVersamento 60 && incertezzaObiettiva

/-! ## Art. 6 — Fatto denunciato all'autorita' giudiziaria e addebitabile a terzi -/

/-- Professionals named in art. 6 c. 1. -/
inductive Professionista
  | dottoreCommercialista | ragioniere | consulenteLavoro | avvocato | notaio | altro
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 6 1
Collection of sanctions for omitted, late or insufficient payment is
suspended when the violation follows the criminally relevant unlawful conduct
of a professional «in dipendenza del loro mandato professionale». -/
def presuppostiSospensione (violazioneVersamento condottaPenalmenteRilevante
    inDipendenzaMandato : Bool) (_p : Professionista) : Bool :=
  violazioneVersamento && condottaPenalmenteRilevante && inDipendenzaMandato

/-- @fonte tu_sanzioni 6 2
Suspension ordered by the Agenzia office of the fiscal domicile on application
with a copy of the complaint, provided the taxpayer proves he had given the
professional the sums needed. -/
def sospensioneConcessa (presupposti istanzaConCopiaDenuncia provvistaSomme : Bool) : Bool :=
  presupposti && istanzaConCopiaDenuncia && provvistaSomme

/-- Final outcome of the criminal proceeding against the professional. -/
inductive EsitoPenale
  | condanna
  | patteggiamento
  /-- art. 425 c.p.p., procedural grounds or extinction of the offence -/
  | nonLuogoAProcedere425
  /-- art. 529 c.p.p. -/
  | nonDoversiProcedere529
  | assoluzione
  deriving DecidableEq, Repr

/-- What the office does with the suspended sanctions. -/
inductive EsitoSospensione
  /-- sanctions against the taxpayer annulled and imposed on the professional
  (art. 20 c. 4) -/
  | annullaEIrrogaAlProfessionista
  /-- suspension stays in force (pending civil action) -/
  | permane
  /-- suspension revoked, sanctions collected from the taxpayer -/
  | revoca
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 6 3
Conviction or plea bargain (final): the office annuls the taxpayer's
sanctions and imposes them on the professional. -/
def esitoDopoCondanna (e : EsitoPenale) : Option EsitoSospensione :=
  match e with
  | .condanna | .patteggiamento => some .annullaEIrrogaAlProfessionista
  | _ => none

/-- Civil action of art. 6 c. 4. -/
structure AzioneCivile where
  /-- days between filing of the criminal measure and the civil action -/
  giorniDalDeposito : Nat
  /-- calendar-month deadline of three months, as days counted by the court
  calendar (input) -/
  entroTreMesi : Bool
  provaFornitaAllUfficio : Bool
  /-- final outcome: `some true` conviction, `some false` dismissal, `none`
  pending -/
  esito : Option Bool

/-- @fonte tu_sanzioni 6 4
After a final «non luogo a procedere» (art. 425 c.p.p., procedural grounds or
extinction) or «non doversi procedere» (art. 529 c.p.p.), the suspension
keeps effect if the taxpayer brings a civil action «entro tre mesi dal
deposito del provvedimento» and proves it; a final civil conviction leads to
annulment and imposition on the professional. -/
def esitoDopoProscioglimento (e : EsitoPenale) (civ : Option AzioneCivile) :
    Option EsitoSospensione :=
  match e with
  | .nonLuogoAProcedere425 | .nonDoversiProcedere529 =>
    match civ with
    | some a =>
      if a.entroTreMesi && a.provaFornitaAllUfficio then
        match a.esito with
        | some true => some .annullaEIrrogaAlProfessionista
        | none => some .permane
        | some false => none
      else none
    | none => none
  | _ => none

/-- @fonte tu_sanzioni 6 5
Acquittal, or (in the c. 4 cases) no civil action, or civil action rejected:
the office revokes the suspension and collects from the taxpayer.
Together with cc. 3–4 this gives the complete outcome. -/
def esitoSospensione (e : EsitoPenale) (civ : Option AzioneCivile) : EsitoSospensione :=
  match esitoDopoCondanna e with
  | some r => r
  | none =>
    match esitoDopoProscioglimento e civ with
    | some r => r
    | none => .revoca

/-- @fonte tu_sanzioni 6 6
Limitation and forfeiture periods for imposing and collecting the sanctions
«sono sospesi fino al 31 dicembre dell'anno successivo» to the year the
measure ending the criminal (or civil) proceeding became final. -/
def fineSospensioneTermini (annoDefinitivita : Nat) : Data := Data.fineAnno (annoDefinitivita + 1)

/-- @fonte tu_sanzioni 6 6
«La parte che vi ha interesse ne da' notizia all'ufficio … entro sessanta
giorni dalla suddetta data.» -/
def notiziaTempestiva (giorniDaDefinitivita : Nat) : Bool := entroGiorni giorniDaDefinitivita 60

/-- Measures of art. 6 c. 7. -/
structure AgevolazioneTributo where
  /-- years of suspension of collection of the tax, from the payment deadline -/
  anniSospensione : Nat
  /-- instalments at the end of the two years -/
  rate : Nat
  deriving Repr, DecidableEq

/-- @fonte tu_sanzioni 6 7
With the c. 1 prerequisites and «comprovate difficolta' di ordine economico»
the office may suspend collection of the tax and interest «per i due anni
successivi alla scadenza del pagamento» and then allow «dieci rate», subject
to a guarantee (art. 116 c. 5 TU IVA) lasting as long as the relief; interest
of art. 98 TU versamenti is due (rate taken as input). -/
def agevolazioneTributo (presupposti difficoltaEconomiche garanziaRilasciata : Bool) :
    Option AgevolazioneTributo :=
  if presupposti && difficoltaEconomiche && garanziaRilasciata then some ⟨2, 10⟩ else none

/-- @fonte tu_sanzioni 6 7
Interest of art. 98 TU versamenti on the suspended tax: the rate is an input. -/
def interessiAgevolazione (tributo : Euro) (tassoArt98TUVersamenti : Frazione) (giorni : Nat) : Euro :=
  interessiGiornalieri tributo tassoArt98TUVersamenti giorni

/-! ## Art. 7 — Criteri di determinazione della sanzione -/

/-- Elements weighed in the determination of the sanction. -/
structure CriteriDeterminazione where
  gravita : Nat
  operaPerAttenuare : Nat
  personalita : Nat
  condizioniEconomicheSociali : Nat

/-- @fonte tu_sanzioni 7 1
The sanction is determined by proportionality, having regard to gravity,
the work done to eliminate consequences, personality and economic and social
conditions. The chosen amount must stay in the legal range.
@parziale the weighing of the criteria is discretionary; only the constraint
that the result lies in the range is encoded. -/
def determinazioneLegittima (f : Forbice) (_c : CriteriDeterminazione) (scelta : Euro) : Bool :=
  f.contiene scelta

/-- @fonte tu_sanzioni 7 2
«La personalita' del trasgressore e' desunta anche dai suoi precedenti
fiscali.» Number of previous tax violations, one input among others.
@parziale the evaluation of personality is discretionary. -/
def personalitaDaPrecedenti (precedentiFiscali : Nat) : Nat := precedentiFiscali

/-- Facts for recidivism (art. 7 c. 3). -/
structure FattiRecidiva where
  /-- years from res judicata / unchallengeability of the earlier act -/
  anniDalGiudicato : Nat
  /-- same provisions, or substantial identity of facts, motives or modes -/
  stessaIndole : Bool
  /-- the new violation was settled under art. 14 or art. 350 TU adempimenti -/
  definitaArt14OArt350 : Bool

/-- @fonte tu_sanzioni 7 3
Recidivism: «la sanzione e' aumentata fino al doppio» for whoever, «nei tre
anni successivi» to the final judgment or unchallengeability, commits another
violation «della stessa indole» not settled under art. 14 (or art. 350 TU
adempimenti). -/
def recidiva (f : FattiRecidiva) : Bool :=
  decide (f.anniDalGiudicato < 3) && f.stessaIndole && !f.definitaArt14OArt350

/-- @fonte tu_sanzioni 7 3
Range after recidivism: the maximum may reach double. -/
def forbiceRecidiva (f : Forbice) (r : FattiRecidiva) : Forbice :=
  if recidiva r then ⟨f.min, 2 * f.max⟩ else f

/-- @fonte tu_sanzioni 7 4
Manifest disproportion: «e' ridotta fino a un quarto della misura prevista»;
particular gravity: «puo' essere aumentata fino alla meta'». -/
def forbiceArt7c4 (f : Forbice) (sproporzione particolareGravita : Bool) : Forbice :=
  let lo := if sproporzione then frazione f.min (1, 4) else f.min
  let hi := if particolareGravita then f.max + frazione f.max (1, 2) else f.max
  ⟨lo, hi⟩

/-- @fonte tu_sanzioni 7 5
Return or report filed «entro trenta giorni dalla scadenza»: sanction
«ridotta a un terzo», unless the specific law provides otherwise. -/
def riduzioneTardivaEntro30 (sanzione : Euro) (giorniRitardo : Nat) (diversaDisciplina : Bool) : Euro :=
  if !diversaDisciplina && entroGiorni giorniRitardo 30 then frazione sanzione (1, 3) else sanzione

theorem tardiva_30_ridotta : riduzioneTardivaEntro30 300 30 false = 100 := by decide

/-! ## Art. 8 — Intrasmissibilita' della sanzione agli eredi -/

/-- @fonte tu_sanzioni 8 1
«L'obbligazione al pagamento della sanzione non si trasmette agli eredi.» -/
def sanzioneDovutaDagliEredi (_sanzioneDelDefunto : Euro) : Euro := 0

/-! ## Art. 9 — Concorso di persone -/

/-- @fonte tu_sanzioni 9 1
Each participant bears the sanction; but where the violation is the omission
of a conduct owed jointly by several persons «e' irrogata una sola sanzione e
il pagamento eseguito da uno dei responsabili libera tutti gli altri». Returns
the number of sanctions imposed. -/
def numeroSanzioniConcorso (concorrenti : Nat) (omissioneObbligoSolidale : Bool) : Nat :=
  if omissioneObbligoSolidale then min 1 concorrenti else concorrenti

/-- @fonte tu_sanzioni 9 1
Residual debt of the other co-obligors after one of them paid, in the
joint-omission case (right of recourse aside). -/
def residuoDopoPagamentoSolidale (sanzione pagato : Euro) : Euro := max 0 (sanzione - pagato)

/-! ## Art. 10 — Riferibilita' esclusiva alla persona giuridica -/

/-- Who bears a sanction on the tax relationship of a company or entity. -/
inductive CaricoSanzione
  | societaOEnte
  | personaFisicaCheHaAgito
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 10 1
The sanction on the company's own tax relationship (entities of artt. 5 and
82 TU redditi) «e' esclusivamente a carico della societa' o ente»; if the
entity is «fittiziamente costituit[o] o interpost[o]», it is imposed on the
natural person who acted for it. Civil-code joint and subsidiary liability in
collection is untouched (input). -/
def caricoSanzioneEnte (enteArt5o82 fittizioOInterposto : Bool) : Option CaricoSanzione :=
  if !enteArt5o82 then none
  else if fittizioOInterposto then some .personaFisicaCheHaAgito
  else some .societaOEnte

/-! ## Art. 11 — Autore mediato -/

/-- @fonte tu_sanzioni 11 1
Whoever, by violence or threat, by inducing blameless error, or using a
person lacking capacity, causes a violation «ne risponde in luogo del suo
autore materiale» (art. 9 aside). Returns whether the material author is
replaced by the mediate author. -/
def autoreMediato (violenzaOMinaccia erroreIncolpevoleIndotto incapaceUsato : Bool) : Bool :=
  violenzaOMinaccia || erroreIncolpevoleIndotto || incapaceUsato

/-! ## Art. 12 — Responsabili per la sanzione amministrativa -/

/-- Facts on the author acting for a natural person (art. 12). -/
structure FattiAutore where
  /-- employee or legal or negotiated representative of a natural person,
  acting in office or mandate -/
  dipendenteORappresentante : Bool
  incisoSulTributo : Bool
  elemento : Elemento
  vantaggioDiretto : Bool

/-- @fonte tu_sanzioni 12 1
The natural person in whose interest the author acted «e' obbligata
solidalmente al pagamento di una somma pari alla sanzione irrogata». -/
def obbligatoSolidale (f : FattiAutore) : Bool :=
  f.dipendenteORappresentante && f.incisoSulTributo

/-- @fonte tu_sanzioni 12 1
Cap on enforcement against the author: if not wilful or grossly negligent and
without direct advantage, «non puo' essere eseguita nei confronti dell'autore
… in somma eccedente euro 50.000» (amount updatable under art. 1 c. 4). The
cap does not apply to the definitions of art. 18 c. 3 and art. 20 c. 3, nor
to the principal (who owes the whole). -/
def eseguibileControAutore (f : FattiAutore) (sanzione : Euro) (limite : Euro := euro 50000)
    (definizioneAgevolata : Bool := false) : Euro :=
  if obbligatoSolidale f && !(f.elemento == .dolo || f.elemento == .colpaGrave) &&
      !f.vantaggioDiretto && !definizioneAgevolata
  then min sanzione limite else sanzione

theorem tetto_autore :
    eseguibileControAutore ⟨true, true, .colpaLieve, false⟩ (euro 80000) = euro 50000 := by decide

/-- @fonte tu_sanzioni 12 2
«Fino a prova contraria, si presume autore della violazione chi ha
sottoscritto ovvero compiuto gli atti illegittimi.» -/
def presuntoAutore (sottoscritto compiuto provaContraria : Bool) : Bool :=
  presunzione (sottoscritto || compiuto) provaContraria

/-- @fonte tu_sanzioni 12 3
With several authors given different sanctions, the principal owes «una
somma pari alla sanzione piu' grave». -/
def debitoPrincipaleConcorso (sanzioni : List Euro) : Euro := sanzioni.foldl max 0

/-- @fonte tu_sanzioni 12 4
Payment of the (most serious) sanction by anyone extinguishes all
obligations; if paid by the author within the c. 1 cap, the principal owes
only «l'eventuale eccedenza». Returns what the principal still owes. -/
def residuoPrincipale (sanzionePiuGrave pagatoDaAutore : Euro) : Euro :=
  max 0 (sanzionePiuGrave - pagatoDaAutore)

/-- @fonte tu_sanzioni 12 5
The principal «puo' assumere per intero il debito dell'autore». After the
assumption, the author owes nothing and the principal owes the whole. -/
def accollo (debitoAutore : Euro) (assunto : Bool) : Euro × Euro :=
  if assunto then (0, debitoAutore) else (debitoAutore, debitoAutore)

/-- @fonte tu_sanzioni 12 6
The author's death, even before imposition, «non estingue la responsabilita'
della persona fisica nell'interesse della quale ha agito». -/
def responsabilitaPrincipaleDopoMorte (responsabilePrima _autoreMorto : Bool) : Bool :=
  responsabilePrima

/-! ## Art. 13 — Concorso di violazioni e continuazione -/

/-- A single violation in a concurrence. -/
structure Violazione where
  sanzione : Euro
  tributo : Nat
  periodo : Nat
  /-- payment obligation or undue offsetting (excluded from cc. 1–2) -/
  pagamentoOCompensazione : Bool := false

/-- @fonte tu_sanzioni 13 1
Formal or material concurrence: «la sanzione che dovrebbe infliggersi per la
violazione piu' grave, aumentata da un quarto al doppio», excluding
violations of payment obligations and undue offsetting. -/
def forbiceConcorso (piuGrave : Euro) : Forbice := ⟨piuGrave + frazione piuGrave (1, 4), 2 * piuGrave⟩

/-- @fonte tu_sanzioni 13 1
Violations eligible for the single sanction (not payment or offsetting). -/
def ammesseAlCumuloGiuridico (vs : List Violazione) : List Violazione :=
  vs.filter (fun v => !v.pagamentoOCompensazione)

/-- @fonte tu_sanzioni 13 2
Same sanction for violations committed «in progressione o con la medesima
risoluzione» that prejudice the determination of the taxable base or the
(periodic) liquidation; payment and offsetting violations excluded. -/
def continuazione (progressioneOMedesimaRisoluzione pregiudicaImponibileOLiquidazione
    pagamentoOCompensazione : Bool) : Bool :=
  progressioneOMedesimaRisoluzione && pregiudicaImponibileOLiquidazione && !pagamentoOCompensazione

/-- @fonte tu_sanzioni 13 3
Several taxes: the increase applies «sulla sanzione piu' grave incrementata
di un quinto». -/
def basePiuTributi (piuGrave : Euro) : Euro := piuGrave + frazione piuGrave (1, 5)

/-- @fonte tu_sanzioni 13 4
Several tax periods: the base is the most serious sanction «incrementata dalla
meta' al triplo»; if several taxes too, the increment is on the c. 3 base.
Returns the range of the base before the c. 1 increase. -/
def basePiuPeriodi (piuGrave : Euro) (piuTributi : Bool) : Forbice :=
  let b := if piuTributi then basePiuTributi piuGrave else piuGrave
  ⟨b + frazione b (1, 2), 3 * b⟩

/-- @fonte tu_sanzioni 13 5
Later contestation of further violations: the office determines «la sanzione
complessiva tenendo conto delle violazioni oggetto del precedente
provvedimento»; the further amount due is the new overall sanction less what
was already imposed. -/
def sanzioneIntegrativa (complessivaRideterminata giaIrrogata : Euro) : Euro :=
  max 0 (complessivaRideterminata - giaIrrogata)

/-- @fonte tu_sanzioni 13 6
«Il concorso e la continuazione sono interrotti dalla constatazione della
violazione.» A later violation (committed on day `commissioneSuccessiva`) can
be joined to an earlier one only if committed before the earlier one was
ascertained (`constatazione = none`: not yet ascertained). -/
def nelloStessoConcorso (constatazione : Option Giorno) (commissioneSuccessiva : Giorno) : Bool :=
  match constatazione with
  | none => true
  | some c => decide (commissioneSuccessiva < c)

theorem concorso_interrotto : nelloStessoConcorso (some 10) 12 = false := by decide

/-- @fonte tu_sanzioni 13 7
The single sanction «non puo' essere comunque superiore a quella risultante
dal cumulo delle sanzioni previste per le singole violazioni». -/
def sanzioneUnicaConTetto (unica : Euro) (vs : List Violazione) : Euro :=
  min unica (vs.foldl (fun s v => s + v.sanzione) 0)

/-- Overall range of the single sanction under cc. 1–4 and 7, from the
violations admitted to the concurrence. -/
def forbiceSanzioneUnica (vs : List Violazione) : Forbice :=
  let ammesse := ammesseAlCumuloGiuridico vs
  let piuGrave := ammesse.foldl (fun m v => max m v.sanzione) 0
  let tributi := (ammesse.map (·.tributo)).eraseDups.length
  let periodi := (ammesse.map (·.periodo)).eraseDups.length
  let base : Forbice :=
    if periodi > 1 then basePiuPeriodi piuGrave (tributi > 1)
    else if tributi > 1 then Forbice.fissa (basePiuTributi piuGrave)
    else Forbice.fissa piuGrave
  let cumulo := ammesse.foldl (fun s v => s + v.sanzione) 0
  ⟨min cumulo (base.min + frazione base.min (1, 4)), min cumulo (2 * base.max)⟩

/-- Settlement instruments of art. 13 c. 8. -/
inductive IstitutoDeflattivo
  | adesione | conciliazione | ravvedimento
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 13 8
For adesione, conciliazione or ravvedimento, «in deroga ai commi 3 e 4», the
single sanction is computed «separatamente per ciascun tributo, per ciascun
periodo d'imposta e per ciascun istituto deflattivo»: two violations can be
grouped only if all three coincide. -/
def stessoGruppoDeflattivo (a b : Violazione) (ia ib : IstitutoDeflattivo) : Bool :=
  a.tributo == b.tributo && a.periodo == b.periodo && ia == ib

/-- @fonte tu_sanzioni 13 8
The sanction settled by renunciation, appeal or definition under artt. 18
and 20 «non puo' stabilirsi in progressione con violazioni non indicate
nell'atto»: of all the violations, only those named in the act of
contestation or imposition (`indicataNellAtto`) count for the progression. -/
def violazioniComputabiliDefinizione (tutte : List Violazione)
    (indicataNellAtto : Violazione → Bool) : List Violazione :=
  tutte.filter indicataNellAtto

/-- Tax-creditor groups of art. 13 c. 9. -/
inductive GruppoTributi
  | erarialiDoganali
  | erarialiProduzioneConsumi
  | erarialiAltri
  | altroEnte (ente : Nat)
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 13 9
The article applies separately to state taxes and to each other taxing
body's taxes, and, among state taxes, separately to customs duties and to
excise duties. Two violations can be joined only within the same group. -/
def cumulabili (g1 g2 : GruppoTributi) : Bool := g1 == g2

end LeanLeggi.Codice.Sanzioni
