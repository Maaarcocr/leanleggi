import LeanLeggi.Codice.Sanzioni.VocabolarioA
/-!
# TU sanzioni tributarie (D.Lgs. 173/2024): artt. 86–102

Tax crimes, common provisions: accessory penalties, seizure and confiscation,
non-punishability by payment, circumstances, reparation, interpretation,
limitation, venue, custody of seized goods, speciality, relations with the
tax process, administrative sanctions for criminally relevant violations,
false documents; repeals and entry into force.
-/
namespace LeanLeggi.Codice.Sanzioni
open LeanLeggi.Codice

/-- A crime of this act, by article number. -/
abbrev ArticoloReato := Nat

/-- Crimes of artt. 74–85. -/
def delittoTributario (a : ArticoloReato) : Bool := decide (74 ≤ a) && decide (a ≤ 85)

/-! ## Art. 86 — Pene accessorie -/

/-- Accessory penalties of art. 86, with duration range in months
(`none` = perpetual or not time-bound). -/
inductive PenaAccessoria
  | interdizioneUfficiDirettivi
  | incapacitaContrattarePA
  | interdizioneRappresentanzaTributaria
  | interdizionePerpetuaGiudiceTributario
  | pubblicazioneSentenza
  | interdizionePubbliciUffici
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 86 1
A conviction for any crime of artt. 74–85 «importa» the penalties a)–e). -/
def penaAccessoriaApplicabile (a : ArticoloReato) : Bool := delittoTributario a

/-- @fonte tu_sanzioni 86 1 a
«l'interdizione dagli uffici direttivi delle persone giuridiche e delle
imprese per un periodo non inferiore a sei mesi e non superiore a tre anni». -/
def durataA : Option (Nat × Nat) := some (6, 36)
/-- @fonte tu_sanzioni 86 1 b
«l'incapacita' di contrattare con la pubblica amministrazione per un periodo
non inferiore ad un anno e non superiore a tre anni». -/
def durataB : Option (Nat × Nat) := some (12, 36)
/-- @fonte tu_sanzioni 86 1 c
«l'interdizione dalle funzioni di rappresentanza e assistenza in materia
tributaria per un periodo non inferiore ad un anno e non superiore a cinque
anni». -/
def durataC : Option (Nat × Nat) := some (12, 60)
/-- @fonte tu_sanzioni 86 1 d
«l'interdizione perpetua dall'ufficio di componente di corte di giustizia
tributaria». -/
def durataD : Option (Nat × Nat) := none
/-- @fonte tu_sanzioni 86 1 e
«la pubblicazione della sentenza a norma dell'articolo 36 del codice
penale». -/
def pubblicazioneArt36cp : PenaAccessoria := .pubblicazioneSentenza

/-- @fonte tu_sanzioni 86 2
Conviction under artt. 74, 75, 79 also carries «l'interdizione dai pubblici
uffici per un periodo non inferiore ad un anno e non superiore a tre anni». -/
def peneAccessorie (a : ArticoloReato) : List (PenaAccessoria × Option (Nat × Nat)) :=
  if !delittoTributario a then []
  else
    [(.interdizioneUfficiDirettivi, durataA), (.incapacitaContrattarePA, durataB),
     (.interdizioneRappresentanzaTributaria, durataC), (.interdizionePerpetuaGiudiceTributario, durataD),
     (.pubblicazioneSentenza, none)] ++
    (if a == 74 || a == 75 || a == 79 then [(.interdizionePubbliciUffici, some (12, 36))] else [])

/-- @fonte tu_sanzioni 86 3 a
«l'ammontare dell'imposta evasa sia superiore al 30 per cento del volume
d'affari». -/
def condizione86a (evasa volumeAffari : Euro) : Bool := decide (100 * evasa > 30 * volumeAffari)

/-- @fonte tu_sanzioni 86 3 b
«l'ammontare dell'imposta evasa sia superiore a 3 milioni di euro». -/
def condizione86b (evasa : Euro) : Bool := decide (evasa > euro 3000000)

/-- @fonte tu_sanzioni 86 3
For artt. 74–81, the suspended sentence (art. 163 c.p.) is excluded when a)
and b) hold jointly. -/
def sospensioneCondizionaleAmmessa (a : ArticoloReato) (evasa volumeAffari : Euro) : Bool :=
  !(decide (74 ≤ a) && decide (a ≤ 81) && condizione86a evasa volumeAffari && condizione86b evasa)

/-! ## Art. 87 — Sequestro e confisca -/

/-- What is confiscated. -/
inductive Confisca
  /-- the goods that are the profit or price -/
  | diretta
  /-- goods available to the offender for an equivalent value -/
  | perEquivalente (valore : Euro)
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 87 1
On conviction or plea bargain for artt. 74–85, confiscation of the profit or
price «e' sempre ordinata», unless belonging to an extraneous person; if not
possible, confiscation of equivalent value. -/
def confisca (a : ArticoloReato) (condannaOPatteggiamento beniDisponibili beniDiTerzoEstraneo : Bool)
    (profitto : Euro) : Option Confisca :=
  if delittoTributario a && condannaOPatteggiamento then
    if beniDisponibili && !beniDiTerzoEstraneo then some .diretta else some (.perEquivalente profitto)
  else none

/-- @fonte tu_sanzioni 87 2
Seizure for confiscation is not ordered while the tax debt is being paid in
instalments (also after conciliation or adhesion) and payments are regular,
unless there is a concrete danger of dispersion of the assets. -/
def sequestroDisponibile (rateizzazioneInCorso inRegola pericoloDispersione : Bool) : Bool :=
  pericoloDispersione || !(rateizzazioneInCorso && inRegola)

/-! ## Art. 88 — Casi particolari di confisca -/

/-- @fonte tu_sanzioni 88 1
On conviction or plea bargain, art. 240-bis c.p. (extended confiscation)
applies when the threshold of the letters below is exceeded. -/
def confiscaAllargata (a : ArticoloReato) (comma85 : Nat) (importo : Euro) : Bool :=
  match a with
  | 74 => decide (importo > euro 200000)
  | 75 => decide (importo > euro 100000)
  | 79 => decide (importo > euro 200000)
  | 85 => if comma85 == 1 then decide (importo > euro 100000) else decide (importo > euro 200000)
  | _ => false

/-- @fonte tu_sanzioni 88 1 a
Art. 74: fictitious passive elements «superiore a euro 200.000». -/
theorem confisca88a : confiscaAllargata 74 0 (euro 200001) = true := by decide
/-- @fonte tu_sanzioni 88 1 b
Art. 75: evaded tax «superiore a euro 100.000». -/
theorem confisca88b : confiscaAllargata 75 0 (euro 100000) = false := by decide
/-- @fonte tu_sanzioni 88 1 c
Art. 79: untrue amount in the invoices «superiore a euro 200.000». -/
theorem confisca88c : confiscaAllargata 79 0 (euro 200001) = true := by decide
/-- @fonte tu_sanzioni 88 1 d
Art. 85 c. 1: taxes, sanctions and interest «superiore a euro 100.000». -/
theorem confisca88d : confiscaAllargata 85 1 (euro 100001) = true := by decide
/-- @fonte tu_sanzioni 88 1 e
Art. 85 c. 2: under-declared actives or fictitious passives «superiore a euro
200.000». -/
theorem confisca88e : confiscaAllargata 85 2 (euro 150000) = false := by decide

/-! ## Art. 89 — Pagamento del debito tributario -/

/-- @fonte tu_sanzioni 89 1
Crimes of artt. 82, 83 and 84 c. 1 are not punishable if, before the opening
of the first-instance trial, the tax debts (sanctions and interest included)
are fully paid, also by conciliation, adhesion or ravvedimento. -/
def nonPunibilePagamento (a : ArticoloReato) (comma84 : Nat) (pagatoPrimaDibattimento : Bool) : Bool :=
  (a == 82 || a == 83 || (a == 84 && comma84 == 1)) && pagatoPrimaDibattimento

/-- @fonte tu_sanzioni 89 2
Crimes of artt. 74–77 are not punishable if the debts are fully paid after
ravvedimento or by filing the omitted return within the deadline of the
next period's return, before formal knowledge of controls or criminal
proceedings. -/
def nonPunibileRavvedimento (a : ArticoloReato) (pagatoIntegralmente ravvedimentoOTardivaEntroSuccessiva
    conoscenzaControlli : Bool) : Bool :=
  decide (74 ≤ a) && decide (a ≤ 77) && pagatoIntegralmente && ravvedimentoOTardivaEntroSuccessiva &&
    !conoscenzaControlli

/-- @fonte tu_sanzioni 89 3
Instalments in course before the opening of the trial: «un termine di tre
mesi per il pagamento del debito residuo», extendable once by up to three
months; limitation suspended meanwhile. Returns the maximum months granted. -/
def terminePagamentoResiduo (rateizzazioneInCorso prorogato : Bool) : Nat :=
  if !rateizzazioneInCorso then 0 else if prorogato then 6 else 3

/-- @fonte tu_sanzioni 89 4
Artt. 82–83 not punishable if the fact depends on causes not imputable to the
author arising after the withholding or the VAT collection; the judge
considers non-transitory liquidity crises due to insolvent debtors or unpaid
public-administration credits and the lack of remedies. -/
def nonPunibileCrisiLiquidita (a : ArticoloReato) (causaNonImputabileSopravvenuta : Bool) : Bool :=
  (a == 82 || a == 83) && causaNonImputabileSopravvenuta

/-- Indices of art. 89 c. 5 for particular tenuity (art. 131-bis c.p.). -/
structure IndiciTenuita where
  /-- a) gap between evaded tax and threshold -/
  scostamentoSoglia : Euro
  /-- b) instalment plan fully complied with -/
  rateizzazioneAdempiuta : Bool
  /-- c) residual debt under instalments -/
  debitoResiduo : Euro
  /-- d) crisis under art. 2 c. 1 a CCII -/
  crisi : Bool

/-- @fonte tu_sanzioni 89 5 a
«l'entita' dello scostamento dell'imposta evasa rispetto al valore soglia». -/
def indiceA (evasa soglia : Euro) : Euro := evasa - soglia
/-- @fonte tu_sanzioni 89 5 b
«l'avvenuto adempimento integrale dell'obbligo di pagamento secondo il piano
di rateizzazione». -/
def indiceB (i : IndiciTenuita) : Bool := i.rateizzazioneAdempiuta
/-- @fonte tu_sanzioni 89 5 c
«l'entita' del debito tributario residuo, quando sia in fase di estinzione
mediante rateizzazione». -/
def indiceC (i : IndiciTenuita) : Euro := i.debitoResiduo
/-- @fonte tu_sanzioni 89 5 d
«la situazione di crisi ai sensi dell'articolo 2, comma 1, lettera a)» CCII. -/
def indiceD (i : IndiciTenuita) : Bool := i.crisi

/-- @fonte tu_sanzioni 89 5
For particular tenuity (art. 131-bis c.p.) the judge weighs «in modo
prevalente» one or more of indices a)–d).
@parziale the weighing is judicial; only the indices are encoded. -/
def indiciTenuita (i : IndiciTenuita) : Euro × Bool × Euro × Bool :=
  (i.scostamentoSoglia, indiceB i, indiceC i, indiceD i)

/-! ## Art. 90 — Circostanze del reato -/

/-- @fonte tu_sanzioni 90 1
Outside non-punishability, penalties for artt. 74–85 «sono diminuite fino alla
meta'» and art. 86 accessory penalties do not apply if the debt is paid
before the close of the first-instance trial; instalments in course must be
communicated to the judge and the Agenzia. Returns the reduced range and
whether accessory penalties apply. -/
def attenuantePagamento (r : Reclusione) (pagatoPrimaChiusura : Bool) : Reclusione × Bool :=
  if pagatoPrimaChiusura then (⟨r.minMesi / 2, r.maxMesi⟩, false) else (r, true)

/-- @fonte tu_sanzioni 90 2
Trial suspended from the communication; after one year the suspension is
revoked unless the Agenzia reports regular instalments, then three more
months, extendable once by up to three; earlier revocation on full payment or
loss of the benefit; limitation suspended. Maximum suspension in months. -/
def sospensioneProcesso (rateRegolari prorogato : Bool) : Nat :=
  12 + (if rateRegolari then 3 + (if prorogato then 3 else 0) else 0)

/-- @fonte tu_sanzioni 90 3
Plea bargain (art. 444 c.p.p.) for artt. 74–85 only if the debt is paid
before the opening of the trial, or with ravvedimento (save art. 89 cc. 1–2). -/
def patteggiamentoAmmesso (a : ArticoloReato) (debitoEstinto ravvedimento : Bool) : Bool :=
  !delittoTributario a || debitoEstinto || ravvedimento

/-- @fonte tu_sanzioni 90 4
Penalties «aumentate della meta'» for an accomplice acting as tax consultant
(professional, financial or banking intermediary) designing or marketing
evasion schemes. -/
def aggravanteConsulente (r : Reclusione) (consulenteModelliEvasione : Bool) : Reclusione :=
  if consulenteModelliEvasione then r.scala 3 2 else r

/-! ## Art. 91 — Riparazione dell'offesa -/

/-- @fonte tu_sanzioni 91 1
If the debts of art. 89 are time-barred or forfeited, the accused of a crime
of artt. 74–85 may ask, before the opening of the trial, to pay a sum as
«equa riparazione dell'offesa». -/
def riparazioneAmmissibile (a : ArticoloReato) (debitiEstintiPerPrescrizione primaApertura : Bool) : Bool :=
  delittoTributario a && debitiEstintiPerPrescrizione && primaApertura

/-- @fonte tu_sanzioni 91 2
The sum «non puo' essere comunque inferiore a quella risultante dal ragguaglio
a norma dell'articolo 135 del codice penale della pena minima». The
conversion rate of art. 135 c.p. (euro per day) is an input. -/
def sommaMinimaRiparazione (penaMinimaMesi : Nat) (euroPerGiorno : Euro) : Euro :=
  penaMinimaMesi * 30 * euroPerGiorno

/-- @fonte tu_sanzioni 91 3
If the sum is adequate, the judge sets «un termine non superiore a dieci
giorni» for payment. -/
def terminePagamentoRiparazione (giorniFissati : Nat) : Bool := decide (giorniFissati ≤ 10)

/-- @fonte tu_sanzioni 91 4
Payment in time: penalty «diminuita fino alla meta'» and no art. 86
accessory penalties (art. 89 c. 3 applies). -/
def effettoRiparazione (r : Reclusione) (pagatoInTermine : Bool) : Reclusione × Bool :=
  attenuantePagamento r pagatoInTermine

/-- @fonte tu_sanzioni 91 5
«Nel caso di assoluzione o di proscioglimento la somma pagata e'
restituita.» -/
def restituzioneRiparazione (pagata : Euro) (assoltoOProsciolto : Bool) : Euro :=
  if assoltoOProsciolto then pagata else 0

/-! ## Art. 92 — Interpretazione delle norme -/

/-- @fonte tu_sanzioni 92 1
Outside art. 47 c. 3 c.p., violations depending on «obiettive condizioni di
incertezza» on scope of the rules are not punishable under artt. 74–85. -/
def punibilePenalmente (a : ArticoloReato) (incertezzaObiettiva : Bool) : Bool :=
  !(delittoTributario a && incertezzaObiettiva)

/-! ## Art. 93 — Prescrizione -/

/-- Acts interrupting limitation. -/
inductive AttoInterruttivo
  | art160cp | verbaleConstatazione | attoAccertamento | altro
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 93 1
For artt. 74–85, limitation is interrupted by the acts of art. 160 c.p. and
by the verbale di constatazione or the assessment act. -/
def interrompePrescrizione (a : ArticoloReato) (x : AttoInterruttivo) : Bool :=
  x == .art160cp || (delittoTributario a && (x == .verbaleConstatazione || x == .attoAccertamento))

/-- @fonte tu_sanzioni 93 2
Limitation periods for artt. 74–81 «sono elevati di un terzo». Input: the
ordinary period in months. -/
def prescrizioneMesi (a : ArticoloReato) (ordinaria : Nat) : Nat :=
  if decide (74 ≤ a) && decide (a ≤ 81) then ordinaria + ordinaria / 3 else ordinaria

/-! ## Art. 94 — Competenza per territorio -/

/-- Venue criteria. -/
inductive Foro
  | art8cpp
  | luogoAccertamento
  | domicilioFiscale
  | primaIscrizioneNotizia
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 94 1
If venue for artt. 74–85 cannot be fixed under art. 8 c.p.p., the judge of the
place of ascertainment. -/
def foroResiduale (determinabileArt8 : Bool) : Foro :=
  if determinabileArt8 then .art8cpp else .luogoAccertamento

/-- @fonte tu_sanzioni 94 2
For the crimes of «capo II, sezione II, del presente titolo» the crime is
committed at the taxpayer's fiscal domicile; if abroad, the place of
ascertainment.
@parziale which articles form capo II sezione II is not in the data; taken
as input. -/
def foroDichiarativi (capoIISezII domicilioEstero : Bool) : Option Foro :=
  if !capoIISezII then none else some (if domicilioEstero then .luogoAccertamento else .domicilioFiscale)

/-- @fonte tu_sanzioni 94 3
Art. 79 c. 2 with invoices issued in several districts: the judge of one of
those places where the prosecutor who first registered the notice of crime
(art. 335 c.p.p.) sits. -/
def foroFattureMultiple (piuCircondari : Bool) : Option Foro :=
  if piuCircondari then some .primaIscrizioneNotizia else none

/-! ## Art. 95 — Custodia giudiziale -/

/-- @fonte tu_sanzioni 95 1
Goods seized in tax-crime proceedings, other than money and financial
assets, may be entrusted in judicial custody to the tax administration
bodies requesting them for operational needs. -/
def affidabileInCustodia (denaroODisponibilitaFinanziarie richiesta : Bool) : Bool :=
  !denaroODisponibilitaFinanziarie && richiesta

/-- @fonte tu_sanzioni 95 1-bis
Those goods, once definitively confiscated, «sono assegnati, a richiesta, agli
organi dell'amministrazione finanziaria». -/
def assegnazioneDopoConfisca (confiscaDefinitiva richiesta : Bool) : Bool := confiscaDefinitiva && richiesta

/-! ## Art. 96 — Principio di specialita' -/

/-- Which provision applies. -/
inductive Disposizione
  | penale | amministrativa
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 96 1
When the same fact is punished by artt. 74–85 and by an administrative
sanction, «si applica la disposizione speciale» (which one is special is a
matter of comparison of the two, input). -/
def disposizioneApplicabile (penaleSpeciale : Bool) : Disposizione :=
  if penaleSpeciale then .penale else .amministrativa

/-- @fonte tu_sanzioni 96 2
The administrative liability of the persons of art. 12 c. 1 who are not
natural persons participating in the crime remains, and so does that of
entities under art. 98 c. 3. -/
def responsabilitaAmministrativaPermane (soggettoArt12c1 personaFisicaConcorrente enteArt98c3 : Bool) : Bool :=
  (soggettoArt12c1 && !personaFisicaConcorrente) || enteArt98c3

/-! ## Art. 97 — Procedimento penale e processo tributario -/

/-- @fonte tu_sanzioni 97 1
Assessment and tax process «non possono essere sospesi» because of the
criminal proceeding on the same facts. -/
def sospensionePerPendenzaPenale (_pendente : Bool) : Bool := false

/-- @fonte tu_sanzioni 97 2
Final tax judgments and final administrative assessments (also by adhesion)
on the same facts «possono essere acquisiti nel processo penale ai fini della
prova». -/
def acquisibileNelPenale (irrevocabileODefinitivo stessiFatti : Bool) : Bool :=
  irrevocabileODefinitivo && stessiFatti

/-! ## Art. 98 — Sanzioni amministrative per violazioni penalmente rilevanti -/

/-- @fonte tu_sanzioni 98 1
«L'ufficio competente irroga le sanzioni amministrative relative alle
violazioni tributarie fatte oggetto di notizia di reato.» The notice of crime
does not stop the imposition. -/
def irrogaNonostanteNotiziaDiReato (violazioneAccertata _notiziaDiReato : Bool) : Bool :=
  violazioneAccertata

/-- Outcome of the criminal proceeding for art. 98. -/
inductive EsitoProcedimento
  | pendente
  | archiviazione
  | assoluzioneProscioglimentoNonRilevante
  | condanna
  deriving DecidableEq, Repr

/-- @fonte tu_sanzioni 98 2
The sanctions are not enforceable against persons other than those of art. 96
c. 2 unless the proceeding ends with dismissal or an irrevocable acquittal
excluding criminal relevance (artt. 119, 124 TU giustizia tributaria aside);
collection terms run from the communication of that measure. -/
def eseguibile (soggettoArt96c2 : Bool) (e : EsitoProcedimento) : Bool :=
  soggettoArt96c2 || e == .archiviazione || e == .assoluzioneProscioglimentoNonRilevante

/-- @fonte tu_sanzioni 98 3
C. 2 also applies to a sanction on an entity when it can receive the sanction
of art. 25-quinquiesdecies D.Lgs. 231/2001. -/
def eseguibileEnte (sanzione231Possibile : Bool) (e : EsitoProcedimento) : Bool :=
  eseguibile (!sanzione231Possibile) e

/-- @fonte tu_sanzioni 98 4
With a single sanction under art. 13 for violations only some of which are
criminally relevant, c. 2 operates only on the part exceeding the sanction
for the non-criminal ones. Returns the enforceable part. -/
def parteEseguibileUnica (unica sanzioneNonPenali : Euro) (e : EsitoProcedimento) (soggettoArt96c2 : Bool) : Euro :=
  if eseguibile soggettoArt96c2 e then unica else min unica sanzioneNonPenali

/-! ## Art. 100 — Atti falsi e dati non veri -/

/-- @fonte tu_sanzioni 100 1
In voluntary disclosure (art. 5-quater D.L. 167/1990), the author of the art.
58 c. 1 TU adempimenti violation exhibiting false documents or untrue data:
«reclusione da un anno e sei mesi a sei anni». -/
def falsoCollaborazioneVolontaria (attiFalsiODatiNonVeri : Bool) : Option Reclusione :=
  if attiFalsiODatiNonVeri then some ⟨18, 72⟩ else none

/-- @fonte tu_sanzioni 100 2
The author must give the assisting professional a sworn declaration that the
documents are not false and the data are true. Whether the duty is met. -/
def dichiarazioneSostitutivaRilasciata (rilasciata : Bool) : Bool := rilasciata

/-- @fonte tu_sanzioni 100 3
False documents or untrue data after requests under artt. 159 and 161 TU
adempimenti: punished under art. 76 d.P.R. 445/2000; for untrue data only if
the requests reveal crimes of this chapter (other than cc. 1–2). Whether art.
76 d.P.R. 445/2000 applies. -/
def falsoRichiesteControllo (documentiFalsi datiNonVeri fattispecieDelCapo : Bool) : Bool :=
  documentiFalsi || (datiNonVeri && fattispecieDelCapo)

/-! ## Art. 101 — Abrogazioni (c. 3) -/

/-- @fonte tu_sanzioni 101 3
Save otherwise provided and incompatibility repeal, references to provisions
expressly repealed by c. 1 «si intende alle corrispondenti disposizioni del
presente testo unico, come riportate da ciascun articolo» (the
correspondence is the table in the article headings, input). -/
def rinvioAbrogate (corrispondenza : Nat → Option Nat) (abrogataC1 : Bool) (disposizione : Nat) : Option Nat :=
  if abrogataC1 then corrispondenza disposizione else none

/-! ## Art. 102 — Decorrenza degli effetti -/

/-- @fonte tu_sanzioni 102 1
«Le disposizioni del presente testo unico si applicano a decorrere dal 1°
gennaio 2027.» Whether the TU applies on date `d`. (Art. 101 c. 1 ties the
repeals to the same date.) -/
def tuSanzioniApplicabile (d : Data) : Bool := Data.le ⟨2027, 1, 1⟩ d

theorem tu_sanzioni_non_applicabile_2026 : tuSanzioniApplicabile ⟨2026, 12, 31⟩ = false := by decide
theorem tu_sanzioni_applicabile_2027 : tuSanzioniApplicabile ⟨2027, 1, 1⟩ = true := by decide

/-!
Commi with no rule content of their own:

@nonnormativo tu_sanzioni 95 2 saving clause: other acts' provisions (D.L. 112/2008 art. 61 c. 23, D.L. 143/2008 art. 2) remain in force
@nonnormativo tu_sanzioni 99 1 delegation to a ministerial decree on how to document payment of the debts
@nonnormativo tu_sanzioni 101 1 list of repealed provisions
@nonnormativo tu_sanzioni 101 2 list of provisions that remain repealed
-/

end LeanLeggi.Codice.Sanzioni
