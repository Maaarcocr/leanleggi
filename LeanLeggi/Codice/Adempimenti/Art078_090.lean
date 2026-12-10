import LeanLeggi.Codice.Adempimenti.VocabolarioA
/-!
# TU adempimenti e accertamento, artt. 78–90: CAF, visto di conformita',
certificazione tributaria, assistenza dei sostituti, facilitazioni, concordato
preventivo biennale (finalita' e ambito)

@nonnormativo tu_adempimenti 86 1 b delegation: ministerial regulation on checks and refunds for assisted taxpayers
@nonnormativo tu_adempimenti 86 1 c delegation: ministerial regulation on guarantees for damages to taxpayers
@nonnormativo tu_adempimenti 86 1 d delegation: further implementing provisions by ministerial regulation
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-! ## Art. 78 — Soggetti che possono costituire i CAF -/

/-- Founders of a CAF, art. 78 c. 1 a)–f). -/
inductive FondatoreCaf
  /-- a) employers' unions in the CNEL, founded ≥ 10 years ago -/
  | associazioneImprenditoriCnel (anni : Nat)
  /-- b) other employers' unions ≥ 10 years with national relevance:
  members ≥ 5 % of the category, structures in ≥ 30 provinces -/
  | associazioneImprenditori (anni : Nat) (associati appartenentiCategoria province : Nat) (riconosciuta : Bool)
  /-- c) member organizations, delegated by the national association -/
  | organizzazioneAderente (delegata : Bool)
  /-- d) workers' and pensioners' unions with ≥ 50,000 members -/
  | sindacatoLavoratori (aderenti : Nat)
  /-- e) withholding agents (TU versamenti art. 33) with ≥ 50,000 employees -/
  | sostituto (dipendenti : Nat)
  /-- f) workers' associations promoting a patronato, ≥ 50,000 members -/
  | patronato (aderenti : Nat)
  deriving Repr

/-- @fonte tu_adempimenti 78 1 a
Employers' unions in the CNEL, «istituite da almeno dieci anni». -/
def abilitato78a (anni : Nat) : Bool := anni ≥ 10
/-- @fonte tu_adempimenti 78 1 b
Other employers' unions ≥ 10 years, recognised by the Agency: members «almeno
pari al cinque per cento» of the category and structures «in almeno 30
province». -/
def abilitato78b (anni associati appartenenti province : Nat) (riconosciuta : Bool) : Bool :=
  anni ≥ 10 && 100 * associati ≥ 5 * appartenenti && province ≥ 30 && riconosciuta
/-- @fonte tu_adempimenti 78 1 c
Member organizations, «previa delega della propria associazione nazionale». -/
def abilitato78c (delegata : Bool) : Bool := delegata
/-- @fonte tu_adempimenti 78 1 d
Workers' and pensioners' unions with «almeno cinquantamila aderenti». -/
def abilitato78d (aderenti : Nat) : Bool := aderenti ≥ 50000
/-- @fonte tu_adempimenti 78 1 e
Withholding agents with «almeno cinquantamila dipendenti». -/
def abilitato78e (dipendenti : Nat) : Bool := dipendenti ≥ 50000
/-- @fonte tu_adempimenti 78 1 f
Patronato-promoting workers' associations with ≥ 50,000 members. -/
def abilitato78f (aderenti : Nat) : Bool := aderenti ≥ 50000

/-- @fonte tu_adempimenti 78 1
Who may set up a CAF. -/
def puoCostituireCaf : FondatoreCaf → Bool
  | .associazioneImprenditoriCnel a => abilitato78a a
  | .associazioneImprenditori a s n p r => abilitato78b a s n p r
  | .organizzazioneAderente d => abilitato78c d
  | .sindacatoLavoratori n => abilitato78d n
  | .sostituto n => abilitato78e n
  | .patronato n => abilitato78f n

/-- CAF for businesses (a–c) vs for employees (d–f). -/
def cafImprese : FondatoreCaf → Bool
  | .associazioneImprenditoriCnel _ | .associazioneImprenditori .. | .organizzazioneAderente _ => true
  | _ => false

/-! ## Art. 79 — Requisiti soggettivi -/

/-- @fonte tu_adempimenti 79 1
CAFs are «societa' di capitali» whose object includes the art. 80 activities. -/
def formaCafRegolare (societaDiCapitali oggettoAssistenza : Bool) : Bool := societaDiCapitali && oggettoAssistenza

/-- @fonte tu_adempimenti 79 2
One or more managers chosen among registered accountants (also employees). -/
def responsabiliRegolari (responsabili : List Bool) : Bool :=
  !responsabili.isEmpty && responsabili.all id

/-- @fonte tu_adempimenti 79 3
Activity only «previa autorizzazione dell'Agenzia delle entrate». -/
def cafOperativo (autorizzato : Bool) : Bool := autorizzato

/-! ## Art. 80 — Attivita' -/

/-- @fonte tu_adempimenti 80 1
Business CAFs assist businesses, excluding IRES companies bound to appoint a
board of auditors and those outside ISA, except cooperatives in recognised
national associations. -/
def impresaAssistibile (iresConCollegioSindacale fuoriIsa cooperativaRiconosciuta : Bool) : Bool :=
  !iresConCollegioSindacale && (!fuoriIsa || cooperativaRiconosciuta)

/-- @fonte tu_adempimenti 80 2
Employee CAFs assist taxpayers without self-employment or business income
(TU redditi artt. 55 c. 1 and 64). -/
def contribuenteAssistibileCafDipendenti (redditoAutonomoOImpresa : Bool) : Bool := !redditoAutonomoOImpresa

/-- Activities of c. 3. -/
inductive AttivitaCaf
  | predisposizioneDichiarazioni | scrittureContabili | vistoConformitaDati
  | consegnaCopia | comunicazioneSostituto | invioDichiarazioni
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 80 3 a
Prepare returns and other tax fulfilments. -/
def attivitaA : AttivitaCaf := .predisposizioneDichiarazioni
/-- @fonte tu_adempimenti 80 3 b
Keep accounting records. -/
def attivitaB : AttivitaCaf := .scrittureContabili
/-- @fonte tu_adempimenti 80 3 c
Check that the return data match the documentation. -/
def attivitaC : AttivitaCaf := .vistoConformitaDati
/-- @fonte tu_adempimenti 80 3 d
Give the taxpayer a copy of the return and liquidation schedule. -/
def attivitaD : AttivitaCaf := .consegnaCopia
/-- @fonte tu_adempimenti 80 3 e
Tell the withholding agent the final result for the year-end adjustment. -/
def attivitaE : AttivitaCaf := .comunicazioneSostituto
/-- @fonte tu_adempimenti 80 3 f
Send returns and the 8/5/2 per mille choices. -/
def attivitaF : AttivitaCaf := .invioDichiarazioni

/-- @fonte tu_adempimenti 80 3
CAFs assist taxpayers who request it, in particular a)–f). -/
def attivitaCaf : List AttivitaCaf := [attivitaA, attivitaB, attivitaC, attivitaD, attivitaE, attivitaF]

/-- @fonte tu_adempimenti 80 4
For employees and assimilated (TU redditi artt. 51, 52 c. 1 a), e), i) — not
MEP allowances — and o), and art. 51 c. 2 a)), employee CAFs perform c)–f)
with service levels set by provvedimento. -/
def attivita730 : List AttivitaCaf := [attivitaC, attivitaD, attivitaE, attivitaF]

/-- @fonte tu_adempimenti 80 5
From 2024 the simplified return (c. 4 and art. 83) is open to other natural
persons, for the income types gradually set by provvedimento. -/
def modelloSemplificatoAmmesso (anno : Nat) (redditoDipendente tipologiaAmmessaDaProvvedimento : Bool) : Bool :=
  redditoDipendente || (anno ≥ 2024 && tipologiaAmmessaDaProvvedimento)

/-! ## Art. 81 — Responsabili dei centri -/

/-- @fonte tu_adempimenti 81 1 a
Business-CAF manager: on request, visto that return data match documents and
books, and books match accounting documents. -/
def vistoImprese (datiConformiDocumenti scrittureConformi : Bool) : Bool :=
  datiConformiDocumenti && scrittureConformi

/-- @fonte tu_adempimenti 81 1 b
Asseverazione that ISA data match books and other suitable documents. -/
def asseverazioneIsa (datiIsaConformi : Bool) : Bool := datiIsaConformi

/-- @fonte tu_adempimenti 81 1
On the taxpayer's request. -/
def rilascioSuRichiesta (richiesta esito : Bool) : Bool := richiesta && esito

/-- @fonte tu_adempimenti 81 2
Employee-CAF manager: a) on request, visto on unified returns; b) after the
art. 80 c. 3 c) check, visto on returns. -/
def vistoDipendenti (richiesta controlloC3c datiConformi : Bool) : Bool :=
  (richiesta || controlloC3c) && datiConformi

/-- @fonte tu_adempimenti 81 3
Professionals of D.P.R. 322/1998 art. 3 c. 3 a)–b) may give the visto and
asseverazione of cc. 1 and 2 a) for returns they prepared. -/
def professionistaPuoVistare (abilitatoArt3c3ab predispostaDaLui richiesta : Bool) : Bool :=
  abilitatoArt3c3ab && predispostaDaLui && richiesta

/-! ## Art. 82 — Certificazione tributaria -/

/-- @fonte tu_adempimenti 82 1
Auditors registered as accountants or labour consultants with ≥ 5 years of
practice may certify businesses in ordinary accounting whose books they kept
in that period. -/
def puoCertificare (anniProfessione : Nat) (contabilitaOrdinaria haTenutoScritture : Bool) : Bool :=
  anniProfessione ≥ 5 && contabilitaOrdinaria && haTenutoScritture

/-- @fonte tu_adempimenti 82 2
Only if the visto (81.1 a)) and, if ISA apply, the asseverazione (81.1 b))
were given, and the substantive rules and yearly ministerial checks done. -/
def certificazioneRilasciabile (visto isaApplicabili asseverazione controlliDecreto : Bool) : Bool :=
  visto && (!isaApplicabili || asseverazione) && controlliDecreto

/-- @fonte tu_adempimenti 82 3 a
No inductive assessments (artt. 254 c. 2, 285). -/
def accertamentoInduttivoAmmesso (certificazioneRegolare : Bool) : Bool := !certificazioneRegolare

/-- @fonte tu_adempimenti 82 3 b
On appeal, roll entry only after the first-instance judgment (TU giustizia
art. 126); TU versamenti art. 94 if the adjustment concerns only uncertified
income. -/
def iscrizioneDopoPrimoGrado (certificazioneRegolare soloRedditiNonCertificati : Bool) : Bool :=
  certificazioneRegolare && !soloRedditiNonCertificati

/-- @fonte tu_adempimenti 82 3
Effects for periods with a regular certification. -/
def effettiCertificazione (regolare : Bool) : Bool × Bool := (!regolare, regolare)

/-! ## Art. 83 — Assistenza dei sostituti -/

/-- @fonte tu_adempimenti 83 1
Agents paying employment income (TU redditi artt. 51, 52 c. 1 a), e), i) —
not MEPs —, o)) may assist their employees. -/
def sostitutoPuoAssistere (erogaRedditiDipendenti : Bool) : Bool := erogaRedditiDipendenti

/-- Activities of an assisting agent. -/
inductive AttivitaSostituto | ricezione | elaborazione | consegnaCopia | conguaglio | invio
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 83 2 a
Receive returns and 8/5/2 per mille forms. -/
def sost83a : AttivitaSostituto := .ricezione
/-- @fonte tu_adempimenti 83 2 b
Prepare the returns. -/
def sost83b : AttivitaSostituto := .elaborazione
/-- @fonte tu_adempimenti 83 2 c
Give copy of return and liquidation schedule. -/
def sost83c : AttivitaSostituto := .consegnaCopia
/-- @fonte tu_adempimenti 83 2 d
Make the adjustment (conguaglio). -/
def sost83d : AttivitaSostituto := .conguaglio
/-- @fonte tu_adempimenti 83 2 e
Send returns and choices. -/
def sost83e : AttivitaSostituto := .invio
/-- @fonte tu_adempimenti 83 2
Agents giving assistance perform a)–e). -/
def attivitaSostituto : List AttivitaSostituto := [sost83a, sost83b, sost83c, sost83d, sost83e]

/-- @fonte tu_adempimenti 83 3
Applies to agents who tell employees «entro il 15 gennaio di ogni anno» that
they will assist. -/
def assistenzaSostitutoAttiva (comunicazione : Data) : Bool := entro comunicazione ⟨comunicazione.anno, 1, 15⟩

/-- @fonte tu_adempimenti 83 3 a
Formal check of the return on its own data, including limits on deductions
and credits. -/
def controlloFormaleSostituto (regolare : Bool) : Bool := regolare

/-- @fonte tu_adempimenti 83 3 b
Copy given before transmission. -/
def consegnaPrimaDellInvio (consegna invio : Data) : Bool := consegna.leB invio

/-- @fonte tu_adempimenti 83 3 c
Telematic transmission by: 15 June (filed by 31 May); 29 June (1–20 June);
23 July (21 June–15 July); 15 September (16 July–31 August); 30 September
(1–30 September). `none` if filed outside these windows. -/
def scadenzaTrasmissioneSostituto (presentazione : Data) : Option Data :=
  let a := presentazione.anno
  let k := presentazione.chiave
  if k ≤ (Data.mk a 5 31).chiave then some ⟨a, 6, 15⟩
  else if k ≤ (Data.mk a 6 20).chiave then some ⟨a, 6, 29⟩
  else if k ≤ (Data.mk a 7 15).chiave then some ⟨a, 7, 23⟩
  else if k ≤ (Data.mk a 8 31).chiave then some ⟨a, 9, 15⟩
  else if k ≤ (Data.mk a 9 30).chiave then some ⟨a, 9, 30⟩
  else none

theorem trasmissione_luglio : scadenzaTrasmissioneSostituto ⟨2027, 7, 1⟩ = some ⟨2027, 7, 23⟩ := by decide

/-- @fonte tu_adempimenti 83 3 d
Final result communicated telematically within the c) terms. -/
def risultatoTempestivo (presentazione comunicazione : Data) : Bool :=
  (scadenzaTrasmissioneSostituto presentazione).any (entro comunicazione)

/-- @fonte tu_adempimenti 83 3 e
Copies kept «fino al 31 dicembre del secondo anno successivo a quello di
presentazione». -/
def fineConservazioneSostituto (annoPresentazione : Nat) : Data := ⟨annoPresentazione + 2, 12, 31⟩

/-- @fonte tu_adempimenti 83 4
Agents not assisting must still let CAFs collect the documents for art. 80
c. 3 c)–f). -/
def obbligoConsentireRaccolta (prestaAssistenza : Bool) : Bool := !prestaAssistenza

/-- @fonte tu_adempimenti 83 5
Agents apply the CAF result: debt (balance and advance) added to, credit
deducted from, the withholdings of the current period. -/
def ritenuteDopoConguaglio (ritenuteOrdinarie debitoSaldoAcconto credito : Euro) : Euro :=
  ritenuteOrdinarie + debitoSaldoAcconto - credito

/-! ## Art. 84 — Ampliamento dell'assistenza fiscale -/

/-- @fonte tu_adempimenti 84 1
Employees without a withholding agent bound to the adjustment may still file
the simplified return via art. 80 c. 4 subjects and D.L. 203/2005 assistants. -/
def puoUsareModelloSemplificato (anno : Nat) (redditoDipendente sostitutoPerConguaglio : Bool) : Bool :=
  redditoDipendente && (!sostitutoPerConguaglio || anno ≥ 2024)

/-- @fonte tu_adempimenti 84 2
From 2024 also with an agent bound to the adjustment; debts paid by the
D.P.R. 435/2001 art. 17 terms; direct filers get a prefilled payment form. -/
def versamentoAutonomo (anno : Nat) (sostitutoPerConguaglio : Bool) : Bool :=
  !sostitutoPerConguaglio || anno ≥ 2024

/-- @fonte tu_adempimenti 84 3
On a debt, the assistant sends the payment form telematically or hands it to
the taxpayer «entro il decimo giorno antecedente la scadenza». -/
def consegnaDelegaTempestiva (scadenzaPagamento consegna : Data) : Bool :=
  entro consegna (scadenzaPagamento.menoGiorni 10)

/-! ## Art. 85 — Compensi -/

/-- @fonte tu_adempimenti 85 1
State-paid fee: «euro 14 per ciascuna dichiarazione» and «euro 26» for a
joint return (base amounts before c. 3 indexation). -/
def compensoBase (congiunta : Bool) : Euro := if congiunta then 2600 else 1400

/-- @fonte tu_adempimenti 85 2
No fee to agents for the art. 83 c. 5 adjustment; fees are outside VAT. -/
def compensoSostitutoConguaglio : Euro := 0
def compensoImponibileIva : Bool := false

/-- @fonte tu_adempimenti 85 3
Annual indexation by the ISTAT FOI index change of the previous year
(per mille). -/
def compensoAdeguato (compenso : Euro) (variazioneFoiPermille : Int) : Euro :=
  compenso + compenso * variazioneFoiPermille / 1000

/-- @fonte tu_adempimenti 85 4
Fees may be remodulated by decree «senza incremento di oneri» for the State
and for direct filers. Constraint on a remodulation. -/
def rimodulazioneAmmessa (oneriPrima oneriDopo : Euro) : Bool := oneriDopo ≤ oneriPrima

/-! ## Art. 86 — Attuazione -/

/-- @fonte tu_adempimenti 86 1 a
Criteria for authorization, register, supervision set by regulation; transfers
of CAF shares «deve in ogni caso essere posto in essere tra i soggetti
autorizzati alla costituzione dei centri stessi». @parziale authorization
criteria are delegated. -/
def trasferimentoQuoteCafAmmesso (cedente cessionario : FondatoreCaf) : Bool :=
  puoCostituireCaf cedente && puoCostituireCaf cessionario

/-- @fonte tu_adempimenti 86 1
Regulations under L. 400/1988 art. 17 c. 3 on a)–d). @parziale only the
share-transfer constraint of a) has rule content. -/
def regolamentiArt86 : List String := ["autorizzazione e albo", "controlli e rimborsi", "garanzie", "altre"]

/-! ## Art. 87 — Contante per turisti stranieri -/

/-- @fonte tu_adempimenti 87 1
Cash limit raised to 15,000 euro for tourism purchases by non-Italian
non-resident individuals from retailers (TU IVA artt. 81, 141), if a) and b)
are met. -/
def limiteContanteTuristi : Euro := 1500000

/-- @fonte tu_adempimenti 87 1 a
Passport copy and self-certification of foreign citizenship and residence at
the time of the operation. -/
def adempimento87a (passaporto autocertificazione : Bool) : Bool := passaporto && autocertificazione

/-- @fonte tu_adempimenti 87 1 b
Cash deposited «nel primo giorno feriale successivo» in the seller's account,
with the c. 2 receipt. `primoFeriale` = first working day after the sale
(input: holidays are outside the code). -/
def adempimento87b (versamento primoFeriale : Data) (ricevutaConsegnata : Bool) : Bool :=
  versamento.leB primoFeriale && ricevutaConsegnata

/-- @fonte tu_adempimenti 87 2
Only for sellers who sent the prior communication naming the account. -/
def regimeTuristiApplicabile (comunicazionePreventivaConConto : Bool) : Bool := comunicazionePreventivaConConto

/-- The art. 49 c. 1 D.Lgs. 231/2007 limit forbids transfers «di importo pari
o superiore» to it; the raised limit works the same way, so 15,000 euro
itself is not allowed. -/
def pagamentoContanteLecito (importo limiteOrdinario : Euro) (straniero nonResidente a b comunicazione : Bool) : Bool :=
  importo < limiteOrdinario ||
  (straniero && nonResidente && a && b && comunicazione && importo < limiteContanteTuristi)

theorem turisti_15000_escluso : pagamentoContanteLecito 1500000 500000 true true true true true = false := by decide

/-- @fonte tu_adempimenti 87 3
Operations «di importo unitario non inferiore ad euro 1.000» are reported to
the Agency. -/
def operazioneTuristaDaComunicare (importo : Euro) : Bool := importo ≥ 100000

/-! ## Art. 88 — Crediti d'imposta non indicati -/

/-- @fonte tu_adempimenti 88 1
Failing to state due tax credits in the return «non comporta la decadenza dal
beneficio», for returns of periods after the one in progress at 31 Dec 2022;
for State/de minimis aid D.M. 115/2017 art. 17 c. 2 still applies. Returns
whether non-indication causes forfeiture; `none` where this article does not
decide (earlier periods, aid governed by D.M. 115/2017, or credits not due,
which the article does not cover: «se spettanti»). -/
def decadenzaPerMancataIndicazione (spettante aiutoDiStato : Bool) (periodo : Nat) : Option Bool :=
  if periodo ≤ 2022 || aiutoDiStato || !spettante then none else some false

/-! ## Artt. 89–90 — Concordato preventivo biennale -/

/-- @fonte tu_adempimenti 89 1
Who may access the concordato preventivo biennale: «i contribuenti di minori
dimensioni, titolari di reddito di impresa e di lavoro autonomo derivante
dall'esercizio di arti e professioni che svolgono attivita' nel territorio
dello Stato», under the conditions of the chapter (artt. 91 ff., input). -/
def puoAccedereConcordato (minoriDimensioni redditoImpresaOArtiProfessioni attivitaInItalia
    condizioniCapo : Bool) : Bool :=
  minoriDimensioni && redditoImpresaOArtiProfessioni && attivitaInItalia && condizioniCapo

/-- @fonte tu_adempimenti 90 1
The Agency proposes a two-year definition of business or professional income
(income taxes) and of the IRAP net production value. -/
structure PropostaConcordato where
  redditoProposto : Euro
  valoreProduzioneNetta : Euro
  periodi : List Nat
  deriving Repr

def durataConcordato : Nat := 2

/-- @fonte tu_adempimenti 90 2
For flat-rate (forfetario) taxpayers, for 2024 only, the concordato is limited
to one year. -/
def durataConcordatoPer (forfetario : Bool) (primoPeriodo : Nat) : Nat :=
  if forfetario && primoPeriodo == 2024 then 1 else durataConcordato

end LeanLeggi.Codice.Adempimenti
