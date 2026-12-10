import LeanLeggi.Codice.Registro.Allegato3Tariffa
/-!
# TU imposta di registro: imposta di bollo (artt. 152–166) and special
provisions (artt. 167–170)
-/
namespace LeanLeggi.Codice.Registro
open LeanLeggi.Codice

/-! ## Art. 152 — Bollo sulle fatture elettroniche -/

/-- @fonte tu_registro 152 1
The Agenzia integrates e-invoices (SdI, TU IVA art. 74 cc. 3–4) lacking the
stamp-duty annotation through automated procedures (else this title applies);
for late, omitted or short payment it communicates duty, the TU sanzioni art.
38 c. 1 sanction and interest; if not paid «entro trenta giorni dal
ricevimento della comunicazione», the amount is enrolled definitively. Applies
to invoices sent from 1 January 2021. Returns whether enrolment follows. -/
def iscrizioneARuoloFattureElettroniche (ricevimento : Giorno) (pagamento : Option Giorno) (pagatoIntero : Bool) : Bool :=
  match pagamento with
  | some p => !(entro ricevimento 30 p && pagatoIntero)
  | none => true

def dovutoComunicazioneFE (imposta sanzione38 interessi : Euro) : Euro := imposta + sanzione38 + interessi

/-- @fonte tu_registro 152 2
Payment without interest or sanctions may be deferred: a) Q1 duty to the Q2
deadline if Q1 duty < 5,000 euro; b) Q1+Q2 duty to the Q3 deadline if their
total < 5,000 euro. Returns the quarter whose deadline applies to the duty of
quarter `q` (1–4). -/
def trimestreVersamentoFE (q : Nat) (impostaQ1 impostaQ2 : Euro) : Nat :=
  if q == 1 then
    if impostaQ1 + impostaQ2 < 500000 then 3 else if impostaQ1 < 500000 then 2 else 1
  else if q == 2 then
    if impostaQ1 + impostaQ2 < 500000 then 3 else 2
  else q

theorem fe : trimestreVersamentoFE 1 100000 100000 = 3 ∧ trimestreVersamentoFE 1 100000 450000 = 2 := by decide

/-! ## Art. 153 — Riscossione coattiva -/

/-- @fonte tu_registro 153 1
Coercive collection by roll under TU versamenti parte I, titolo V.
@parziale external reference -/
def modoRiscossioneCoattivaBollo : String := "ruolo (TU versamenti, parte I, titolo V)"

/-- The input variant of `bolloSentenzePenali`: the tariff rule as an amount. -/
def bolloSentenzePenaliDa (regolaArt16Tariffa : Euro) : Euro := regolaArt16Tariffa

/-- @fonte tu_registro 153 2
«Per l'imposta dovuta sulle sentenze e i decreti penali si applica l'articolo
16 della parte I della tariffa»: c. 1 b), «sentenze e decreti penali di
condanna; sentenze penali della Corte di cassazione e del tribunale supremo
militare che respingono o dichiarano inammissibile il ricorso di parte;
sentenze di non doversi procedere per remissione anche tacita di querela, per
ogni foglio euro 16,00», paid under TU versamenti art. 3; nota 1: on
judgments of non-prosecution for withdrawal of the complaint, borne by the
person withdrawing it. Returns the duty and who bears it. -/
def bolloSentenzePenali (fogli : Nat) (nonDoversiProcederePerRemissione ricorsoRespinto : Bool) :
    Euro × Allegati.DebitoreBolloPenale :=
  (Allegati.impostaVoce .I_16_1_b { fogli := fogli },
   Allegati.debitoreSentenzaPenale nonDoversiProcederePerRemissione ricorsoRespinto)

theorem sentenzaPenaleTreFogli : (bolloSentenzePenali 3 false false).1 = 4800 := by decide

/-! ## Art. 154 — Procedimenti giurisdizionali -/

/-- @fonte tu_registro 154 1
In proceedings (incl. enforcement) before ordinary and special courts, duty due
from State administrations or legal-aid parties «e' prenotata a debito». -/
def bolloPrenotatoADebito (statoOPatrocinio : Bool) : Bool := statoOPatrocinio

/-! ## Art. 155 — Patrocinio a spese dello Stato -/

/-- @fonte tu_registro 155 1
Plain paper may be used for legal-aid parties only if each act and copy cites
the admission decree and, for documents to be produced in court, the purpose
of production. -/
def cartaLiberaAmmessa (estremiDecreto prodottoInGiudizio scopoIndicato : Bool) : Bool :=
  estremiDecreto && (!prodottoInGiudizio || scopoIndicato)

/-! ## Art. 156 — Obblighi di giudici, funzionari, arbitri -/

/-- @fonte tu_registro 156 1
Save artt. 157–158, judges, officials, clerks and arbitrators may not refuse
irregular documents, but must send them (or a copy) to the Agenzia for
regularization (art. 162) «entro trenta giorni» from receipt or from deposit
or publication of the measure or award. -/
def puoRifiutare (_irregolare : Bool) : Bool := false

def invioRegolarizzazioneTempestivo (ricevimento invio : Giorno) : Bool := entro ricevimento 30 invio

/-! ## Art. 157 — Titoli cambiari irregolari -/

/-- @fonte tu_registro 157 1
Bills, bank drafts and cheques are not enforceable titles unless duly stamped
from the outset (or, if from abroad, before use). -/
def titoloEsecutivo (bollatoRegolarmente : Bool) : Bool := bollatoRegolarmente

/-- @fonte tu_registro 157 2
The holder cannot exercise the rights on the instrument until duty and
sanctions are paid. -/
def dirittiCambiariEsercitabili (impostaPagata sanzioniPagate : Bool) : Bool := impostaPagata && sanzioniPagate

/-- @fonte tu_registro 157 3
The lack of enforceability is raised by the judge «anche d'ufficio». -/
def pronunciaInefficacia (bollatoRegolarmente _eccepitaDallaParte : Bool) : Bool := !bollatoRegolarmente

/-! ## Art. 158 — Protesti -/

/-- @fonte tu_registro 158 1
Notaries, bailiffs and municipal secretaries must state in the protest the
stamp duty paid on the bill. -/
def protestoRegolare (menzioneBollo : Bool) : Bool := menzioneBollo

/-! ## Art. 159 — Solidarietà -/

/-- Roles for art. 159. -/
inductive RuoloBollo
  /-- a) signs, receives, accepts, negotiates, mentions or attaches an irregular item -/
  | a_partecipante
  /-- b) uses a case-of-use item without stamping it first -/
  | b_utilizzatore
  /-- c. 2: received an irregular item it did not help form -/
  | ricevente (regolarizzatoEntro15Giorni : Bool)
  /-- c. 3: supplier of goods/services for e-invoices (also if issued by a third party) -/
  | cedentePrestatoreFE
  deriving DecidableEq, Repr

/-- @fonte tu_registro 159 1
Jointly liable for duty and sanctions: a) all parties that sign, receive,
accept, negotiate, mention or attach irregular items; b) those using
case-of-use items without stamping them first. -/
def solidaleBollo : RuoloBollo → Bool
  | .a_partecipante | .b_utilizzatore | .cedentePrestatoreFE => true
  | .ricevente r => !r

/-- @fonte tu_registro 159 2
A party receiving an irregular item it did not help form is free from
liability if «entro quindici giorni dalla data del ricevimento» it presents it
to the Agenzia and pays the duty alone; the violation is then charged only to
the offender. -/
theorem riceventeRegolarizza : solidaleBollo (.ricevente true) = false := rfl

/-- @fonte tu_registro 159 3
For SdI e-invoices the supplier is jointly liable even if a third party issued
the document on its behalf. -/
theorem cedenteFE : solidaleBollo .cedentePrestatoreFE = true := rfl

/-! ## Art. 160 — Patti sull'onere -/

/-- @fonte tu_registro 160 1
Agreements contrary to this title, including placing duty and sanctions on the
defaulting party or on whoever caused the use of irregular documents, «sono
nulli anche tra le parti». -/
def pattoBolloValido (contrarioAlTitolo : Bool) : Bool := !contrarioAlTitolo

/-! ## Art. 161 — Funzionari finanziari -/

/-- @fonte tu_registro 161 1
For acts formed by tax officials in office, sanctions apply «soltanto a carico
di colui che ha formato l'atto». -/
def sanzionatiAttoFunzionario (autore : String) (_altri : List String) : List String := [autore]

/-! ## Art. 162 — Regolarizzazione -/

/-- @fonte tu_registro 162 1
Items with unpaid or short duty are always regularized by paying the missing
duty «nella misura vigente al momento dell'accertamento della violazione». -/
def importoRegolarizzazione (misuraVigente : Giorno → Euro) (accertamento : Giorno) (pagato : Euro) : Euro :=
  max 0 (misuraVigente accertamento - pagato)

/-- @fonte tu_registro 162 2
Regularization is done only by the Agenzia, annotating on the item the sanction
paid. -/
def regolarizzazioneValida (daAgenzia annotazioneSanzione : Bool) : Bool := daAgenzia && annotazioneSanzione

/-- @fonte tu_registro 162 3
In the art. 156 case, regularization is on the original or copy sent. -/
def oggettoRegolarizzazione (casoArt156 originaleInviato : Bool) : String :=
  if casoArt156 then (if originaleInviato then "originale" else "copia inviata") else "atto"

/-! ## Art. 163 — Irreperibilità dei contrassegni -/

/-- @fonte tu_registro 163 1
Payment to the Agenzia's postal account is allowed when stamps are objectively
unobtainable and the act says so; the receipt, with the reason, is attached. -/
def versamentoPostaleAmmesso (impossibilitaOggettiva menzioneNellAtto ricevutaAllegata : Bool) (cambiale : Bool) : Bool :=
  !cambiale && impossibilitaOggettiva && menzioneNellAtto && ricevutaAllegata

/-- @fonte tu_registro 163 2
Bills and instruments taxed like bills: duty «esclusivamente» by contrassegni
from authorized intermediaries. -/
theorem cambialiSoloContrassegno (a b c : Bool) : versamentoPostaleAmmesso a b c true = false := by
  simp [versamentoPostaleAmmesso]

/-- @fonte tu_registro 163 3
Acts may be drafted without or with partial payment if presented for
regularization «entro cinque giorni dalla cessata impossibilita'», mentioned in
the act. -/
def regolarizzazioneTardivaAmmessa (cessazione presentazione : Giorno) (menzione : Bool) : Bool :=
  menzione && entro cessazione 5 presentazione

/-- @fonte tu_registro 163 4
Payment under cc. 1–3 entails no administrative sanction. -/
def sanzioneArt163 (pagatoSecondoCc1_3 : Bool) (sanzione : Euro) : Euro :=
  if pagatoSecondoCc1_3 then 0 else sanzione

/-! ## Art. 164 -/
/-! @nonnormativo tu_registro 164 1 allocation of sanction revenue under L. 168/1951 (internal accounting, no rule for taxpayers) -/

/-! ## Art. 165 — Distribuzione e aggio -/

/-- Distributors (art. 165). -/
inductive Distributore | rivenditoreMonopolio | ufficialeGiudiziario | altro
  deriving DecidableEq, Repr

/-- @fonte tu_registro 165 1
Telematic payment may be made at tobacconists, bailiffs and other distributors
authorized at 30 June 2004 to sell stamps, under an agreement with the
Agenzia. -/
def puoRiscuotere (autorizzatoAl30Giugno2004 convenzione : Bool) : Bool := autorizzatoAl30Giugno2004 && convenzione

/-- @fonte tu_registro 165 2
Commission: a) on telematic collections from 1 January 2017: 5 % tobacconists,
0.75 % bailiffs, 2 % others; b) on contrassegno issue: per the agreement. -/
def aggioTelematico (d : Distributore) (somme : Euro) : Euro :=
  match d with
  | .rivenditoreMonopolio => pct somme 5 100
  | .ufficialeGiudiziario => pct somme 75 10000
  | .altro => pct somme 2 100

/-- @fonte tu_registro 165 3
Agreed distributors are always liable for their assistants and must display the
notice «emissione e vendita di contrassegni per l'imposta di bollo». -/
def avvisoEsposto (esposto : Bool) : Bool := esposto

theorem aggio : aggioTelematico .ufficialeGiudiziario 1000000 = 7500 := by decide

/-! ## Art. 166 — Disposizioni transitorie -/

/-- @fonte tu_registro 166 1
Save the tariff and table, stamp-duty exemptions, reliefs and substitute
regimes in laws in force on 31 December 1972 apply until the term to be set
under L. 825/1971.
@parziale the end term is to be set by later provisions (none in the act) -/
def regimeAnte1973Vigente (previstoDaLeggeAl31_12_1972 terminiFissati : Bool) : Bool :=
  previstoDaLeggeAl31_12_1972 && !terminiFissati

/-! ## Art. 167 — Attività finanziarie emerse -/

/-- @fonte tu_registro 167 1
Financial assets disclosed under D.L. 78/2009 art. 13-bis and D.L. 350/2001
artt. 12, 15 bear an annual special stamp duty «del 4 per mille». -/
def bolloSpecialeEmersione (valore : Euro) : Euro := pct valore 4 1000

/-- @fonte tu_registro 167 2
Net of any stamp duty paid under tariff allegato 3 parte I art. 9 cc. 3–4. -/
def bolloSpecialeNetto (valore bolloArt9 : Euro) : Euro := max 0 (bolloSpecialeEmersione valore - bolloArt9)

/-- @fonte tu_registro 167 3
Intermediaries withhold it (or receive funds) and pay by 16 July each year on
the value still segregated at 31 December; if segregation ends during the
year, pro rata of the period. -/
def bolloSpecialeProRata (valore bolloArt9 : Euro) (giorniSegretazione giorniAnno : Int) : Euro :=
  if giorniAnno == 0 then 0 else bolloSpecialeNetto valore bolloArt9 * giorniSegretazione / giorniAnno

/-- @fonte tu_registro 167 4
Intermediaries report taxpayers on whom it was not applied; it is then enrolled
under TU versamenti art. 93. -/
def iscrizioneARuoloEmersione (applicataEVersata : Bool) : Bool := !applicataEVersata

/-- @fonte tu_registro 167 6
Assessment, collection and litigation follow the income-tax rules.
@parziale external reference -/
def regimeProceduraleEmersione : String := "imposte sui redditi"

/-! ## Art. 168 — IVAFE e attività detenute all'estero -/

/-- Kind of foreign holding. -/
inductive AttivitaEstera
  | prodottoFinanziario (paradisoFiscale : Bool)
  | contoOLibretto
  /-- crypto-assets held by residents (from 2023, in place of tariff art. 9 bollo) -/
  | criptoAttivita
  deriving DecidableEq, Repr

/-- @fonte tu_registro 168 1
From 2012, tax on financial products, current accounts and savings books held
abroad by residents; from 2023, a tax on crypto-assets held by residents in
place of tariff art. 9 stamp duty. -/
def soggettoIvafe (residente detenutoAllEstero : Bool) (a : AttivitaEstera) : Bool :=
  residente && (detenutoAllEstero || a == .criptoAttivita)

/-- @fonte tu_registro 168 2
Taxable persons: those of TU adempimenti art. 58 c. 1 (monitoring obligors). -/
def soggettoPassivoIvafe (obbligatoArt58c1 : Bool) : Bool := obbligatoArt58c1

/-- @fonte tu_registro 168 3
Due in proportion to the share and the holding period. -/
def proRataIvafe (imposta : Euro) (quota : Aliquota) (giorni giorniAnno : Int) : Euro :=
  if giorniAnno == 0 then 0 else applica imposta quota * giorni / giorniAnno

/-- @fonte tu_registro 168 4
2 per mille of the market value at year-end (or nominal/redemption value);
accounts and books: fixed as tariff art. 9 c. 3 a), b); non-natural persons
capped at 14,000 euro. -/
def ivafe (a : AttivitaEstera) (valore fissaConti : Euro) (personaFisica : Bool) (aliquotaCripto : Aliquota) : Euro :=
  let i := match a with
    | .prodottoFinanziario true => pct valore 4 1000
    | .prodottoFinanziario false => pct valore 2 1000
    | .contoOLibretto => fissaConti
    | .criptoAttivita => applica valore aliquotaCripto
  if personaFisica then i else min i 1400000

/-- @fonte tu_registro 168 4
For current accounts and savings books held abroad, «l'imposta è stabilita in
misura fissa pari a quella prevista dall'articolo 9, comma 3, lettere a) e b),
della parte I della tariffa»: 34,20 euro for natural persons, 118 euro (100
before D.L. 38/2026) for the others; the value-based part for financial
products as `ivafe`. -/
def fissaContiEsteri (personaFisica dalDL38 : Bool) : Euro :=
  Allegati.impostaVoce (if personaFisica then .I_9_3_a else .I_9_3_b dalDL38)

def ivafeConTariffa (a : AttivitaEstera) (valore : Euro) (personaFisica dalDL38 : Bool) (aliquotaCripto : Aliquota) : Euro :=
  ivafe a valore (fissaContiEsteri personaFisica dalDL38) personaFisica aliquotaCripto

theorem contoEsteroSocieta : ivafeConTariffa .contoOLibretto 0 false true (0, 1) = 11800 := by decide

/-- @fonte tu_registro 168 5
From 2024, 4 per mille for products held in privileged-tax states (D.M. 4 May
1999). -/
theorem paradiso : ivafe (.prodottoFinanziario true) 1000000 0 true (0, 1) = 4000 := by decide

/-- @fonte tu_registro 168 6
A credit equal to any wealth tax paid in the state of holding is deducted, up to
the tax. -/
def ivafeNetta (lorda patrimonialeEstera : Euro) : Euro := max 0 (lorda - patrimonialeEstera)

/-- @fonte tu_registro 168 7
Payment, assessment, collection, sanctions, refunds and litigation follow the
income-tax rules, including advances and balance.
@parziale external reference -/
def regimeProceduraleIvafe : String := "imposte sui redditi (acconto e saldo)"

/-! @nonnormativo tu_registro 168 8 the Agenzia director sets implementing rules for artt. 167-168 -/

/-! ## Art. 169 — Fondi immobiliari con apporto -/

/-- @fonte tu_registro 169 1
For contributions of immovables under L. 86/1994 art. 14-bis c. 1 (and
retrocessions under its c. 9) a single substitute tax of 516.46 euro replaces
registration, mortgage and cadastral taxes, on a denuncia filed by the
management company «entro sei mesi» from the first contribution. -/
def impostaSostitutivaFondi : Euro := 51646

def denunciaFondoTempestiva (apporto denuncia : Giorno) (giorniSeiMesi : Int) : Bool :=
  decide (denuncia ≤ apporto + giorniSeiMesi)

/-! ## Art. 170 — Compagnie portuali -/

/-- @fonte tu_registro 170 1
Transformation of port companies and groups into companies and cooperatives:
TU redditi art. 170 applies.
@parziale income-tax regime is external -/
def regimeRedditiPortuali (applicaArt170TUIR : Bool) : Bool := applicaArt170TUIR

/-- @fonte tu_registro 170 2
These operations bear a substitute tax for registration, mortgage, cadastral
taxes and government concession fees of 51.65 euro. -/
def impostaSostitutivaPortuali : Euro := 5165

/-- @fonte tu_registro 170 3
Also for moorers' and boatmen's groups transforming into companies or
cooperatives (c.c. book V, titles V–VI). -/
def ammessoRegimePortuale (compagniaPortuale ormeggiatoriBarcaioli : Bool) : Bool :=
  compagniaPortuale || ormeggiatoriBarcaioli

end LeanLeggi.Codice.Registro
