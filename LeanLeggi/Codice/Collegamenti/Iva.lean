import LeanLeggi.Codice.Iva.CollegamentiB
import LeanLeggi.Codice.Sanzioni.Art027_032
import LeanLeggi.Codice.Sanzioni.Art032bis_037
import LeanLeggi.Codice.Versamenti.Art001_010
import LeanLeggi.Codice.Versamenti.Art033_047
import LeanLeggi.Codice.ImposteRedditi.Art157_163
import LeanLeggi.Codice.ImposteRedditi.Art232_243
import LeanLeggi.Codice.Adempimenti.Art019_031
import LeanLeggi.Codice.Iva.AliquoteTabelle
import LeanLeggi.Codice.Registro.Allegato1
/-!
# TU IVA ↔ the other testi unici

The TU IVA hands several of its inputs to other testi unici: penalties (TU
sanzioni artt. 31, 32, 32-bis, 36, 38), payment deadlines and withholding (TU
versamenti artt. 8, 38), the loss of non-commercial status and the flat-rate
regime (TU imposte sui redditi artt. 158, 232–233), the simplified-accounting
thresholds and record keeping (TU adempimenti artt. 23, 29). This file computes
those inputs from the other acts' encodings, and proves where the linked texts
disagree.

Inventory: `data/collegamenti/iva.tsv`.
-/
namespace LeanLeggi.Codice.Collegamenti.Iva
open LeanLeggi.Codice LeanLeggi.Codice.Iva

/-! ## Art. 3 c. 11 ← TU redditi art. 158 -/

/-- @fonte tu_iva 3 11
@collega tu_imposte_redditi 158 1
@collega tu_imposte_redditi 158 4
The loss of non-commercial status computed by TU redditi art. 158 (prevailing
commercial activity for a whole period; not for ecclesiastical entities and
amateur sports associations). -/
def enteNonCommercialeIvaC (prevalenzaCommercialeIntero ecclesiasticoOSportivo : Bool) : Bool :=
  enteNonCommercialeIva (ImposteRedditi.ParteB.A158.perdeQualifica prevalenzaCommercialeIntero ecclesiasticoOSportivo)

theorem enteNonCommercialeIvaC_es :
    enteNonCommercialeIvaC true false = false ∧ enteNonCommercialeIvaC true true = true := by decide

/-! ## Art. 21 c. 3 ← TU sanzioni art. 32-bis -/

/-- @fonte tu_iva 21 3
@collega tu_sanzioni 32-bis 1
For a false declaration the office applies «la sanzione di cui all'articolo
32-bis»: 30 % of the difference between the tax due on actual EU use and the
tax invoiced. -/
def sanzioneDichiarazioneDiporto (d : DichiarazioneDiporto) (corrispettivo : Euro) (aliquotaPct : Int) : Euro :=
  if d.mendace then
    Sanzioni.dichiarazioneUtilizzoMendace (imposta (corrispettivo * d.percentualeEffettiva / 100) aliquotaPct)
      (imposta (corrispettivo * d.percentualeDichiarata / 100) aliquotaPct)
  else 0

/-- The penalty is 30 % of the amount the office recovers under art. 21 c. 3. -/
theorem sanzioneDiporto_30pct :
    let d : DichiarazioneDiporto := ⟨50, 80, false, true, true, true⟩
    (esitoDichiarazioneDiporto d 1000000 22).2.1 = 66000 ∧ sanzioneDichiarazioneDiporto d 1000000 22 = 19800 := by
  decide

/-! ## Artt. 53 c. 7, 64 c. 11 ← TU versamenti art. 8 -/

/-- @fonte tu_iva 53 7
@fonte tu_iva 64 11
@collega tu_versamenti 8 1
«entro il termine di cui all'articolo 8 del testo unico … del mese
successivo» to the extraction (art. 53 c. 7) or to the invoice (art. 64
c. 11): day 16 of the following month. -/
def terminePagamentoMeseSuccessivo (d : ParteB.Data) : Versamenti.Data :=
  let m := d.meseDi.add 1
  Versamenti.scadenzaUnitaria m.anno.toNat m.mese

theorem terminePagamento_es : terminePagamentoMeseSuccessivo ⟨2027, 12, 3⟩ = ⟨2028, 1, 16⟩ := by decide

/-! ## Art. 64 c. 14 ← TU sanzioni art. 31 c. 12 -/

/-- @fonte tu_iva 64 14
@collega tu_sanzioni 31 12
The customer of a logistics option whose tax was not due bears «la sanzione
di cui all'articolo 31, comma 12, primo periodo»: 250 to 10,000 euro, the
supplier jointly liable. -/
def sanzioneLogisticaNonDovuta (imposta : Euro) : Sanzioni.Forbice :=
  Sanzioni.reverseChargeAssoltoDalCedente imposta false

theorem sanzioneLogistica_es : sanzioneLogisticaNonDovuta 500000 = ⟨25000, 1000000⟩ := by decide

/-! ## Art. 67 c. 2 ← TU sanzioni art. 32 c. 6 -/

/-- @fonte tu_iva 67 2
@collega tu_sanzioni 32 6
The importer misusing or exceeding the plafond bears the art. 32 c. 6
penalty, unless a customs crime. -/
def sanzioneImportPlafondC (presuppostiMancanti oltreLimiti reatoDoganale : Bool) (imposta : Euro)
    (perMancataEsportazione : Bool) (giorniVersamento : Option Nat) : Euro :=
  if sanzioneImportPlafond presuppostiMancanti oltreLimiti reatoDoganale then
    Sanzioni.plafondSuperato imposta perMancataEsportazione giorniVersamento
  else 0

theorem sanzioneImportPlafondC_es :
    sanzioneImportPlafondC false true false 100000 false none = 70000 ∧
    sanzioneImportPlafondC false true true 100000 false none = 0 := by decide

/-! ## Art. 68 c. 22 ← TU sanzioni art. 36 c. 14 -/

/-- @fonte tu_iva 68 22
@collega tu_sanzioni 36 14
«Si applica in ogni caso la sanzione di cui all'articolo 36, comma 14»:
3,000 euro. -/
def sanzioneCessazioneAccertata (mesiDaCessazioneDichiarata : Nat) (presuppostiAccertati : Bool) : Euro :=
  if (effettiAccertamentoCessazione mesiDaCessazioneDichiarata presuppostiAccertati).2 then
    Sanzioni.cessazionePartitaIva
  else 0

theorem sanzioneCessazione_es : sanzioneCessazioneAccertata 6 true = 300000 := by decide

/-! ## Art. 77 c. 10 ← TU sanzioni art. 31 c. 10 -/

/-- @fonte tu_iva 77 10
@collega tu_sanzioni 31 10
A paper invoice between Italian parties «si intende non emessa»: the customer
who does not regularise via SdI bears the art. 31 c. 10 penalty (70 % of the
tax, minimum 250 euro, unless notified within ninety days). Art. 31 c. 10
punishes only the customer «che, nell'esercizio di imprese, arti o
professioni, abbia acquistato»: a final consumer bears no penalty. -/
def sanzioneFatturaNonElettronica (p : PartiOperazione) (viaSdi : Bool) (imposta : Euro)
    (giorniComunicazione : Option Nat) : Euro :=
  if (fatturaNonElettronica p viaSdi).2 && !p.consumatoreFinale then
    Sanzioni.acquistoSenzaFattura imposta giorniComunicazione
  else 0

theorem sanzioneFatturaNonElettronica_es :
    sanzioneFatturaNonElettronica ⟨true, true, false⟩ false 22000 none = 25000 ∧
    sanzioneFatturaNonElettronica ⟨true, true, false⟩ false 100000 none = 70000 ∧
    sanzioneFatturaNonElettronica ⟨true, true, false⟩ false 22000 (some 30) = 0 ∧
    sanzioneFatturaNonElettronica ⟨true, false, false⟩ false 22000 none = 0 ∧
    sanzioneFatturaNonElettronica ⟨true, true, true⟩ false 22000 none = 0 := by decide

/-! ## Art. 111 c. 5 ← TU sanzioni art. 38 c. 1 -/

/-- @fonte tu_iva 111 5
@collega tu_sanzioni 38 1
«e' soggetto alla sanzione di cui all'articolo 38, comma 1»: 25 % of the
unpaid acconto (reduced for late payments within 90 and 15 days). -/
def sanzioneAccontoIva (dovuto versato : Euro) (giorniRitardo : Option Nat := none) : Euro :=
  Sanzioni.sanzioneArt38c1 (ParteB.accontoNonVersato dovuto versato) giorniRitardo

theorem sanzioneAccontoIva_es :
    sanzioneAccontoIva 100000 40000 = 15000 ∧ sanzioneAccontoIva 100000 40000 (some 30) = 7500 := by decide

/-! ## Art. 146 ← TU sanzioni art. 31 cc. 1, 3 -/

/-- Which register of art. 145 cc. 2–4 the error is in. -/
inductive RegistroMargine
  /-- purchases or sales entered as documented operations (art. 31 c. 1) -/
  | annotazioneOperazioni
  /-- takings recorded in the art. 87 register (art. 31 c. 3) -/
  | corrispettivi
  deriving DecidableEq, Repr

/-- @fonte tu_iva 146 1
@collega tu_sanzioni 31 1
@collega tu_sanzioni 31 3
Omissions or errors in the margin registers are punished «alle
corrispondenti violazioni» of art. 31 c. 1 (documentation and registration:
70 % of the tax, or 250–2,000 euro when the settlement is unaffected) and
c. 3 (takings: 70 % per operation). Returns the minimum and maximum. -/
def sanzioneRegistriMargineC (r : RegistroMargine) (impostaPerOperazione : List Euro)
    (incisoLiquidazione : Bool) : Sanzioni.Forbice :=
  match r with
  | .annotazioneOperazioni => Sanzioni.documentazioneImponibili (somma impostaPerOperazione) incisoLiquidazione
  | .corrispettivi => Sanzioni.Forbice.fissa (Sanzioni.memorizzazioneCorrispettivi impostaPerOperazione)

theorem sanzioneRegistriMargineC_es :
    sanzioneRegistriMargineC .annotazioneOperazioni [100000] true = ⟨70000, 70000⟩ ∧
    sanzioneRegistriMargineC .corrispettivi [100000, 100] true = ⟨100000, 100000⟩ := by decide

/-! ## Art. 157 ← TU redditi artt. 232–233 -/

/-- @fonte tu_iva 157 1
@collega tu_imposte_redditi 232 1
@collega tu_imposte_redditi 233 1
The regime «di cui alla parte II, titolo I, capo XXI» of TU redditi applies
when its access requirements (art. 232 c. 1: revenues ≤ 85,000 euro, labour
costs ≤ 20,000 euro) hold and no exclusion of art. 233 c. 1 applies. -/
def regimeFranchigiaNazionaleC (personaFisica : Bool) (a : ImposteRedditi.ParteC.Forfetario.AnnoPrecedente)
    (e : ImposteRedditi.ParteC.Forfetario.Esclusioni) (d : Option ImposteRedditi.ParteC.Forfetario.Deroga) : Bool :=
  ParteB.regimeFranchigiaNazionale personaFisica
    (ImposteRedditi.ParteC.Forfetario.requisiti a && !ImposteRedditi.ParteC.Forfetario.escluso e a d)

theorem regimeFranchigiaNazionaleC_es :
    regimeFranchigiaNazionaleC true ⟨8000000, 0, 0, false⟩ {} none = true ∧
    regimeFranchigiaNazionaleC true ⟨9000000, 0, 0, false⟩ {} none = false ∧
    regimeFranchigiaNazionaleC true ⟨8000000, 0, 4000000, false⟩ {} none = false := by decide

/-! ## Art. 157 ← TU redditi art. 238 c. 1 -/

/-- @fonte tu_iva 157 1
@collega tu_imposte_redditi 238 1
@collega tu_iva 34 1
The regime of art. 157 is the one of TU redditi capo XXI, including its end
during the year: «e' dovuta l'imposta sul valore aggiunto a partire dalle
operazioni effettuate che comportano il superamento» of 100,000 euro (TU
redditi art. 238 c. 1). VAT due on the year's operations, in order, at the
ordinary rate of art. 34 c. 1 (each amount taken as the taxable base). -/
def ivaSuperamentoForfetarioC (operazioni : List Euro) : Euro :=
  ImposteRedditi.VocC.somma
    ((operazioni.zip (ImposteRedditi.ParteC.Forfetario.operazioniConIva operazioni)).map fun (x, iva) =>
      if iva then pct x aliquotaOrdinaria 100 else 0)

theorem ivaSuperamentoForfetarioC_esempio :
    ivaSuperamentoForfetarioC [9900000, 100000, 100100] = 22022 := by decide

/-! ## Tabella A parte II n. 19 and parte IV n. 114 ← TU registro allegato 1, nota I -/

/-- @fonte tu_iva tab.A II.19
@fonte tu_iva tab.A IV.114
@collega tu_registro all.1 I.1.notaI.1
Rate on the sale of a dwelling by a builder: 4 % «in presenza delle
condizioni di cui alla nota I all'articolo 1 della tariffa, parte I, di cui
all'allegato 1» of the TU registro, computed by that nota's encoding
(`condizioniNotaI`); otherwise parte IV n. 114 (10 %) for houses not A1, A8,
A9; otherwise the ordinary rate. -/
def aliquotaCasaC (cat : Allegati.CategoriaCatastale) (c : Registro.Allegati.CondizioniNotaI)
    (destinazioneOriginaria : Bool) : Int :=
  let notaI := Registro.Allegati.condizioniNotaI c
  Allegati.aliquotaIva (some (if notaI then .parteII (.n19_caseAbitazione cat true destinazioneOriginaria)
    else .parteIV (.n114_caseFabbricati (.casa cat false destinazioneOriginaria))))

/-- @fonte tu_iva tab.A II.19
@collega tu_iva tab.A IV.114
@collega tu_registro all.1 I.1.notaI.4
Recovery on a false declaration or a resale within five years: the
«aliquota esigibile in assenza di agevolazioni» is the rate of the same sale
without the nota I conditions (`aliquotaCasaC` with them failing). -/
def recuperoII19C (imponibile : Euro) (cat : Allegati.CategoriaCatastale) (destinazioneOriginaria : Bool)
    (dichiarazioneMendace rivenditaQuinquennio riacquistoEntroAnno : Bool) : Euro :=
  Allegati.recuperoII19 imponibile (aliquotaCasaC cat {} destinazioneOriginaria)
    dichiarazioneMendace rivenditaQuinquennio riacquistoEntroAnno

/-- A first home bought from the builder by a resident of the comune with the
nota I declarations: 4 %; without them 10 %; an A8 villa 22 %. Resale in the
fifth year of a 200,000 euro house: 6 % = 12,000 euro recovered. -/
def condizioniPrimaCasaEsempio : Registro.Allegati.CondizioniNotaI :=
  { residenzaNelComune := true, dichiaraNessunaCasaNelComune := true, dichiaraNessunaCasaAgevolata := true }

theorem aliquotaCasaC_esempio :
    aliquotaCasaC .altra condizioniPrimaCasaEsempio true = 4 ∧
    aliquotaCasaC .altra {} true = 10 ∧ aliquotaCasaC .A8 {} true = 22 ∧
    recuperoII19C 20000000 .altra true false true false = 1200000 := by decide

/-! ## Art. 159 ← TU redditi artt. 232–233 -/

/-- The revenue threshold of TU redditi art. 232 c. 1 a) («non superiori a
euro 85.000»). -/
def sogliaRicaviArt232 : Euro := 8500000

theorem sogliaRicaviArt232_requisito (a : ImposteRedditi.ParteC.Forfetario.AnnoPrecedente) :
    ImposteRedditi.ParteC.Forfetario.requisitoRicavi a = decide (a.ricaviRagguagliati ≤ sogliaRicaviArt232) := rfl

/-- @fonte tu_iva 159 1
@collega tu_imposte_redditi 232 1 a
b): «85.000 euro o … la minor soglia stabilita dall'articolo 232, comma 1»
of TU redditi, computed. -/
def fattiAmmissioneItaliaC (f : ParteB.FattiAmmissioneItalia) : ParteB.FattiAmmissioneItalia :=
  { f with sogliaArt232 := some sogliaRicaviArt232 }

/-- Art. 159 c. 1 b) TU IVA: «non e' stato superiore a 85.000 euro o alla
minor soglia stabilita dall'articolo 232, comma 1» TU redditi; art. 232 c. 1 a)
TU redditi: «ricavi … non superiori a euro 85.000». The «minor soglia» never
arises: the TU redditi threshold equals the IVA one, so the alternative is
idle and the wired test is the plain 85,000 euro one. -/
theorem art159_minor_soglia_mai (f : ParteB.FattiAmmissioneItalia) :
    min (ParteB.euro 85000) ((fattiAmmissioneItaliaC f).sogliaArt232.getD (ParteB.euro 85000)) = ParteB.euro 85000 ∧
    ParteB.condizioniAmmissioneItalia (fattiAmmissioneItaliaC f) =
      ParteB.condizioniAmmissioneItalia { f with sogliaArt232 := none } := by
  constructor
  · show min (ParteB.euro 85000) sogliaRicaviArt232 = ParteB.euro 85000
    decide
  · rfl

/-- Art. 159 c. 2 c), e) TU IVA (cross-border franchise) and art. 232 c. 1 b),
233 c. 1 f) TU redditi (national flat-rate regime) set the same limits: labour
costs above 20,000 euro and employment income above 30,000 euro (unless the
employment ended) exclude both. -/
theorem art159_coerente_232_233 (spese lavoro : Int) (cessato : Bool) :
    (decide (spese > ParteB.euro 20000)) =
      !ImposteRedditi.ParteC.Forfetario.requisitoSpese ⟨0, spese, lavoro, cessato⟩ ∧
    (decide (lavoro > ParteB.euro 30000) && !cessato) =
      ImposteRedditi.ParteC.Forfetario.esclusoF ⟨0, spese, lavoro, cessato⟩ := by
  unfold ImposteRedditi.ParteC.Forfetario.requisitoSpese ImposteRedditi.ParteC.Forfetario.esclusoF
  have e2 : ParteB.euro 20000 = 2000000 := rfl
  have e3 : ParteB.euro 30000 = 3000000 := rfl
  rw [e2, e3]
  constructor
  · by_cases h : spese ≤ 2000000
    · have : ¬ spese > 2000000 := by omega
      simp [h, this]
    · have : spese > 2000000 := by omega
      simp [h, this]
  · rfl

/-! ## Art. 65 c. 6 ← TU versamenti art. 38 c. 1 -/

/-- @fonte tu_iva 65 6
@collega tu_versamenti 38 1
Split payment is excluded for services «i cui compensi sono assoggettati … a
ritenuta a titolo di acconto di cui all'articolo 38» of TU versamenti: the
withholding computed by that article (rate in tenths of percent). -/
def compensiConRitenutaArt38 (c : Versamenti.CompensoAutonomo) (importo : Euro) (anno : Nat)
    (concordatoOCollaborativo bonificoArt41 : Bool) : Bool :=
  decide (Versamenti.ritenutaArt38Residenti c importo anno concordatoOCollaborativo bonificoArt41 > 0)

def splitPaymentServizioC (f : FattiSplit) (c : Versamenti.CompensoAutonomo) (importo : Euro) (anno : Nat)
    (concordatoOCollaborativo bonificoArt41 : Bool) : Bool :=
  splitPayment { f with compensiConRitenuta := compensiConRitenutaArt38 c importo anno concordatoOCollaborativo bonificoArt41 }

/-- Art. 65 c. 6 TU IVA: split payment «non si applica[…] alle prestazioni di
servizi … i cui compensi sono assoggettati … a ritenuta a titolo di acconto
di cui all'articolo 38» TU versamenti. Art. 38 c. 1 TU versamenti, fifth
period: «La ritenuta deve essere operata con un'aliquota dello 0,5 per cento
per l'anno 2028 e dell'1 per cento a decorrere dall'anno 2029 … sui
corrispettivi per le prestazioni di servizi e le cessioni di beni effettuate
nell'esercizio di imprese», unless the payee is in the concordato preventivo
biennale or adempimento collaborativo, or is paid under art. 41 c. 1.
Linked, the exclusion meant for professional fees swallows the rule for
business services: a company controlled by a public administration (art. 65
c. 2 d), itself a withholding agent under art. 33 c. 1) applies split payment
to a contractor's services in 2027 and not from 2028, for any fee of at least
2 euro (1 euro from 2029). Goods are unaffected (c. 6 speaks of services). -/
theorem split_payment_servizi_impresa_dal_2028 (importo : Int) (anno : Nat)
    (h2028 : anno ≥ 2028) (himporto : importo ≥ 200) :
    splitPaymentServizioC { soggetto := .d_controllataPA } .corrispettivoImpresa importo anno false false = false ∧
    splitPaymentServizioC { soggetto := .d_controllataPA } .corrispettivoImpresa importo 2027 false false = true := by
  constructor
  · have hr : Versamenti.ritenutaArt38Residenti .corrispettivoImpresa importo anno false false > 0 := by
      unfold Versamenti.ritenutaArt38Residenti Versamenti.aliquotaArt38Millesimi pct
      by_cases h : anno = 2028
      · subst h
        show importo * 5 / 1000 > 0
        omega
      · have h' : anno ≥ 2029 := by omega
        have hb : (anno == 2028) = false := by simp [h]
        simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, hb, h']
        show importo * 10 / 1000 > 0
        omega
    unfold splitPaymentServizioC compensiConRitenutaArt38
    simp [splitPayment, hr]
  · have hr : Versamenti.ritenutaArt38Residenti .corrispettivoImpresa importo 2027 false false = 0 := by
      unfold Versamenti.ritenutaArt38Residenti Versamenti.aliquotaArt38Millesimi pct
      show importo * 0 / 1000 = 0
      simp
    unfold splitPaymentServizioC compensiConRitenutaArt38
    simp [splitPayment, hr, soggettoSplitC2]

/-- The same services paid to a payee in the concordato preventivo biennale
keep split payment. -/
theorem split_payment_concordato :
    splitPaymentServizioC { soggetto := .d_controllataPA } .corrispettivoImpresa 100000 2029 true false = true := by
  decide

/-! ## Art. 110 ← TU adempimenti art. 23 -/

/-- @fonte tu_iva 110 1
@collega tu_adempimenti 23 1
The quarterly-settlement limits «sono i medesimi di quelli fissati per il
regime di contabilita' semplificata» of TU adempimenti art. 23: 500,000 euro
for services, 800,000 euro for other activities; for mixed activities the
prevailing one, and without separate recording the «altre attività». -/
def ammessoTrimestraleC (volumeAffari : Euro) (volumeServizi volumeAltre : Option Euro) : Bool :=
  ParteB.ammessoTrimestrale volumeAffari
    (Adempimenti.sogliaSemplificata (Adempimenti.attivitaPrevalente volumeServizi volumeAltre))

theorem ammessoTrimestraleC_es :
    ammessoTrimestraleC 45000000 (some 45000000) (some 0) = true ∧
    ammessoTrimestraleC 60000000 (some 60000000) (some 0) = false ∧
    ammessoTrimestraleC 60000000 (some 0) (some 60000000) = true ∧
    ammessoTrimestraleC 60000000 none none = true := by decide

/-- Art. 93 c. 1 TU IVA sets its own receipt-book limits (500,000 euro
services, 800,000 euro others) without citing art. 23; they coincide with the
art. 23 thresholds that art. 110 imports. -/
theorem art93_soglie_come_art23 :
    ParteB.euro 500000 = Adempimenti.sogliaSemplificata .servizi ∧
    ParteB.euro 800000 = Adempimenti.sogliaSemplificata .altre := by decide

/-! ## Art. 89 c. 3 ← TU adempimenti art. 23 c. 5 -/

/-- @fonte tu_iva 89 3
@collega tu_adempimenti 23 5
The registers remain due for those who opted for the art. 23 c. 5 bookkeeping
(TU adempimenti); that option binds «per almeno un triennio», so it is in
force in year `anno` from the year of exercise for three years and afterwards
until revoked. -/
def opzioneArt23c5InVigore (annoOpzione : Option Nat) (anno : Nat) (revoca : Option Nat) : Bool :=
  match annoOpzione with
  | none => false
  | some a => anno ≥ a && (anno < a + Adempimenti.vincoloOpzioneRegistrazione || revoca.all (fun r => anno < r))

def obbligoRegistri86e88C (convalidaOIntegraBozze : Bool) (annoOpzione : Option Nat) (anno : Nat)
    (revoca : Option Nat) : Bool :=
  ParteB.obbligoRegistri86e88 convalidaOIntegraBozze (opzioneArt23c5InVigore annoOpzione anno revoca)

theorem obbligoRegistri_es :
    obbligoRegistri86e88C true (some 2027) 2028 (some 2028) = true ∧
    obbligoRegistri86e88C true (some 2027) 2030 (some 2028) = false := by decide

/-! ## Art. 95 c. 3 ← TU adempimenti art. 29 -/

/-- @fonte tu_iva 95 3
@collega tu_adempimenti 29 2
@collega tu_adempimenti 29 3
Records and invoices «devono essere conservati a norma dell'articolo 29,
commi da 1 a 4» of TU adempimenti: kept until the assessments for the period
are final (c. 2; for invoices and correspondence, c. 3), possibly
electronically abroad under the conditions of art. 95 c. 3. Returns (still to
be kept, place allowed). -/
def conservazioneArt95c3 (accertamentiDefiniti limitatoDalGiudice rilevanteControversia : Bool)
    (inItalia strumentoAssistenzaReciproca accessoAutomatizzato : Bool) : Bool × Bool :=
  (Adempimenti.obbligoConservazione accertamentiDefiniti limitatoDalGiudice rilevanteControversia,
   ParteB.conservazioneEsteroAmmessa inItalia strumentoAssistenzaReciproca accessoAutomatizzato)

theorem conservazioneArt95c3_es :
    conservazioneArt95c3 false false false false true true = (true, true) ∧
    conservazioneArt95c3 true false false true false true = (false, true) := by decide

end LeanLeggi.Codice.Collegamenti.Iva
