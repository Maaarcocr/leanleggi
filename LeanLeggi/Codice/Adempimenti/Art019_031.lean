import LeanLeggi.Codice.Adempimenti.VocabolarioA
/-!
# TU adempimenti e accertamento, artt. 19–31: scritture contabili

@nonnormativo tu_adempimenti 26 3 delegation: ministerial decrees may set register models and mechanised keeping
@nonnormativo tu_adempimenti 29 4 delegation: ministerial decrees may simplify the register of depreciable assets
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-! ## Art. 19 — Soggetti obbligati -/

/-- Subjects for the bookkeeping rules. -/
inductive SoggettoContabile
  | societaIres                       -- 19.1 a)
  | enteIres (commercialePrincipale : Bool) -- 19.1 b) / 19.2 c) (trusts included)
  | societaPersone                    -- 19.1 c) snc, sas and equiparate
  | imprenditoreIndividuale           -- 19.1 d)
  | professionista                    -- 19.2 a)
  | associazioneProfessionale         -- 19.2 b)
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 19 1 a
IRES companies. -/
def obbligato19_1a : SoggettoContabile → Bool | .societaIres => true | _ => false
/-- @fonte tu_adempimenti 19 1 b
IRES entities other than companies and trusts with exclusive or main
commercial object. -/
def obbligato19_1b : SoggettoContabile → Bool | .enteIres true => true | _ => false
/-- @fonte tu_adempimenti 19 1 c
snc, sas and assimilated companies (TU redditi art. 5). -/
def obbligato19_1c : SoggettoContabile → Bool | .societaPersone => true | _ => false
/-- @fonte tu_adempimenti 19 1 d
Natural persons carrying on commercial businesses (TU redditi art. 64). -/
def obbligato19_1d : SoggettoContabile → Bool | .imprenditoreIndividuale => true | _ => false

/-- @fonte tu_adempimenti 19 1
Subjects bound to keep the business books of artt. 20–23. -/
def obbligatoScrittureImpresa (s : SoggettoContabile) : Bool :=
  obbligato19_1a s || obbligato19_1b s || obbligato19_1c s || obbligato19_1d s

/-- @fonte tu_adempimenti 19 2 a
Natural persons carrying on arts and professions (TU redditi art. 55 cc. 1–2). -/
def obbligato19_2a : SoggettoContabile → Bool | .professionista => true | _ => false
/-- @fonte tu_adempimenti 19 2 b
Associations of artists and professionals (TU redditi art. 5 c. 3 c)). -/
def obbligato19_2b : SoggettoContabile → Bool | .associazioneProfessionale => true | _ => false
/-- @fonte tu_adempimenti 19 2 c
IRES entities and trusts without exclusive or main commercial object. -/
def obbligato19_2c : SoggettoContabile → Bool | .enteIres false => true | _ => false

/-- @fonte tu_adempimenti 19 2
Subjects bound to keep the books of artt. 26 and 27. -/
def obbligatoScrittureArt26_27 (s : SoggettoContabile) : Bool :=
  obbligato19_2a s || obbligato19_2b s || obbligato19_2c s

/-- @fonte tu_adempimenti 19 3
Withholding agents on fees must keep the records of art. 28. -/
def obbligoScrittureSostituto (sostitutoRitenuteAcconto : Bool) : Bool := sostitutoRitenuteAcconto

/-- @fonte tu_adempimenti 19 4
Livestock farmers outside TU redditi art. 34 c. 2 b) keep the art. 24 records. -/
def obbligoScrittureAllevamento (allevatore entroArt34c2b : Bool) : Bool :=
  allevatore && !entroArt34c2b

/-! ## Art. 20 — Scritture delle imprese commerciali -/

/-- @fonte tu_adempimenti 20 1 a
«il libro giornale e il libro degli inventari». -/
def libri20a : List String := ["libro giornale", "libro degli inventari"]
/-- @fonte tu_adempimenti 20 1 b
«i registri prescritti ai fini dell'imposta sul valore aggiunto». -/
def libri20b : List String := ["registri IVA"]
/-- @fonte tu_adempimenti 20 1 c
Auxiliary records of assets and income items grouped in homogeneous
categories. -/
def libri20c : List String := ["scritture ausiliarie per categorie omogenee"]

/-- @fonte tu_adempimenti 20 1 d
Stock records: required unless the regime thresholds of art. 23 apply (outside
this rule); items or categories whose total cost in the previous period «non
eccede il venti per cento» of the cost of all such goods may be excluded,
chosen among those of negligible weight; recordings may be summarised «con
periodicita' non superiore al mese». Returns whether an item can be left out.
@parziale the statutory thresholds for the obligation itself (D.P.R. 695/1996)
are not restated here; the list of goods to record is not enumerated. -/
def escludibileDaMagazzino (costoVoce costoTotaleEsclusi costoTotale : Euro) (trascurabile : Bool) : Bool :=
  trascurabile && 100 * (costoTotaleEsclusi + costoVoce) ≤ 20 * costoTotale

def periodicitaRiepilogoMaxMesi : Nat := 1

/-- @fonte tu_adempimenti 20 2
Also the register of depreciable assets (art. 22) and the corporate books of
c.c. art. 2421, «in quanto ne ricorrano i presupposti». -/
def libriUlteriori (haBeniAmmortizzabili societaConLibriSociali : Bool) : List String :=
  (if haBeniAmmortizzabili then ["registro dei beni ammortizzabili"] else []) ++
  (if societaConLibriSociali then ["libri sociali art. 2421 c.c."] else [])

/-- @fonte tu_adempimenti 20 3
Entities whose accounts need approval may make consequent updates «fino al
termine stabilito per la presentazione della dichiarazione». -/
def aggiornamentoPostApprovazioneAmmesso (approvazioneNecessaria : Bool) (aggiornamento termineDichiarazione : Data) : Bool :=
  approvazioneNecessaria && entro aggiornamento termineDichiarazione

/-- @fonte tu_adempimenti 20 4
Residents with foreign permanent establishments and non-residents with
Italian ones record separately the facts of each establishment and compute
each one's result separately. Result of one establishment. -/
def risultatoStabileOrganizzazione (componentiPositivi componentiNegativi : Euro) : Euro :=
  componentiPositivi - componentiNegativi

/-! ## Art. 21 — Inventario e bilancio -/

/-- @fonte tu_adempimenti 21 1
Inventory and balance sheet (c.c. art. 2217) «entro tre mesi dal termine per
la presentazione della dichiarazione dei redditi». -/
def scadenzaInventario (termineDichiarazione : Data) : Data := termineDichiarazione.piuMesi 3

/-- @fonte tu_adempimenti 21 2
Inventory shows homogeneous groups and the value of each; if the items and
their location do not result, the working lists must be kept available to the
office. -/
def distinteDaConservare (elementiEUbicazioneRisultanti : Bool) : Bool := !elementiEUbicazioneRisultanti

/-- @fonte tu_adempimenti 21 3
Sole traders: business assets and liabilities shown and valued separately. -/
def inventarioImprenditoreRegolare (attivitaPassivitaImpresaDistinte : Bool) : Bool :=
  attivitaPassivitaImpresaDistinte

/-- @fonte tu_adempimenti 21 4
Balance sheet with any method and layout «purche' conforme ai principi della
tecnica contabile», save the civil code, special laws and art. 54 c. 2. -/
def bilancioAmmesso (conformePrincipiContabili rispettaCodiceCivileELeggiSpeciali rispettaArt54c2 : Bool) : Bool :=
  conformePrincipiContabili && rispettaCodiceCivileELeggiSpeciali && rispettaArt54c2

/-! ## Art. 22 — Registro dei beni ammortizzabili -/

/-- @fonte tu_adempimenti 22 1
Compiled «entro il termine stabilito per la presentazione della dichiarazione». -/
def registroBeniTempestivo (compilazione termineDichiarazione : Data) : Bool :=
  entro compilazione termineDichiarazione

/-- Entry of the register for one asset (c. 2). -/
structure VoceRegistroBeni where
  annoAcquisizione : Nat
  costoOriginario : Euro
  rivalutazioni : Euro
  svalutazioni : Euro
  fondoAmmortamentoPrecedente : Euro
  /-- coefficient actually applied, in per mille -/
  coefficientePermille : Nat
  quotaAnnuale : Euro
  eliminazione : Bool

/-- @fonte tu_adempimenti 22 2
For each property and registered movable: year, cost, revaluations,
write-downs, accumulated depreciation, coefficient, annual quota, removals.
The fund at period end follows. -/
def fondoFinePeriodo (v : VoceRegistroBeni) : Euro := v.fondoAmmortamentoPrecedente + v.quotaAnnuale

/-- @fonte tu_adempimenti 22 3
Other assets may be grouped by year and coefficient (by year and useful life
for TU redditi art. 111 cc. 16–22 assets); for freely-returnable assets the
annual quota to the financial depreciation fund is shown separately. Key of
the grouping. -/
def chiaveRaggruppamento (annoAcquisizione : Nat) (coefficienteOVitaUtile : Nat) : Nat × Nat :=
  (annoAcquisizione, coefficienteOVitaUtile)

/-- @fonte tu_adempimenti 22 4
If the annual quota is below half the one resulting from the ministerial
coefficients (TU redditi art. 111 c. 8), «il minor ammontare deve essere
distintamente indicato». Returns the shortfall to state (0 if none). -/
def minorAmmortamentoDaIndicare (quotaPraticata quotaTabellare : Euro) : Euro :=
  if 2 * quotaPraticata < quotaTabellare then quotaTabellare - quotaPraticata else 0

theorem minorAmmortamento_esempio : minorAmmortamentoDaIndicare 40 100 = 60 := by decide

/-- @fonte tu_adempimenti 22 5
Non-immediately deductible maintenance costs (TU redditi art. 111 c. 11) are
not added to the asset but entered separately by year of formation. Returns
(added to the asset value?, separate entry required?). -/
def trattamentoManutenzione (immediatamenteDeducibile : Bool) : Bool × Bool :=
  (false, !immediatamenteDeducibile)

/-! ## Art. 23 — Contabilita' semplificata -/

/-- Kind of activity for the thresholds. -/
inductive TipoAttivita | servizi | altre deriving DecidableEq, Repr

/-- Thresholds of c. 1, in cents. -/
def sogliaSemplificata : TipoAttivita → Euro
  | .servizi => 50000000
  | .altre => 80000000

/-- @fonte tu_adempimenti 23 1
artt. 19–22 apply also to those not bound under the civil code; but 19.1 c)
and d) subjects whose revenues in a full year did not exceed 500,000 euro
(services) or 800,000 euro (other activities) are exempted for the following
year. Mixed activities: the threshold of the prevailing activity; without
separate recording, non-service activities are deemed prevailing.
`ricaviServizi`/`ricaviAltre` are the separately recorded revenues: `none` on
either side of a mixed business means no separate recording. A business that
carries on only one kind passes `some 0` for the other. -/
def attivitaPrevalente (ricaviServizi ricaviAltre : Option Euro) : TipoAttivita :=
  match ricaviServizi, ricaviAltre with
  | some s, some a => if s > a then .servizi else .altre
  | _, _ => .altre

/-- Revenues relevant for the threshold: those of the prevailing activity
(«si fa riferimento all'ammontare dei ricavi relativi all'attivita'
prevalente»); with no separate recording, the total. -/
def ricaviRilevantiSoglia (ricaviServizi ricaviAltre : Option Euro) (totale : Euro) : Euro :=
  match ricaviServizi, ricaviAltre with
  | some s, some a => if s > a then s else a
  | _, _ => totale

/-- The exemption needs revenues of a full year («percepiti in un anno
intero») or of the last year under TU redditi art. 118 c. 2. -/
def esoneroOrdinaria (s : SoggettoContabile) (ricavi : Euro) (t : TipoAttivita) : Bool :=
  (s == .societaPersone || s == .imprenditoreIndividuale) && ricavi ≤ sogliaSemplificata t

def esoneroOrdinariaMista (s : SoggettoContabile) (annoIntero : Bool)
    (ricaviServizi ricaviAltre : Option Euro) (totale : Euro) : Bool :=
  annoIntero && esoneroOrdinaria s (ricaviRilevantiSoglia ricaviServizi ricaviAltre totale)
    (attivitaPrevalente ricaviServizi ricaviAltre)

theorem mista_senza_annotazione_altre :
    esoneroOrdinariaMista .imprenditoreIndividuale true none none 70000000 = true ∧
    esoneroOrdinariaMista .imprenditoreIndividuale true (some 0) none 70000000 = true := by decide

theorem semplificata_servizi : esoneroOrdinaria .imprenditoreIndividuale 50000000 .servizi = true := by decide
theorem semplificata_servizi_oltre : esoneroOrdinaria .imprenditoreIndividuale 50000001 .servizi = false := by decide

/-- One receipt or expense in the c. 2 registers. -/
structure AnnotazioneSemplificata where
  data : Data
  importo : Euro
  generalitaControparte : Bool
  estremiDocumento : Bool

/-- @fonte tu_adempimenti 23 2 a
Each receipt: its amount (always present in `AnnotazioneSemplificata`). -/
def annotazioneImporto (a : AnnotazioneSemplificata) : Euro := a.importo
/-- @fonte tu_adempimenti 23 2 b
Each receipt: name, address and municipality of residence of the payer. -/
def annotazioneB (a : AnnotazioneSemplificata) : Bool := a.generalitaControparte
/-- @fonte tu_adempimenti 23 2 c
Each receipt: invoice or other document reference; expenses in a separate
register by payment date, with b) and c). -/
def annotazioneC (a : AnnotazioneSemplificata) : Bool := a.estremiDocumento

/-- @fonte tu_adempimenti 23 2
Receipts and expenses entered chronologically with b) and c) data. -/
def cronologico : List AnnotazioneSemplificata → Bool
  | a :: b :: r => a.data.leB b.data && cronologico (b :: r)
  | _ => true

def registroSemplificatoRegolare (r : List AnnotazioneSemplificata) : Bool :=
  cronologico r && r.all (fun a => annotazioneB a && annotazioneC a)

/-- @fonte tu_adempimenti 23 3
Other income items are entered «entro il termine di presentazione della
dichiarazione dei redditi». -/
def altriComponentiTempestivi (annotazione termineDichiarazione : Data) : Bool :=
  entro annotazione termineDichiarazione

/-- @fonte tu_adempimenti 23 4
VAT registers replace the c. 2 registers if non-VAT operations are separately
entered; unpaid amounts at year end are entered in total with invoice
references, and then entered when collected/paid. -/
def registriIvaSostitutivi (annotazioneSeparataNonIva : Bool) : Bool := annotazioneSeparataNonIva

/-- @fonte tu_adempimenti 23 5
Option, «vincolante per almeno un triennio», to keep VAT registers without
cash entries; then registration date is presumed to be the collection or
payment date. -/
def vincoloOpzioneRegistrazione : Nat := 3

def dataIncassoPresunta (opzioneEsercitata : Bool) (dataRegistrazione : Data) (dataEffettiva : Data) : Data :=
  if opzioneEsercitata then dataRegistrazione else dataEffettiva

/-- @fonte tu_adempimenti 23 6
Those exempt from VAT duties under TU IVA art. 133 need not observe cc. 2–4. -/
def obbligoCommi2_4 (esoneratoArt133Iva : Bool) : Bool := !esoneratoArt133Iva

/-- @fonte tu_adempimenti 23 7
The simplified regime «si estende di anno in anno qualora non vengano
superati» the thresholds. -/
def semplificataAnnoSuccessivo (inSemplificata : Bool) (ricavi : Euro) (t : TipoAttivita) (opzioneOrdinaria : Bool) : Bool :=
  inSemplificata && ricavi ≤ sogliaSemplificata t && !opzioneOrdinaria

/-- @fonte tu_adempimenti 23 8
Option for the ordinary regime: effective from the start of the period in
which it is made, until revoked and «in ogni caso, per il periodo stesso e per
i due successivi». Returns whether the option binds in year `anno`. -/
def opzioneOrdinariaVincola (annoOpzione anno : Nat) (revoca : Option Nat) : Bool :=
  anno ≥ annoOpzione && (anno ≤ annoOpzione + 2 || revoca.all (fun r => anno < r))

theorem opzione_triennio : opzioneOrdinariaVincola 2027 2029 (some 2028) = true := by decide

/-- @fonte tu_adempimenti 23 9
Start-ups expecting annualised revenue within the c. 1 limits may use the
simplified regime for the first year. Annualisation: revenue × 365 / days. -/
def ricaviRagguagliati (ricaviPrevisti : Euro) (giorniAttivita : Nat) : Euro :=
  if giorniAttivita = 0 then 0 else ricaviPrevisti * 365 / giorniAttivita

def semplificataPrimoAnno (ricaviPrevisti : Euro) (giorni : Nat) (t : TipoAttivita) : Bool :=
  ricaviRagguagliati ricaviPrevisti giorni ≤ sogliaSemplificata t

/-- @fonte tu_adempimenti 23 10
Newspaper/book resellers on consignment and fuel distributors: revenues net of
the price paid to the supplier; monopoly goods, stamps etc.: the commission. -/
def ricaviPerSoglia (contrattoEstimatorioOCarburante monopolio : Bool) (ricaviLordi prezzoFornitore aggio : Euro) : Euro :=
  if monopolio then aggio
  else if contrattoEstimatorioOCarburante then ricaviLordi - prezzoFornitore
  else ricaviLordi

/-- @fonte tu_adempimenti 23 11
Revenues of the period = amounts collected entered in the c. 2 (or c. 4)
register. -/
def ricaviConseguiti (incassiRegistrati : List Euro) : Euro := incassiRegistrati.foldl (· + ·) 0

/-! ## Artt. 24–25 — Allevamento e altre attivita' agricole -/

/-- One movement in the livestock register. -/
structure MovimentoAnimali where
  specie : String
  ciclo : String
  delta : Int
  deriving Repr

/-- @fonte tu_adempimenti 24 1
Chronological load/unload register of animals, by species and cycle, with
increases and decreases for any cause. Net change for a species/cycle. -/
def variazioneNetta (ms : List MovimentoAnimali) (specie ciclo : String) : Int :=
  (ms.filter (fun m => m.specie == specie && m.ciclo == ciclo)).foldl (fun s m => s + m.delta) 0

/-- @fonte tu_adempimenti 24 2
Subjects of TU redditi art. 64 c. 2 c) breeding animals must also keep the
c. 1 register. -/
def obbligoRegistroAnimaliArt64 (soggettoArt64c2c allevatore : Bool) : Bool := soggettoArt64c2c && allevatore

/-- @fonte tu_adempimenti 25 1
Those under TU redditi art. 66 or L. 413/1991 art. 5 keep «esclusivamente i
registri previsti» by the VAT code. -/
def registriAgricoltori (regimeArt66OL413 : Bool) : Option (List String) :=
  if regimeArt66OL413 then some ["registri IVA"] else none

/-! ## Art. 26 — Esercenti arti e professioni -/

/-- A receipt in the professional register. -/
structure RiscossioneProfessionale where
  data : Data
  lordo : Euro
  rimborsoSpeseAnticipate : Euro
  ritenutaSubita : Euro
  generalitaPagatore : Bool
  estremiDocumento : Bool

/-- @fonte tu_adempimenti 26 1 a
Amount gross and net of reimbursement of expenses advanced for the payer, and
the withholding suffered. -/
def nettoRiscossione (r : RiscossioneProfessionale) : Euro := r.lordo - r.rimborsoSpeseAnticipate
/-- @fonte tu_adempimenti 26 1 b
Name, municipality of residence and address of the payer. -/
def riscossioneB (r : RiscossioneProfessionale) : Bool := r.generalitaPagatore
/-- @fonte tu_adempimenti 26 1 c
Invoice, fee note or other document reference. -/
def riscossioneC (r : RiscossioneProfessionale) : Bool := r.estremiDocumento

/-- @fonte tu_adempimenti 26 1
All sums received in the profession, also profit shares, entered
chronologically with a)–c). -/
def registroProfessionaleRegolare (rs : List RiscossioneProfessionale) : Bool :=
  (rs.zip rs.tail).all (fun p => p.1.data.leB p.2.data) && rs.all (fun r => riscossioneB r && riscossioneC r)

/-- @fonte tu_adempimenti 26 2
Expenses for which analytic deduction is claimed are entered with b) and c);
the value of depreciable goods, by category and year, «entro il termine
stabilito per la presentazione della dichiarazione». -/
def spesaDeducibileAnaliticamente (annotataConBC : Bool) : Bool := annotataConBC

def beniAmmortizzabiliTempestivi (annotazione termineDichiarazione : Data) : Bool :=
  entro annotazione termineDichiarazione

/-! ## Art. 27 — Enti non commerciali -/

/-- @fonte tu_adempimenti 27 1
artt. 20–23 apply to the commercial activities of non-commercial IRES
entities. -/
def applicaArt20_23 (enteNonCommerciale attivitaCommerciale : Bool) : Bool :=
  !enteNonCommerciale || attivitaCommerciale

/-- @fonte tu_adempimenti 27 2
Non-commercial entities making public fundraising draw up, «entro quattro mesi
dalla chiusura dell'esercizio», a separate account of income and expenses for
each celebration or campaign (TU redditi art. 151 c. 3 a)). -/
def scadenzaRendicontoRaccolta (chiusuraEsercizio : Data) : Data := chiusuraEsercizio.piuMesi 4

/-- @fonte tu_adempimenti 27 3
Entities under TU redditi art. 154 c. 1 lump-sum regime with previous-year
revenues «non superiori a euro 15.493,71» (services) or «25.822,84» (other)
may keep simplified records a)–c). -/
def contabilitaSuperSemplificata (forfetarioArt154 : Bool) (ricaviAnnoPrecedente : Euro) (t : TipoAttivita) : Bool :=
  forfetarioArt154 && ricaviAnnoPrecedente ≤ (match t with | .servizi => 1549371 | .altre => 2582284)

/-- @fonte tu_adempimenti 27 3 a
Monthly totals by VAT rate «entro il giorno 15 del mese successivo»; inventory
by the return deadline. -/
def scadenzaAnnotazioneMensile (anno mese : Nat) : Data :=
  if mese = 12 then ⟨anno + 1, 1, 15⟩ else ⟨anno, mese + 1, 15⟩

/-- @fonte tu_adempimenti 27 3 b
Purchases: total taxable amount and tax «entro il termine previsto per le
liquidazioni trimestrali»; purchase documents kept under art. 29. -/
def acquistiTempestivi (annotazione termineLiquidazioneTrimestrale : Data) : Bool :=
  entro annotazione termineLiquidazioneTrimestrale

/-- @fonte tu_adempimenti 27 3 c
Documentation of other costs to be deducted kept under art. 29 cc. 1–4: a
cost is deductible only if documented. -/
def costoDeducibileEnte (documentazioneConservata : Bool) : Bool := documentazioneConservata

/-! ## Art. 28 — Sostituti d'imposta -/

/-- @fonte tu_adempimenti 28 1
For each employee, the deductions of TU redditi artt. 12–13 granted on
request (TU versamenti art. 33) are shown in the employment books; sums paid
appear in the payroll book. -/
def scrittureDipendenteRegolari (detrazioniIndicate compensiNelLibroPaga : Bool) : Bool :=
  detrazioniIndicate && compensiNelLibroPaga

/-! ## Art. 29 — Tenuta e conservazione -/

/-- @fonte tu_adempimenti 29 1
Books kept under c.c. 2219, numbered on each page, free of stamp duty (save
auxiliary records of art. 20 c. 1 c) and d)); entries in chronological and
stock records «non oltre sessanta giorni». The text gives no starting point;
taken here as the date of the operation. -/
def termineRegistrazioneGiorni : Nat := 60

def registrazioneTempestiva (operazione registrazione : Data) : Bool :=
  entroGiorni operazione registrazione termineRegistrazioneGiorni

/-- @fonte tu_adempimenti 29 2
Mandatory books are kept «fino a quando non siano definiti gli accertamenti
relativi al corrispondente periodo d'imposta», even beyond c.c. 2220; machine
supports until printed; the court may limit the duty to relevant books. -/
def obbligoConservazione (accertamentiDefiniti : Bool) (limitatoDalGiudice rilevanteControversia : Bool) : Bool :=
  !accertamentiDefiniti && (!limitatoDalGiudice || rilevanteControversia)

/-- @fonte tu_adempimenti 29 3
Until the same term, originals of letters, telegrams and invoices received and
copies of those sent are kept per affair. -/
def obbligoConservazioneCorrispondenza (accertamentiDefiniti : Bool) : Bool := !accertamentiDefiniti

/-- @fonte tu_adempimenti 29 5
Mechanised registers are regular without paper printing for a year whose
return deadline has not expired «da oltre tre mesi», if up to date and printed
on request in the inspectors' presence. -/
def registroMeccanograficoRegolare (scadenzaDichiarazione oggi : Data) (aggiornato stampatoSuRichiesta : Bool) : Bool :=
  entro oggi (scadenzaDichiarazione.piuMesi 3) && aggiornato && stampatoSuRichiesta

/-- @fonte tu_adempimenti 29 6
Electronic registers are «in ogni caso» regular without printing or digital
preservation, if up to date and printed on request during the inspection. -/
def registroElettronicoRegolare (aggiornato stampatoSuRichiesta : Bool) : Bool :=
  aggiornato && stampatoSuRichiesta

/-- @fonte tu_adempimenti 29 7
The c. 6 derogation applies also to the registers of TU IVA art. 87 c. 1. -/
def derogaRegistriIva (aggiornato stampatoSuRichiesta : Bool) : Bool :=
  registroElettronicoRegolare aggiornato stampatoSuRichiesta

/-! ## Artt. 30–31 — Prospetto delle attivita' e passivita' -/

/-- What goes in the prospetto (D.P.R. 126/2003 art. 1). -/
inductive ContenutoProspetto
  | tutteAttivitaPassivita | attivitaPassivitaImpresa | beniAmmortizzabiliEAmmortamenti
  | attivitaPassivitaStabileOrganizzazione
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 30 1 a
Entities and companies of art. 19 c. 1 b) and c) with Italian seat or main
object: all assets and liabilities. -/
def prospetto30a : ContenutoProspetto := .tutteAttivitaPassivita
/-- @fonte tu_adempimenti 30 1 b
Sole traders and 19.2 c) entities resident in Italy: business assets and
liabilities. -/
def prospetto30b : ContenutoProspetto := .attivitaPassivitaImpresa
/-- @fonte tu_adempimenti 30 1 c
Professionals and associations: assets to be depreciated (TU redditi art. 55)
and past depreciation. -/
def prospetto30c : ContenutoProspetto := .beniAmmortizzabiliEAmmortamenti
/-- @fonte tu_adempimenti 30 1 d
Non-residents with an Italian permanent establishment: its assets and
liabilities. -/
def prospetto30d : ContenutoProspetto := .attivitaPassivitaStabileOrganizzazione

/-- @fonte tu_adempimenti 30 1
Content of the prospetto by subject. -/
def contenutoProspetto (s : SoggettoContabile) (nonResidenteConSO : Bool) : Option ContenutoProspetto :=
  if nonResidenteConSO then some prospetto30d else
  match s with
  | .enteIres true | .societaPersone => some prospetto30a
  | .imprenditoreIndividuale | .enteIres false => some prospetto30b
  | .professionista | .associazioneProfessionale => some prospetto30c
  | _ => none

/-- @fonte tu_adempimenti 31 1
Art. 30 does not apply to 30.1 a) and b) subjects (save entities with exclusive
or main commercial object) and non-resident natural persons whose revenues
(TU redditi art. 94) did not exceed 92,962.24 euro; they enter the 1 January
inventory value (art. 34) in the art. 23 register; failing that, art. 254 c. 3
applies and the sanction of TU sanzioni art. 34 c. 1-bis. -/
def esoneroProspetto (soggetto30ab enteCommercialePrincipale nonResidentePF : Bool) (ricavi : Euro) : Bool :=
  ((soggetto30ab && !enteCommercialePrincipale) || nonResidentePF) && ricavi ≤ 9296224

/-- Consequences for an exempt subject (c. 1, second and third periods): the
1 January inventory value must be entered in the art. 23 register by the
D.P.R. 126/2003 art. 1 deadline; failing that, art. 254 c. 3 applies and the
sanction of TU sanzioni art. 34 c. 1-bis is imposed. -/
inductive EsitoArt31
  | nonEsonerato | regolare | art254c3ESanzione
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 31 1 -/
def esitoArt31 (soggetto30ab enteCommercialePrincipale nonResidentePF : Bool) (ricavi : Euro)
    (annotazioneRimanenze : Option Data) (termineDPR126 : Data) : EsitoArt31 :=
  if !esoneroProspetto soggetto30ab enteCommercialePrincipale nonResidentePF ricavi then .nonEsonerato
  else if annotazioneRimanenze.any (fun d => entro d termineDPR126) then .regolare
  else .art254c3ESanzione

end LeanLeggi.Codice.Adempimenti
