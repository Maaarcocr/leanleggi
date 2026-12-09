import LeanLeggi.Codice.Iva.Art143_148
/-!
# TU IVA (D.Lgs. 10/2026), artt. 149–151: regimi speciali OSS non-UE,
OSS UE e IOSS
-/
namespace LeanLeggi.Codice.Iva.ParteB
open LeanLeggi.Codice

/-- A line of an OSS/IOSS return: Member State, rate, net amount, tax. -/
structure RigaOSS where
  stato : String
  aliquota : Int     -- percent
  imponibile : Euro  -- net of IVA
  imposta : Euro
  deriving Repr

/-- Registration request data. -/
structure RichiestaIdentificazione where
  nominativo : Option String           -- a)
  indirizziPostaliElettroniciWeb : Bool -- b)
  codiceFiscaleEstero : Option String  -- c) if provided for
  dichiarazioneNonStabilito : Bool     -- d) (non-EU OSS only)

/-- Grounds for exclusion common to the three regimes. -/
structure CauseEsclusione where
  comunicaCessazione : Bool            -- a)
  presuntaCessazione : Bool            -- b)
  requisitiVenutiMeno : Bool           -- c)
  inosservanzaPersistente : Bool       -- d)
  rappresentanteCessa : Bool := false  -- e) (IOSS)

def CauseEsclusione.base (c : CauseEsclusione) : Bool :=
  c.comunicaCessazione || c.presuntaCessazione || c.requisitiVenutiMeno || c.inosservanzaPersistente

/-! ## Art. 149 — OSS non-UE -/

/-- @fonte tu_iva 149 1
Taxable persons domiciled or resident outside the EU and not established in
any Member State may register in Italy for all services to non-taxable
customers in the EU; the Agenzia assigns an identification number. -/
def ammessoOSSNonUE (fuoriUE stabilitoInUE : Bool) (serviziB2CinUE : Bool) : Bool :=
  fuoriUE && !stabilitoInUE && serviziB2CinUE

/-- @fonte tu_iva 149 2
Users are relieved from the duties of title XII; if an invoice is issued,
artt. 72 ff. apply. -/
def dispensaTitoloXII (aderente : Bool) : Bool := aderente

/-- @fonte tu_iva 149 2
Number of the title of this TU whose duties OSS users are relieved from, as
written: «dispensati dagli obblighi di cui al titolo XII». -/
def titoloDispensaOSS : Nat := 12

/-- @fonte tu_iva 149 3
The request contains at least a) name or business name, b) postal and
electronic addresses incl. websites, c) foreign tax code if provided,
d) declaration of non-establishment in the EU. -/
def richiestaOSSNonUECompleta (codiceFiscalePrevisto : Bool) (r : RichiestaIdentificazione) : Bool :=
  r.nominativo.isSome && r.indirizziPostaliElettroniciWeb &&
  (!codiceFiscalePrevisto || r.codiceFiscaleEstero.isSome) && r.dichiarazioneNonStabilito

/-- @fonte tu_iva 149 4
Changes of data, cessation of the services, or loss of requirements are
notified to the Agenzia. -/
def comunicazioneDovuta (variazioneDati cessazione requisitiPersi : Bool) : Bool :=
  variazioneDati || cessazione || requisitiPersi

/-- @fonte tu_iva 149 5
Excluded if a) they notify cessation, b) cessation may be presumed,
c) requirements are no longer met, d) persistent non-compliance. -/
def esclusoOSSNonUE (c : CauseEsclusione) : Bool := c.base

/-- @fonte tu_iva 149 6
Quarterly return «entro la fine del mese successivo al trimestre», even
without operations, with a) id, b) services per Member State and rate, net,
c) rates, d) tax per rate and State. -/
def termineDichiarazioneOSS (anno : Int) (trimestre : Nat) : Data :=
  (Mese.mk anno (ultimoMeseTrimestre trimestre) |>.add 1).ultimoGiorno

def impostaPerStato (righe : List RigaOSS) (stato : String) : Euro :=
  ((righe.filter (·.stato == stato)).map (·.imposta)).foldl (· + ·) 0

def righeCoerenti (righe : List RigaOSS) : Bool :=
  righe.all fun r => r.imposta == pct r.imponibile r.aliquota 100

/-- @fonte tu_iva 149 7
Corrections within three years of the original due date, through a later
return, naming State, period and tax amount. -/
def correzioneAmmessa (scadenzaOriginaria dataCorrezione : Data) : Bool :=
  decide (dataCorrezione ≤ scadenzaOriginaria.addAnni 3)

/-- @fonte tu_iva 149 8
Amounts in other currencies use the ECB rate of the last day of the period
or, failing that, of the next publication day. `tassi` maps days to the
published rate (euro cents per unit ×10,000). -/
def cambioOSS (tassi : Data → Option Int) (ultimoGiorno : Data) : Option Int :=
  let giorni := (List.range 15).map fun (i : Nat) => ultimoGiorno.addGiorni (Int.ofNat i)
  (giorni.filterMap tassi).head?

/-- @fonte tu_iva 149 10
Tax due under the return is paid by the return deadline. -/
def terminePagamentoOSS (anno : Int) (trimestre : Nat) : Data := termineDichiarazioneOSS anno trimestre

/-- @fonte tu_iva 149 11
Records kept until the end of the tenth year after the operation and supplied
on request to the Italian and other Member States' authorities. -/
def fineConservazioneOSS (annoOperazione : Int) : Data := fineAnno (annoOperazione + 10)

/-- @fonte tu_iva 149 12
No deduction against OSS tax; Italian input tax refundable under art. 120 c. 2,
or deductible from tax on activities outside the regime (artt. 56–60).
Returns (deductible from OSS, deductible elsewhere, refundable). -/
def detrazioneOSS (impostaAcquistiItalia impostaAltreAttivita : Euro) : Euro × Euro × Euro :=
  let det := min impostaAcquistiItalia impostaAltreAttivita
  (0, det, impostaAcquistiItalia - det)

/-! ## Art. 150 — OSS UE -/

/-- Who may opt for the EU OSS (cc. 1–2). -/
structure SoggettoOSSUE where
  domiciliatoOResidenteInItalia : Bool
  extraUEConStabileInItalia : Bool
  extraUESenzaStabileUESpedisceDaItalia : Bool
  stabileAncheAltroStatoOSpedisceDaAltri : Bool

/-- @fonte tu_iva 150 1
Taxable persons domiciled in Italy (or resident without foreign domicile),
identified in Italy, may opt for artt. 149–150 for all B2C services in other
Member States, intra-EU distance sales (art. 6 cc. 1, 3) and platform-deemed
supplies (art. 7 c. 1 a)). -/
def puoOptareOSSUE (s : SoggettoOSSUE) : Bool :=
  s.domiciliatoOResidenteInItalia || s.extraUEConStabileInItalia || s.extraUESenzaStabileUESpedisceDaItalia

/-- @fonte tu_iva 150 2
Also non-EU persons with an Italian PE, or without an EU PE dispatching from
Italy; if they also have a PE elsewhere or dispatch from other States, the
option is irrevocable until the end of the second year after exercise. -/
def revocaOSSUEAmmessa (s : SoggettoOSSUE) (annoOpzione annoRevoca : Int) : Bool :=
  !s.stabileAncheAltroStatoOSpedisceDaAltri || annoRevoca > annoOpzione + 2

/-- @fonte tu_iva 150 3
The VAT number of art. 68 c. 1 is used also for the option. -/
def numeroOSSUE (partitaIvaArt68 : String) : String := partitaIvaArt68

/-- @fonte tu_iva 150 4
Exclusion on a)–d) as in art. 149 c. 5. -/
def esclusoOSSUE (c : CauseEsclusione) : Bool := c.base

/-- Content of the EU OSS return (c. 5 a)–f), c. 6 a)–b)). -/
structure DichiarazioneOSSUE where
  numeroId : Option String          -- a)
  servizi : List RigaOSS            -- b)
  venditeDistanza : List RigaOSS    -- c)
  cessioniInterfacce : List RigaOSS -- d)
  /-- c. 6 a): per PE in other States, its id -/
  righeStabili : List (String × List RigaOSS) := []
  /-- c. 6 b): per State of dispatch, its id if available -/
  righePartenza : List (String × Option String × List RigaOSS) := []

/-- @fonte tu_iva 150 5
The art. 149 c. 6 return shows a) id, b) services, c) distance sales, d)
platform-facilitated domestic supplies, each per State and rate net of IVA,
e) rates, f) tax per State. Returns the total tax due. -/
def totaleOSSUE (d : DichiarazioneOSSUE) : Euro :=
  let tutte := d.servizi ++ d.venditeDistanza ++ d.cessioniInterfacce ++
    (d.righeStabili.map (·.2)).foldl (· ++ ·) [] ++ (d.righePartenza.map (·.2.2)).foldl (· ++ ·) []
  (tutte.map (·.imposta)).foldl (· + ·) 0

def dichiarazioneOSSUECompleta (d : DichiarazioneOSSUE) : Bool :=
  d.numeroId.isSome && righeCoerenti (d.servizi ++ d.venditeDistanza ++ d.cessioniInterfacce)

/-- @fonte tu_iva 150 6
Also: a) for EU PEs, services by each PE in other States with totals and the
PE's id; b) for goods dispatched from other States, per State of departure and
arrival, totals and the id of each departure State (if available for distance
sales and art. 7 c. 1 a) supplies). -/
def datiStabiliPartenzaCompleti (d : DichiarazioneOSSUE) (idObbligatorio : Bool) : Bool :=
  d.righeStabili.all (fun (id, _) => id != "") &&
  d.righePartenza.all (fun (_, id, _) => !idObbligatorio || id.isSome)

/-- @fonte tu_iva 150 7
No deduction against OSS tax; deduction from tax on non-OSS activities. -/
def detrazioneOSSUE (impostaAcquistiItalia impostaAltreAttivita : Euro) : Euro × Euro :=
  (0, min impostaAcquistiItalia impostaAltreAttivita)

/-! ## Art. 151 — IOSS -/

/-- A distance sale of imported goods. -/
structure VenditaImportata where
  valoreIntrinseco : Euro
  accisa : Bool

/-- @fonte tu_iva 151 17
For c. 1 the euro value of the import uses the ECB rate of the first working
day of October, effective from 1 January of the next year. `tassoOttobre y`
= rate (cents per unit ×10,000) of the first working day of October of y. -/
def valoreEuroIOSS (tassoOttobre : Int → Int) (annoVendita : Int) (importoValuta : Int) : Euro :=
  importoValuta * tassoOttobre (annoVendita - 1) / 10000

/-- @fonte tu_iva 151 1
IOSS: distance sales of imported goods (art. 6 cc. 2–3), non-excise, in
consignments of intrinsic value ≤ 150 euro. Non-EU persons without Italian PE
must use a single fiscal representative unless established in a third country
with an equivalent mutual-assistance agreement and selling goods from there;
others may opt directly or through a representative. -/
def venditaIOSS (v : VenditaImportata) : Bool := !v.accisa && v.valoreIntrinseco ≤ euro 150

def rappresentanteObbligatorio (paeseTerzoSenzaStabileInItalia accordoAssistenza beniDaQuelPaese : Bool) : Bool :=
  paeseTerzoSenzaStabileInItalia && !(accordoAssistenza && beniDaQuelPaese)

/-- @fonte tu_iva 151 2
The supply takes place and tax becomes chargeable «nel momento in cui il
pagamento e' accettato». -/
def esigibilitaIOSS (accettazionePagamento : Data) : Data := accettazionePagamento

/-- @fonte tu_iva 151 3
Users are relieved from the duties of title II; artt. 72 ff. apply if an
invoice is issued. -/
def dispensaTitoloII (aderente : Bool) : Bool := aderente

/-- @fonte tu_iva 151 3
Number of the title whose duties IOSS users are relieved from, as written:
«dispensati dagli obblighi di cui al titolo II». -/
def titoloDispensaIOSS : Nat := 2

/-- @fonte tu_iva 151 4
Option by request to the Agenzia, which assigns an IOSS number; with a PE in
another Member State, irrevocable until the end of the second year after
exercise. -/
def revocaIOSSAmmessa (stabileAltroStato : Bool) (annoOpzione annoRevoca : Int) : Bool :=
  !stabileAltroStato || annoRevoca > annoOpzione + 2

/-- @fonte tu_iva 151 5
The request precedes use of the regime and contains a) name, b) addresses and
websites, c) VAT or tax id if provided. -/
def richiestaIOSSCompleta (codicePrevisto : Bool) (r : RichiestaIdentificazione) (richiesta inizio : Data) : Bool :=
  decide (richiesta ≤ inizio) && r.nominativo.isSome && r.indirizziPostaliElettroniciWeb &&
  (!codicePrevisto || r.codiceFiscaleEstero.isSome)

/-- @fonte tu_iva 151 6
The fiscal representative gives the c. 5 data for itself and each
represented person, plus each one's IOSS number. -/
def comunicazioneRappresentante (rappresentati : List (RichiestaIdentificazione × Option String)) : Bool :=
  rappresentati.all fun (r, id) => r.nominativo.isSome && id.isSome

/-- @fonte tu_iva 151 7
Changes to the cc. 5–6 data are notified to the Agenzia. -/
def variazioneIOSSDaComunicare (variazione : Bool) : Bool := variazione

/-- @fonte tu_iva 151 8
Excluded on a)–d) and e) when the representative stops acting for them. -/
def esclusoIOSS (c : CauseEsclusione) : Bool := c.base || c.rappresentanteCessa

/-- @fonte tu_iva 151 9
The representative is excluded if a) for two consecutive calendar quarters
it represented nobody, b) it no longer meets the conditions, c) persistent
non-compliance. `rappresentatiPerTrimestre` = number represented, latest last. -/
def rappresentanteEscluso (rappresentatiPerTrimestre : List Nat) (condizioniPerse inosservanza : Bool) : Bool :=
  let ultimi := rappresentatiPerTrimestre.reverse.take 2
  (ultimi.length == 2 && ultimi.all (· == 0)) || condizioniPerse || inosservanza

/-- @fonte tu_iva 151 10
Monthly return «entro la fine del mese successivo», even without operations:
a) id, b) sales chargeable in the month per State of arrival and rate, net,
c) rates, d) tax per State. -/
def termineDichiarazioneIOSS (m : Mese) : Data := (m.add 1).ultimoGiorno

/-- @fonte tu_iva 151 11
Corrections within three years of the original due date. -/
def correzioneIOSSAmmessa (scadenza correzione : Data) : Bool := correzioneAmmessa scadenza correzione

/-- @fonte tu_iva 151 12
Foreign-currency prices use the ECB rate of the last day of the period, or of
the next publication day. -/
def cambioIOSS (tassi : Data → Option Int) (ultimoGiorno : Data) : Option Int := cambioOSS tassi ultimoGiorno

/-- @fonte tu_iva 151 14
Payment by the return deadline. -/
def terminePagamentoIOSS (m : Mese) : Data := termineDichiarazioneIOSS m

/-- @fonte tu_iva 151 15
Records kept until the end of the tenth year and supplied electronically on
request. -/
def fineConservazioneIOSS (annoOperazione : Int) : Data := fineAnno (annoOperazione + 10)

/-- @fonte tu_iva 151 16
No deduction against IOSS tax; Italian input tax refundable under art. 120
c. 2 or deductible from non-IOSS activities. -/
def detrazioneIOSS (impostaAcquistiItalia impostaAltreAttivita : Euro) : Euro × Euro × Euro :=
  detrazioneOSS impostaAcquistiItalia impostaAltreAttivita

/-!
@nonnormativo tu_iva 149 9 forms and electronic transmission set by provvedimento of the Agenzia
@nonnormativo tu_iva 151 13 forms and electronic transmission set by provvedimento of the Agenzia
-/

theorem es149 : termineDichiarazioneOSS 2026 4 = ⟨2027, 1, 31⟩ := by decide
theorem es151 : venditaIOSS ⟨euro 150, false⟩ = true := by decide
theorem es151b : termineDichiarazioneIOSS ⟨2026, 1⟩ = ⟨2026, 2, 28⟩ := by decide

end LeanLeggi.Codice.Iva.ParteB
