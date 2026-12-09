import LeanLeggi.Codice.Iva.VocabolarioB
/-!
# TU IVA (D.Lgs. 10/2026), artt. 86–95: registri, variazioni, semplificazioni
-/
namespace LeanLeggi.Codice.Iva.ParteB
open LeanLeggi.Codice

/-! ## Art. 86 — Registrazione delle fatture -/

/-- @fonte tu_iva 86 1
«annotare in apposito registro le fatture emesse, nell'ordine della loro
numerazione, entro il giorno 15 del mese successivo a quello di effettuazione
delle operazioni e con riferimento allo stesso mese»; deferred invoices of
art. 72 c. 4 b) by the 15th of the month after issue, referred to that month.
Returns (deadline, month the entry refers to). -/
def terminiRegistrazioneFattura (effettuazione emissione : Data) (differitaArt72c4b : Bool) :
    Data × Mese :=
  if differitaArt72c4b then (giornoDelMeseSuccessivo emissione 15, emissione.meseDi)
  else (giornoDelMeseSuccessivo effettuazione 15, effettuazione.meseDi)

/-- @fonte tu_iva 86 1
Entries must follow the invoices' numbering order. -/
def ordineNumerazione (numeriAnnotati : List Nat) : Bool :=
  (numeriAnnotati.zip numeriAnnotati.tail).all fun (a, b) => a < b

/-- One rate bucket of an invoice. -/
structure RigaAliquota where
  aliquota : Nat          -- percent ×100 (e.g. 2200)
  imponibile : Euro
  imposta : Euro
  deriving Repr

/-- A registration entry for an issued invoice. -/
structure AnnotazioneEmessa where
  numero : Option Nat
  dataEmissione : Option Data
  righe : List RigaAliquota
  /-- ditta/denominazione/ragione sociale, or name and surname -/
  nominativo : Option String
  /-- for operations of art. 72 cc. 6–7: title of non-application (and norm) -/
  titoloInapplicabilita : Option String := none

/-- Facts on the counterparty of an issued invoice. -/
structure ControparteEmessa where
  /-- art. 64 c. 2 (self-invoice by the purchaser): the supplier is named -/
  autofatturaArt64c2 : Bool
  /-- the other party is an impresa, società or ente -/
  impresaSocietaEnte : Bool
  /-- operations of art. 72 cc. 6 and 7 (no tax charged) -/
  operazioneArt72c6o7 : Bool

/-- @fonte tu_iva 86 2
«devono essere indicati il numero progressivo e la data di emissione …,
l'ammontare imponibile … e l'ammontare dell'imposta, distinti secondo
l'aliquota applicata, e la ditta … del cessionario … ovvero, nelle ipotesi di
cui all'articolo 64, comma 2, del cedente». Returns which party must be named. -/
def parteDaIndicare (c : ControparteEmessa) : Parte :=
  if c.autofatturaArt64c2 then .cedentePrestatore else .cessionarioCommittente

/-- @fonte tu_iva 86 2
Required content of the entry (with c. 3's alternatives). -/
def annotazioneEmessaCompleta (c : ControparteEmessa) (a : AnnotazioneEmessa) : Bool :=
  a.numero.isSome && a.dataEmissione.isSome && !a.righe.isEmpty && a.nominativo.isSome &&
  (if c.operazioneArt72c6o7 then a.titoloInapplicabilita.isSome else true)

/-- What identifies the counterparty in the entry. -/
inductive Identificativo | dittaDenominazioneRagioneSociale | nomeCognome
  deriving DecidableEq, Repr

/-- @fonte tu_iva 86 3
«Se l'altro contraente non e' un'impresa, societa' o ente devono essere
indicati … il nome e il cognome»; for art. 72 cc. 6–7 operations «in luogo
dell'ammontare dell'imposta, il titolo di inapplicabilita'». Returns
(identifier, whether the tax amount is replaced by the title). -/
def contenutoArt86c3 (c : ControparteEmessa) : Identificativo × Bool :=
  (if c.impresaSocietaEnte then .dittaDenominazioneRagioneSociale else .nomeCognome,
   c.operazioneArt72c6o7)

/-- @fonte tu_iva 86 4
In the case of art. 24 c. 5 the issued invoices must be registered also by the
recipient «in apposito registro, e numerato ai sensi dell'articolo 95».
@parziale modalities and deadlines are set by ministerial decree -/
def registraAncheDestinatario (ipotesiArt24c5 : Bool) : Bool := ipotesiArt24c5

/-! ## Art. 87 — Registrazione dei corrispettivi -/

/-- A day's takings register entry. -/
structure AnnotazioneCorrispettivi where
  giornoOperazioni : Data
  /-- global takings and tax per rate (tax-inclusive takings, c. 2) -/
  perAliquota : List RigaAliquota
  /-- global takings of art. 72 cc. 6–7 operations, per type -/
  nonImponibiliPerTipo : List (String × Euro)

/-- @fonte tu_iva 87 1
Retailers and the art. 81 taxpayers «possono annotare … relativamente alle
operazioni effettuate in ciascun giorno, l'ammontare globale dei
corrispettivi»; «entro il giorno non festivo successivo».
`festivo` is an input (calendar of holidays). -/
def terminiAnnotazioneCorrispettivi (festivo : Data → Bool) (giorno : Data) : Data :=
  -- first following non-holiday day (search up to 30 days)
  let candidati := (List.range 30).map fun (i : Nat) => giorno.addGiorni (Int.ofNat i + 1)
  (candidati.find? fun d => !festivo d).getD (giorno.addGiorni 1)

/-- @fonte tu_iva 87 1
Option open to art. 81 subjects in place of art. 86. -/
def puoAnnotareCorrispettivi (soggettoArt81 : Bool) : Bool := soggettoArt81

/-- @fonte tu_iva 87 2
The daily amount includes the takings of operations invoiced (including
immovables, capital goods and art. 64 c. 2), «includendo nel corrispettivo
anche l'imposta». -/
def ammontareGiornaliero (corrispettiviNonFatturati corrispettiviFatturatiIvaInclusa : Euro) : Euro :=
  corrispettiviNonFatturati + corrispettiviFatturatiIvaInclusa

/-- @fonte tu_iva 87 3
If the Minister so allows for a category of retailers selling goods at
different rates, takings are split among rates «in proporzione degli
acquisti». Returns takings attributed to each rate given purchases per rate. -/
def ripartizioneCorrispettivi (corrispettivi : Euro) (acquistiPerAliquota : List (Nat × Euro)) :
    List (Nat × Euro) :=
  let tot := (acquistiPerAliquota.map (·.2)).foldl (· + ·) 0
  acquistiPerAliquota.map fun (a, q) => (a, if tot = 0 then 0 else corrispettivi * q / tot)

/-- @fonte tu_iva 87 4
A retailer keeping the register elsewhere than the place of sale must make the
same entries, within the same deadlines, also in a «registro di prima nota» at
each place of sale. Modalities by ministerial decree. -/
def obbligoPrimaNota (registroAltroLuogo : Bool) : Bool := registroAltroLuogo

/-! ## Art. 88 — Registrazione degli acquisti -/

/-- @fonte tu_iva 88 1
Purchase invoices and customs summaries must be registered before the periodic
settlement in which deduction is exercised «e comunque entro il termine di
presentazione della dichiarazione annuale relativa al secondo anno successivo
a quello di ricezione della fattura». The return deadline is an input. -/
def registrazioneAcquistoTempestiva (dataRegistrazione termineLiquidazioneDetrazione : Data)
    (termineDichiarazione : Int → Data) (annoRicezione : Int) : Bool :=
  decide (dataRegistrazione ≤ termineLiquidazioneDetrazione) &&
  decide (dataRegistrazione ≤ termineDichiarazione (annoRicezione + 2))

/-- A purchase register entry. -/
structure AnnotazioneAcquisto where
  dataDocumento : Option Data
  nominativoCedente : Option String
  righe : List RigaAliquota
  titoloInapplicabilita : Option String := none

/-- @fonte tu_iva 88 2
«devono risultare la data della fattura o dichiarazione doganale, la ditta …
del cedente … ovvero il nome e cognome …, nonche' l'ammontare imponibile e
l'ammontare dell'imposta distinti secondo l'aliquota». -/
def annotazioneAcquistoCompleta (a : AnnotazioneAcquisto) : Bool :=
  a.dataDocumento.isSome && a.nominativoCedente.isSome && !a.righe.isEmpty

/-- @fonte tu_iva 88 3
For invoices of art. 72 cc. 6–7 operations the title of non-application
replaces the tax amount. -/
def annotazioneAcquistoCompletaArt72 (operazioneArt72c6o7 : Bool) (a : AnnotazioneAcquisto) : Bool :=
  annotazioneAcquistoCompleta a && (!operazioneArt72c6o7 || a.titoloInapplicabilita.isSome)

/-! ## Art. 89 — Semplificazioni amministrative e contabili -/

/-- Draft documents the Agenzia makes available. -/
inductive Bozza | registri86e88 | liquidazionePeriodica | dichiarazioneAnnuale
  deriving DecidableEq, Repr

/-- @fonte tu_iva 89 1
From operations of 1 July 2021, for all IVA subjects resident and established
in Italy: drafts of a) the registers of artt. 86 and 88, b) the periodic
settlement. -/
def bozzeDisponibili (dataOperazione : Data) (residenteStabilito : Bool) : List Bozza :=
  if !residenteStabilito then [] else
  (if decide (Data.mk 2021 7 1 ≤ dataOperazione) then [.registri86e88, .liquidazionePeriodica] else []) ++
  (if decide (Data.mk 2022 1 1 ≤ dataOperazione) then [.dichiarazioneAnnuale] else [])

/-- @fonte tu_iva 89 2
From operations of 1 January 2022 also the draft annual return (included in
`bozzeDisponibili`). -/
def bozzaDichiarazioneDisponibile (dataOperazione : Data) (residenteStabilito : Bool) : Bool :=
  (bozzeDisponibili dataOperazione residenteStabilito).contains .dichiarazioneAnnuale

/-- @fonte tu_iva 89 3
Who validates (or completes) the draft registers is relieved from keeping
the registers of artt. 86 and 88, save the register of TU adempimenti art. 23
c. 2; the duty remains for those opting for art. 23 c. 5 bookkeeping.
Returns whether registers 86/88 must be kept. -/
def obbligoRegistri86e88 (convalidaOIntegraBozze opzioneArt23c5 : Bool) : Bool :=
  opzioneArt23c5 || !convalidaOIntegraBozze

/-! ## Art. 90 — Registro unico delle fatture nelle PA -/

/-- Entry of the PA invoice register, c. 1 a)–o). -/
structure AnnotazionePA where
  codiceProgressivo : Option Nat                -- a)
  protocolloEntrata : Option String             -- b)
  numeroFattura : Option String                 -- c)
  dataEmissione : Option Data                   -- d)
  creditoreECodiceFiscale : Option String       -- e)
  oggetto : Option String                       -- f)
  importoLordo : Option Euro                    -- g)
  scadenza : Option Data                        -- h)
  impegnoOCapitolo : Option String              -- i)
  rilevanteIva : Option Bool                    -- l)
  cig : Option String                           -- m)
  cup : Option String                           -- n)
  altro : List String := []                     -- o)

/-- Facts of a PA invoice. -/
structure FattiFatturaPA where
  enteContabilitaFinanziaria : Bool
  esclusoTracciabilitaL136 : Bool
  /-- public works, extraordinary maintenance, EU-funded, or art. 11 L. 3/2003 -/
  richiedeCup : Bool
  ricevimento : Data
  registrazione : Data

/-- @fonte tu_iva 90 1
PAs of art. 1 c. 2 D.Lgs. 165/2001 keep a single invoice register in which
invoices are entered «entro dieci giorni dal ricevimento»; sector registers
are excluded; entries carry a)–o) (i) only for financial-accounting entities,
m) unless excluded from traceability, n) when a CUP is required). -/
def annotazionePAConforme (f : FattiFatturaPA) (a : AnnotazionePA) (registroDiSettore : Bool) : Bool :=
  !registroDiSettore &&
  decide (f.registrazione.toGiorno - f.ricevimento.toGiorno ≤ 10) &&
  a.codiceProgressivo.isSome && a.protocolloEntrata.isSome && a.numeroFattura.isSome &&
  a.dataEmissione.isSome && a.creditoreECodiceFiscale.isSome && a.oggetto.isSome &&
  a.importoLordo.isSome && a.scadenza.isSome &&
  (!f.enteContabilitaFinanziaria || a.impegnoOCapitolo.isSome) &&
  a.rilevanteIva.isSome &&
  (f.esclusoTracciabilitaL136 || a.cig.isSome) &&
  (!f.richiedeCup || a.cup.isSome)

/-- @fonte tu_iva 90 1
In force from 1 July 2014. -/
def registroPAObbligatorio (oggi : Data) : Bool := decide (Data.mk 2014 7 1 ≤ oggi)

/-! ## Art. 91 — Modalità e termini speciali -/

/-- @fonte tu_iva 91 1
The Minister may set by decree modalities and deadlines for a)–e).
@parziale pure delegation; the decree content is external -/
inductive AmbitoDecretoArt91
  | a_settoriSediCommissionari | b_estimatoriImballaggiPrezzoIgnoto | c_artiProfessioniOnerose
  | d_macchineElettrocontabili | e_acquaGasEnergiaLampadeVotive
  deriving DecidableEq, Repr

/-- @fonte tu_iva 91 1 d
Users of accounting machines must still account, in returns and periodic
settlements, for «tutte le operazioni soggette a registrazione nel periodo». -/
def operazioniDaConsiderare (soggetteRegistrazioneNelPeriodo : List Euro) : Euro :=
  soggetteRegistrazioneNelPeriodo.foldl (· + ·) 0

/-- @fonte tu_iva 91 2
Return to the producer or free replacement of unsold goods, provided by law,
usage or contract, takes place «senza applicazione dell'imposta» under the
formalities set by decree.
@parziale formalities are external -/
def restituzioneInvendutiSenzaImposta (previstaDaLeggeUsoOContratto formalitaOsservate : Bool) : Bool :=
  previstaDaLeggeUsoOContratto && formalitaOsservate

/-- A company in an IVA group payment procedure. -/
structure SocietaGruppoVersamenti where
  saldo : Euro                 -- tax due (>0) or deductible surplus (<0) of the period
  /-- prior-year surplus from the annual return -/
  eccedenzaAnnoPrecedente : Euro
  /-- already in the procedure in the previous period -/
  aderenteAnnoPrecedente : Bool

/-- @fonte tu_iva 91 3
«Si considera controllata la societa' le cui azioni o quote sono possedute per
oltre la meta' dall'altra, almeno dal 1º luglio dell'anno solare precedente a
quello di esercizio dell'opzione.» `quota` as (num, den). -/
def controllataArt91 (quota : Int × Int) (possessoDal : Data) (annoOpzione : Int) : Bool :=
  decide (2 * quota.1 > quota.2) && decide (possessoDal ≤ Data.mk (annoOpzione - 1) 7 1)

/-- @fonte tu_iva 91 3
Group payment: the parent pays the total due by itself and the controlled
companies «al netto delle eccedenze detraibili»; prior-year surpluses of
companies not already in the procedure in that period are ignored (they follow
art. 114). The option is notified in the IVA return of the starting year.
@parziale the procedure exists only if the Minister so provides by decree -/
def versamentoGruppo (societa : List SocietaGruppoVersamenti) : Euro :=
  societa.foldl (fun acc s => acc + s.saldo -
    (if s.aderenteAnnoPrecedente then s.eccedenzaAnnoPrecedente else 0)) 0

/-! ## Art. 92 — Variazioni dell'imponibile o dell'imposta -/

/-- @fonte tu_iva 92 1
When, after the invoice is issued or the art. 86/87 registration is made, «l'ammontare
imponibile di un'operazione o quello della relativa imposta viene ad aumentare
per qualsiasi motivo, compresa la rettifica di inesattezze», artt. 72 ff. apply
«in relazione al maggiore ammontare». Inputs are (taxable amount, tax) before
and after; returns the increases (taxable, tax) to invoice, or `none` when
nothing increased or the invoice/registration has not yet occurred. -/
def variazioneInAumento (fatturaEmessaORegistrata : Bool)
    (originale nuovo : Euro × Euro) : Option (Euro × Euro) :=
  if fatturaEmessaORegistrata && (nuovo.1 > originale.1 || nuovo.2 > originale.2) then
    some (max 0 (nuovo.1 - originale.1), max 0 (nuovo.2 - originale.2))
  else none

/-- Causes of a decrease (c. 2, c. 4). -/
inductive CausaVariazione
  | nullitaAnnullamentoRevocaRisoluzioneRescissione
  | abbuonoScontoContrattuale
  | sopravvenutoAccordo
  | rettificaFatturazioneArt72c9
  | mancatoPagamentoProceduraConcorsuale
  | mancatoPagamentoEsecuzioneInfruttuosa
  deriving DecidableEq, Repr

/-- Facts for a decrease. -/
structure FattiVariazione where
  causa : CausaVariazione
  fatturaEmessaERegistrata : Bool
  effettuazione : Data
  dataEvento : Data
  /-- c. 9: continuous/periodic contract resolved for breach, and this supply
  was correctly performed by both parties -/
  prestazioneCorrettamenteAdempiuta : Bool := false

/-- @fonte tu_iva 92 2
After registration, if the operation fails in whole or part or its base is
reduced by nullity, annulment, revocation, resolution, rescission and similar,
or contractual discounts, the supplier «ha diritto di portare in detrazione …
l'imposta corrispondente alla variazione». -/
def causaArt92c2 : CausaVariazione → Bool
  | .nullitaAnnullamentoRevocaRisoluzioneRescissione | .abbuonoScontoContrattuale => true
  | _ => false

/-- @fonte tu_iva 92 3
Not after one year from the operation when due to a later agreement between
the parties; within the same term also for invoicing errors that led to
art. 72 c. 9. -/
def entroAnnoSeAccordo (f : FattiVariazione) : Bool :=
  decide (f.dataEvento ≤ f.effettuazione.addAnni 1)

/-- @fonte tu_iva 92 4
Also on non-payment: a) from the opening of insolvency proceedings (or court
approval of a debt-restructuring agreement, art. 57 CCII, or registration of
an attested recovery plan, art. 56 CCII); b) after unsuccessful individual
enforcement. -/
def causaArt92c4 : CausaVariazione → Bool
  | .mancatoPagamentoProceduraConcorsuale | .mancatoPagamentoEsecuzioneInfruttuosa => true
  | _ => false

/-- @fonte tu_iva 92 9
On resolution of a continuous or periodic contract for breach, no variation for
supplies both parties correctly performed. -/
def esclusaArt92c9 (f : FattiVariazione) : Bool :=
  f.causa == .nullitaAnnullamentoRevocaRisoluzioneRescissione && f.prestazioneCorrettamenteAdempiuta

/-- @fonte tu_iva 92 2
Right to the decrease (cc. 2, 3, 4, 9 together): returns the tax the supplier
may deduct, given the tax on the reduced part. -/
def detrazioneVariazione (f : FattiVariazione) (impostaCorrispondente : Euro) : Euro :=
  let ammessa :=
    f.fatturaEmessaERegistrata && !esclusaArt92c9 f &&
    (causaArt92c2 f.causa || causaArt92c4 f.causa ||
     ((f.causa == .sopravvenutoAccordo || f.causa == .rettificaFatturazioneArt72c9) && entroAnnoSeAccordo f))
  if ammessa then impostaCorrispondente else 0

/-- @fonte tu_iva 92 5
The purchaser who has registered the operation must register the variation
«nei limiti della detrazione operata», save its right to recover the rivalsa
paid; not in the insolvency case of c. 4 a). Returns the tax to re-debit. -/
def riversamentoCessionario (detrazioneOperata impostaVariazione : Euro)
    (giaRegistratoArt88 : Bool) (causa : CausaVariazione) : Euro :=
  if giaRegistratoArt88 && causa != .mancatoPagamentoProceduraConcorsuale then
    min detrazioneOperata impostaVariazione
  else 0

/-- @fonte tu_iva 92 6
If after the events of c. 4 the price is paid, c. 1 applies (supplier
re-debits); the purchaser who complied with c. 5 may deduct the increase.
Returns (supplier's increase, purchaser's deduction). -/
def pagamentoSuccessivo (impostaSulPagato : Euro) (cessionarioHaAdempiutoC5 : Bool) : Euro × Euro :=
  (impostaSulPagato, if cessionarioHaAdempiutoC5 then impostaSulPagato else 0)

/-- Registers. -/
inductive Registro | fatture86 | corrispettivi87 | acquisti88
  deriving DecidableEq, Repr

/-- @fonte tu_iva 92 7
Material or calculation errors in registrations and periodic settlements:
increases of tax noted in the art. 86 register, decreases in the art. 88
register; transcription errors in the art. 87 register corrected there. -/
def registroCorrezione (aumento : Bool) (erroreTrascrizioneCorrispettivi : Bool) : Registro :=
  if erroreTrascrizioneCorrispettivi then .corrispettivi87
  else if aumento then .fatture86 else .acquisti88

/-- @fonte tu_iva 92 7
Articles whose registrations c. 7 says are corrected this way, as written:
«registrazioni di cui agli articoli 86, 88 e 95». -/
def articoliRegistrazioniArt92c7 : List Nat := [86, 88, 95]

/-- Articles of this chapter that prescribe registrations: 86 (invoices),
87 (takings), 88 (purchases); art. 95 only governs keeping and storage. -/
def articoliCheDisciplinanoRegistrazioni : List Nat := [86, 87, 88]

/-- @fonte tu_iva 92 8
The variations of cc. 2–5 and 7 may be made also by correcting entries:
supplier on the registers of artt. 86/87, purchaser on art. 88. -/
def registroRettifica : Parte → List Registro
  | .cedentePrestatore => [.fatture86, .corrispettivi87]
  | .cessionarioCommittente => [.acquisti88]

/-- @fonte tu_iva 92 10
Purchasers liable to tax under artt. 64, 66 or 139 (reverse charge) may also
use c. 2, and c. 5 then applies to them. -/
def variazioneCessionarioDebitore (debitoreArt64_66_139 presuppostiC2 : Bool) : Bool :=
  debitoreArt64_66_139 && presuppostiC2

/-- Insolvency events of c. 11. -/
inductive EventoConcorsuale
  | sentenzaLiquidazioneGiudiziale | provvedimentoLCA | decretoAmmissioneConcordato
  | decretoAmministrazioneStraordinaria
  deriving DecidableEq, Repr

/-- @fonte tu_iva 92 11
The debtor is subject to insolvency proceedings from the date of the judgment,
order or decree listed. -/
def dataAssoggettamento (eventi : List (EventoConcorsuale × Data)) : Option Data :=
  -- the earliest of the listed judgments, orders or decrees
  eventi.foldl (fun acc (_, d) => match acc with
    | none => some d
    | some m => some (if d < m then d else m)) none

/-- Kinds of enforcement. -/
inductive Esecuzione
  | pressoTerzi (nienteDaPignorare : Bool)
  | mobiliare (mancanzaBeni impossibilitaAccesso irreperibilita : Bool)
  | astaDeserta (volteDeserta : Nat) (interrottaPerOnerosita : Bool)

/-- @fonte tu_iva 92 12
Individual enforcement is in any case unsuccessful: a) garnishment, nothing at
the third party; b) movables: no goods, no access, or debtor untraceable;
c) after three deserted auctions, stopped for excessive cost. -/
def esecuzioneInfruttuosa : Esecuzione → Bool
  | .pressoTerzi n => n
  | .mobiliare a b c => a || b || c
  | .astaDeserta k i => k ≥ 3 && i

/-! ## Art. 93 — Bollettario a madre e figlia -/

/-- Kind of activity for the volume thresholds. -/
inductive TipoAttivita | serviziOProfessioni | altreAttivita
  deriving DecidableEq, Repr

/-- @fonte tu_iva 93 1
Volume d'affari of the previous year not above 500,000 euro (services, arts
and professions) or 800,000 euro (other activities); mixed activities without
separate recording use 800,000 for all. -/
def ammessoBollettario (volumePrecedente : Euro) (attivita : List TipoAttivita) (annotazioneDistinta : Bool)
    (volumeServizi volumeAltre : Euro) : Bool :=
  let misto := attivita.contains .serviziOProfessioni && attivita.contains .altreAttivita
  if misto then
    if annotazioneDistinta then volumeServizi ≤ euro 500000 && volumeAltre ≤ euro 800000
    else volumePrecedente ≤ euro 800000
  else if attivita.contains .serviziOProfessioni then volumePrecedente ≤ euro 500000
  else volumePrecedente ≤ euro 800000

/-- @fonte tu_iva 93 2
Operations described in both parts with the art. 72 c. 2 data; «la parte
figlia costituisce fattura» and is delivered under art. 72 c. 4. -/
def parteFigliaEFattura (descrittaInEntrambeLeParti datiArt72c2 : Bool) : Bool :=
  descrittaInEntrambeLeParti && datiArt72c2

/-! ## Art. 94 — Dispensa per le operazioni esenti -/

/-- @fonte tu_iva 94 1
After prior notice, relief from invoicing and registering exempt operations of
art. 37, except c. 1 n), t), u) and c. 3; other duties stay, including issuing
an invoice when the customer asks. `letteraArt37` = the letter of art. 37 c. 1,
or "c3". -/
def dispensaFattura (comunicata : Bool) (letteraArt37 : String) (richiestaCliente : Bool) : Bool :=
  comunicata && !(["n", "t", "u", "c3"].contains letteraArt37) && !richiestaCliente

/-- @fonte tu_iva 94 2
Under the relief no deduction on purchases and imports, and the annual return
is due even without taxable operations. Returns (deductible tax, return due). -/
def effettiDispensa (_impostaAcquisti : Euro) : Euro × Bool := (0, true)

/-- @fonte tu_iva 94 3
The choice is made in the return for the previous year or the start-of-
activity declaration and lasts until revoked, «in ogni caso per almeno un
triennio»; revocation, in the annual return, takes effect from the current
year. -/
def dispensaInVigore (annoInizio : Int) (annoRevoca : Option Int) (anno : Int) : Bool :=
  anno ≥ annoInizio &&
  match annoRevoca with
  | none => true
  | some r => anno < max r (annoInizio + 3)

/-! ## Art. 95 — Tenuta e conservazione -/

/-- @fonte tu_iva 95 1
Registers (bollettari included) kept under art. 2219 c.c., pages numbered,
exempt from stamp duty; loose-leaf or machine printouts only under modalities
approved on request. -/
def registroRegolare (tenutoArt2219 pagineNumerate : Bool) (fogliMobili approvatoAmministrazione : Bool) : Bool :=
  tenutoArt2219 && pagineNumerate && (!fogliMobili || approvatoAmministrazione)

/-- @fonte tu_iva 95 2
One register may be numbered and stamped for all entries of artt. 86–88 if
each entry in those registers shows page and line in the single register. -/
def registroUnicoAmmesso (ogniAnnotazioneRiportaPaginaERiga : Bool) : Bool := ogniAnnotazioneRiportaPaginaERiga

/-- @fonte tu_iva 95 3
Electronic storage may be abroad only in a State with a mutual-assistance
instrument; the established subject ensures automated access and printability.
The art. 29 TU adempimenti terms are computed in
`Collegamenti.Iva.conservazioneArt95c3`. -/
def conservazioneEsteroAmmessa (inItalia strumentoAssistenzaReciproca accessoAutomatizzato : Bool) : Bool :=
  (inItalia || strumentoAssistenzaReciproca) && accessoAutomatizzato

/-- @fonte tu_iva 95 4
Platforms facilitating B2C supplies keep the documentation of art. 54-quater
Reg. 282/2011 «per un periodo di dieci anni, a partire dal 31 dicembre
dell'anno in cui l'operazione e' stata effettuata». Returns the end date. -/
def fineConservazionePiattaforma (annoOperazione : Int) : Data := fineAnno (annoOperazione + 10)

theorem es86 : terminiRegistrazioneFattura ⟨2026, 12, 20⟩ ⟨2026, 12, 20⟩ false = (⟨2027, 1, 15⟩, ⟨2026, 12⟩) := by decide
theorem es93 : ammessoBollettario (euro 600000) [.altreAttivita] false 0 0 = true := by decide
theorem es92c1_imposta : variazioneInAumento true (10000, 1000) (10000, 2200) = some (0, 1200) := by decide
theorem es92c11 : dataAssoggettamento [(.decretoAmmissioneConcordato, ⟨2026, 5, 1⟩),
    (.sentenzaLiquidazioneGiudiziale, ⟨2026, 3, 1⟩)] = some ⟨2026, 3, 1⟩ := by decide
theorem es94 : dispensaInVigore 2025 (some 2026) 2027 = true := by decide

end LeanLeggi.Codice.Iva.ParteB

/-!
@nonnormativo tu_iva 89 4 delegation to a provvedimento of the Agenzia for implementing provisions
@nonnormativo tu_iva 93 3 delegation to ministerial decrees on the characteristics of the bollettario
-/
