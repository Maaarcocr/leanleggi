import LeanLeggi.Codice.Iva.Art068_071
/-!
# TU IVA (D.Lgs. 10/2026), artt. 72–75: fatturazione, fattura semplificata,
fatture alle pubbliche amministrazioni, CIG e CUP
-/
namespace LeanLeggi.Codice.Iva
open LeanLeggi.Codice

/-! ## Art. 72 — Fatturazione delle operazioni -/

/-- Who issues an invoice. -/
inductive Emittente
  | cedente
  /-- the customer or a third party on the supplier's behalf (supplier stays liable) -/
  | clienteOTerzo (residenteSenzaAssistenza : Bool)
  deriving DecidableEq, Repr

/-- Facts on the supplier for self-billing by a client or third party in a
country without mutual assistance. -/
structure FattiDelega where
  comunicazionePreventiva : Bool
  anniAttivita : Nat
  /-- tax assessments or substantive IVA violations notified in the last five years -/
  attiNotificatiUltimi5Anni : Bool

/-- @fonte tu_iva 72 1
For each taxable operation the supplier issues an invoice (also as note,
bill, fee note) or ensures it is issued for it by the customer or a third
party; e-invoices need the recipient's acceptance; issue by a customer or
third party resident in a country without mutual assistance requires prior
notice to the Agenzia, at least five years of activity and no assessments or
substantive IVA violations notified in the previous five years. The invoice is
issued when delivered, sent, transmitted or made available. -/
def emissioneDelegataAmmessa (e : Emittente) (f : FattiDelega) : Bool :=
  match e with
  | .cedente => true
  | .clienteOTerzo false => true
  | .clienteOTerzo true =>
      f.comunicazionePreventiva && f.anniAttivita ≥ 5 && !f.attiNotificatiUltimi5Anni

def fatturaEmessaIl (giornoConsegnaOTrasmissione : Giorno) : Giorno := giornoConsegnaOTrasmissione

/-- Contents of an invoice (art. 72 c. 2). -/
structure ContenutoFattura where
  a_data : Bool
  b_numeroProgressivoUnivoco : Bool
  c_datiCedente : Bool
  d_partitaIvaCedente : Bool
  e_datiCessionario : Bool
  /-- f) VAT number of the customer, EU VAT number, or tax code for private customers -/
  f_identificativoCessionario : Bool
  g_naturaQualitaQuantita : Bool
  /-- h) date of operation or payment, if different from the issue date -/
  h_dataOperazione : Bool
  dataOperazioneDiversa : Bool
  i_corrispettiviEBase : Bool
  l_scontiPremi : Bool
  ciSonoScontiPremi : Bool
  /-- m) rate, tax and base, rounded to the cent -/
  m_aliquotaImposta : Bool
  /-- n) registration date and km/hours for intra-EU new means of transport -/
  n_datiMezzoNuovo : Bool
  mezzoNuovoIntra : Bool
  /-- o) note that it is issued by the customer or a third party -/
  o_annotazioneEmissioneDelegata : Bool
  emissioneDelegata : Bool

/-- @fonte tu_iva 72 2
The invoice contains a)–o) as applicable. -/
def fatturaCompleta (c : ContenutoFattura) : Bool :=
  c.a_data && c.b_numeroProgressivoUnivoco && c.c_datiCedente && c.d_partitaIvaCedente &&
    c.e_datiCessionario && c.f_identificativoCessionario && c.g_naturaQualitaQuantita &&
    (!c.dataOperazioneDiversa || c.h_dataOperazione) && c.i_corrispettiviEBase &&
    (!c.ciSonoScontiPremi || c.l_scontiPremi) && c.m_aliquotaImposta &&
    (!c.mezzoNuovoIntra || c.n_datiMezzoNuovo) &&
    (!c.emissioneDelegata || c.o_annotazioneEmissioneDelegata)

/-- One line of an invoice. -/
structure RigaFattura where
  aliquotaPct : Int
  imponibile : Euro
  deriving DecidableEq, Repr

/-- @fonte tu_iva 72 3
With different rates, g), i), m) are shown separately per rate; one invoice may
cover a day's operations to the same customer; batch e-invoices may share
common data; authenticity, integrity and legibility are ensured until the end
of the retention period (management controls, qualified signature, EDI or
equivalent); foreign-language invoices are translated on request. Returns the
per-rate summary (rate, base, tax). -/
def riepilogoPerAliquota (righe : List RigaFattura) : List (Int × Euro × Euro) :=
  let aliquote := righe.foldl (fun acc r => if acc.contains r.aliquotaPct then acc else acc ++ [r.aliquotaPct]) []
  aliquote.map fun a =>
    let base := somma ((righe.filter (·.aliquotaPct == a)).map (·.imponibile))
    (a, base, imposta base a)

theorem riepilogo_ex :
    riepilogoPerAliquota [⟨22, 10000⟩, ⟨10, 5000⟩, ⟨22, 2000⟩] = [(22, 12000, 2640), (10, 5000, 500)] := by
  decide

/-- Invoicing regimes of art. 72 c. 4. -/
inductive TempoFattura
  /-- ordinary: within twelve days of the operation (art. 24) -/
  | immediata
  /-- a) deferred: goods with transport document (d.P.R. 472/1996) or
  documented services to the same customer in the month (incl. RTI
  mandataries), one invoice by the 15th of the following month -/
  | a_differita
  /-- b) triangular supplies through the own supplier: within the month after delivery -/
  | b_triangolare
  /-- c) non-taxable B2B services to EU taxable persons (art. 17): by the 15th of next month -/
  | c_serviziUE
  /-- d) art. 24 c. 6 services rendered to or received from non-EU taxable persons: by the 15th -/
  | d_serviziExtraUE
  deriving DecidableEq, Repr

/-- Deadline for issuing the invoice. For the monthly cases the result is the
day index of the deadline, computed from the first day of the next month(s). -/
def termineEmissione (t : TempoFattura) (giornoOperazione inizioMeseSuccessivo
    fineMeseSuccessivo : Giorno) : Giorno :=
  match t with
  | .immediata => giornoOperazione + 12
  | .a_differita | .c_serviziUE | .d_serviziExtraUE => inizioMeseSuccessivo + 14
  | .b_triangolare => fineMeseSuccessivo

/-- @fonte tu_iva 72 4
The invoice is issued within twelve days of the operation (art. 24); paper
invoices in two copies; exceptions a)–d) (15th of the following month, or the
month after delivery for b)). -/
def fatturaTempestiva (t : TempoFattura) (giornoOperazione inizioMeseSuccessivo fineMeseSuccessivo
    giornoEmissione : Giorno) : Bool :=
  giornoEmissione ≤ termineEmissione t giornoOperazione inizioMeseSuccessivo fineMeseSuccessivo

/-- @fonte tu_iva 72 5
In the art. 64 c. 2 first-period cases (non-resident supplier) the customer
issues the invoice in a single copy, or has it issued by a third party under
its responsibility. Returns (issuer, number of copies). -/
def autofatturaNonResidente (casoArt64c2 : Bool) : String × Nat :=
  if casoArt64c2 then ("cessionario o committente (o terzo per suo conto)", 1)
  else ("cedente o prestatore", 2)

/-- Notes replacing the tax amount (art. 72 cc. 6–8). -/
inductive Annotazione
  | operazioneNonSoggetta | operazioneNonImponibile | operazioneEsente
  | margineBeniUsati | margineOggettiArte | margineAntiquariato | margineAgenzieViaggio
  | inversioneContabile | autofatturazione
  deriving DecidableEq, Repr

/-- Operations of c. 6. -/
inductive OperazioneC6
  /-- a) goods in transit or in customs-supervised places (art. 15 c. 1) -/
  | a_transitoDoganale
  /-- b) non-taxable operations of artt. 45, 48, 49, 51 -/
  | b_nonImponibili
  /-- c) art. 37 c. 1 exempt operations (except f)) -/
  | c_esenti (letteraF : Bool)
  /-- d) margin scheme for used goods, art, antiques -/
  | d_margine (tipo : Annotazione)
  /-- e) travel agencies' margin scheme (art. 141) -/
  | e_agenzieViaggio

/-- @fonte tu_iva 72 6
Invoices are also issued for a)–e), with the note instead of the tax («operazione
non soggetta», «non imponibile», «esente», «regime del margine - ...»); not for
exempt lotteries of art. 37 c. 1 f). Returns the required note, or `none` if no
invoice is required by this comma. -/
def annotazioneC6 : OperazioneC6 → Option Annotazione
  | .a_transitoDoganale => some .operazioneNonSoggetta
  | .b_nonImponibili => some .operazioneNonImponibile
  | .c_esenti f => if f then none else some .operazioneEsente
  | .d_margine t => some t
  | .e_agenzieViaggio => some .margineAgenzieViaggio

/-- @fonte tu_iva 72 7
Italian-established taxable persons also invoice operations outside the scope
under artt. 2, 15, 17–20, 22: a) to a taxable person liable in another member
state (not art. 37 c. 1 a)–d), m) operations): «inversione contabile»;
b) operations deemed outside the EU: «operazione non soggetta». -/
def annotazioneC7 (debitoreAltroStatoUE fuoriUE finanziariaEsclusa : Bool) : Option Annotazione :=
  if debitoreAltroStatoUE && !finanziariaEsclusa then some .inversioneContabile
  else if fuoriUE then some .operazioneNonSoggetta
  else none

/-- @fonte tu_iva 72 8
Invoices issued by the customer under its own obligation carry «autofatturazione». -/
def annotazioneC8 (obbligoProprioCessionario : Bool) : Option Annotazione :=
  if obbligoProprioCessionario then some .autofatturazione else none

/-- @fonte tu_iva 72 9
For invoices of non-existent operations, or overstating price or tax, the tax
is due on the whole amount indicated. -/
def impostaDovutaDaFattura (impostaReale impostaIndicata : Euro) (inesistente : Bool) : Euro :=
  if inesistente then impostaIndicata else max impostaReale impostaIndicata

/-- @fonte tu_iva 72 10
Costs of issuing invoices and related formalities cannot be charged to the
customer in any way. -/
def speseFatturaAddebitabili : Euro := 0

/-! ## Art. 73 — Fattura semplificata -/

/-- Kinds of operation excluded from simplified invoicing. -/
inductive EsclusaSemplificata
  /-- a) intra-EU supplies of art. 39 -/
  | a_cessioneIntra
  /-- b) art. 72 c. 7 a) operations (reverse charge abroad) -/
  | b_inversioneContabileUE
  deriving DecidableEq, Repr

/-- @fonte tu_iva 73 2
Simplified invoices cannot be used for a) art. 39 intra-EU supplies and b) art.
72 c. 7 a) operations. -/
def esclusaDaSemplificata (e : Option EsclusaSemplificata) : Bool := e.isSome

/-- @fonte tu_iva 73 3
A non-regulatory ministerial decree may raise the limit «fino a quattrocento
euro», or remove it for specific sectors or taxpayers where compliance with
art. 27 c. 4 and art. 72 c. 2 is particularly hard. Returns the applicable limit
(`none` = no limit). -/
def limiteSemplificata (limiteDecreto : Option Euro) (settoreSenzaLimite : Bool) : Option Euro :=
  if settoreSenzaLimite then none
  else some (match limiteDecreto with
    | some l => max 10000 (min l 40000)
    | none => 10000)

/-- @fonte tu_iva 73 1
Invoices up to «cento euro» in total (or the decreed limit) and art. 92
corrective invoices may be simplified, with at least a)–h): date, number,
supplier data and VAT number, customer data (or just tax code/VAT number),
description, total and embedded tax (or data to compute it), and for art. 92
invoices the reference to the corrected invoice. -/
def semplificataAmmessa (totale : Euro) (rettificativaArt92 : Bool) (limite : Option Euro)
    (esclusa : Option EsclusaSemplificata) : Bool :=
  !esclusaDaSemplificata esclusa &&
    (rettificativaArt92 || match limite with
      | some l => totale ≤ l
      | none => true)

/-- Tax embedded in a gross amount, as shown on a simplified invoice. -/
def impostaIncorporata (lordo : Euro) (aliquotaPct : Int) : Euro :=
  lordo - lordo * 100 / (100 + aliquotaPct)

theorem semplificata_ex : semplificataAmmessa 10000 false (some 10000) none = true ∧
    semplificataAmmessa 10001 false (some 10000) none = false ∧ impostaIncorporata 12200 22 = 2200 := by
  decide

/-! ## Art. 74 — Fatture alle pubbliche amministrazioni -/

/-- @fonte tu_iva 74 1
From the entry into force of the c. 5 decree, invoices to public
administrations (art. 1 c. 2 l. 196/2009) and autonomous administrations are
issued, transmitted, kept and archived exclusively electronically (d.lgs.
52/2004 and the CAD). -/
def fatturaPAElettronicaObbligatoria (versoPA : Bool) (giorno decorrenzaDecreto : Giorno) : Bool :=
  versoPA && giorno ≥ decorrenzaDecreto

/-- @fonte tu_iva 74 2
Three months after the decree, PAs cannot accept paper invoices nor pay, even
partly, until the electronic invoice is sent. `mesi` = months since the decree. -/
def pagamentoPAAmmesso (mesiDalDecreto : Nat) (fatturaElettronicaInviata : Bool) : Bool :=
  mesiDalDecreto < 3 || fatturaElettronicaInviata

/-- @fonte tu_iva 74 3
E-invoices are transmitted through the Sistema di interscambio, run by the
Ministry of Economy (also through its companies). -/
def canaleTrasmissionePA : String := "Sistema di interscambio"

/-!
@nonnormativo tu_iva 74 4 pure delegation to a ministerial decree naming the manager of the Sistema di interscambio and its tasks
@nonnormativo tu_iva 74 5 pure delegation to a ministerial decree of technical rules, guidelines, derogations, support measures and start dates for e-invoicing to PAs
@nonnormativo tu_iva 74 6 pure delegation to a ministerial decree of the start date for local administrations
-/

/-! ## Art. 75 — CIG e CUP -/

/-- Codes on a PA e-invoice. -/
structure CodiciFatturaPA where
  /-- the operation is excluded from the CIG (ANAC det. 4/2011, table 1 d.l. 66/2014) -/
  esclusaCIG : Bool
  cig : Bool
  /-- public works, extraordinary maintenance, EU-funded works, art. 11 l. 3/2003 cases -/
  richiedeCUP : Bool
  cup : Bool

/-- @fonte tu_iva 75 1
E-invoices to PAs show a) the CIG (save the listed exclusions) and b) the CUP for
public works, extraordinary maintenance, EU-funded works and art. 11 l. 3/2003
cases. -/
def codiciPresenti (c : CodiciFatturaPA) : Bool :=
  (c.esclusaCIG || c.cig) && (!c.richiedeCUP || c.cup)

/-- @fonte tu_iva 75 2
The contracting authority puts the codes in the contracts within the
traceability clause of art. 3 c. 8 l. 136/2010, with explicit reference to the
parties' obligations under this article. -/
def clausolaContratto (codiciNelContratto riferimentoObblighi : Bool) : Bool :=
  codiciNelContratto && riferimentoObblighi

/-- @fonte tu_iva 75 3
PAs cannot pay e-invoices lacking the required CIG and CUP. -/
def pagamentoConCodici (c : CodiciFatturaPA) : Bool := codiciPresenti c

end LeanLeggi.Codice.Iva
