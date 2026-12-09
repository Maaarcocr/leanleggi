import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 276–282
VAT: automated liquidation, omitted returns, OSS/IOSS controls, vehicles,
receipts, false plafond.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 276 — Liquidazione IVA -/

/-- VAT return data and corrections. -/
structure DatiIva where
  impostaDichiarata : Euro
  impostaCorretta : Euro             -- a) material/calculation errors
  eccedenzaRiportata : Euro
  eccedenzaPrecedente : Euro         -- b)
  versamentiDichiarati : Euro
  versamentiTempestivi : Euro        -- c)

/-- @fonte tu_adempimenti 276 1
@fonte tu_adempimenti 276 2 a
@fonte tu_adempimenti 276 2 b
@fonte tu_adempimenti 276 2 c
@fonte tu_adempimenti 276 5
Automated liquidation by the start of next year's filing period: correct
errors in turnover and tax (a) and in carried-forward excess (b); check
timely payments of the annual and periodic liquidations (c). The liquidated
data count as declared. Returns the tax still due. -/
def impostaDaLiquidazione (d : DatiIva) : Euro :=
  max 0 (d.impostaCorretta - d.eccedenzaPrecedente - d.versamentiTempestivi)

/-- @fonte tu_adempimenti 276 3
If collection is in danger, timely periodic payments may be checked even
before the annual return. -/
def controlloAnticipatoIva (pericolo : Bool) : Bool := pericolo

/-- @fonte tu_adempimenti 276 4
A differing result is communicated (art. 287 c. 2); clarifications within
sixty days of receipt. -/
def termineChiarimentiIva (ricevimento : Data) : Data := ricevimento.addGiorni 60

/-! ## Art. 277 — Dichiarazione omessa -/

/-- Inputs for liquidation of an omitted VAT return. -/
structure DatiOmessa where
  ivaFattureEmesse : Euro
  ivaCorrispettivi : Euro
  ivaFattureRicevute : Euro
  /-- credit from the previous return: not taken into account -/
  creditoPrecedente : Euro
  versamenti : Euro
  /-- return filed without the sections needed: deemed omitted -/
  presentataSenzaQuadri : Bool

/-- @fonte tu_adempimenti 277 1
Within the art. 293 c. 2 term the Agenzia may liquidate the tax of an
omitted return (or one lacking the needed sections) on e-invoices, receipts
and periodic data; the previous credit is ignored and only payments made are
deducted. -/
def liquidazioneOmessa (d : DatiOmessa) : Euro :=
  max 0 (d.ivaFattureEmesse + d.ivaCorrispettivi - d.ivaFattureRicevute - d.versamenti)

def consideraOmessa (presentata senzaQuadri : Bool) : Bool := !presentata || senzaQuadri

/-- Outcome after the communication. -/
inductive EsitoOmessa | pagamentoSpontaneo | iscrizioneRuolo | nuovaComunicazione | inAttesa
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 277 2
Within sixty days of the communication the taxpayer may give elements or
pay tax, interest and the art. 30 c. 1-bis penalty (no set-off); then, if
inert or the elements don't change the amount, direct definitive roll entry
(art. 93 TU versamenti, no art. 6 set-off); if the amount changes, a new
communication restarts the term. -/
def esitoOmessa (comunicazione oggi : Data) (pagato elementiForniti cambianoImporto : Bool) : EsitoOmessa :=
  if pagato then .pagamentoSpontaneo
  else if elementiForniti && cambianoImporto then .nuovaComunicazione
  else if Data.lt (comunicazione.addGiorni 60) oggi then .iscrizioneRuolo
  else .inAttesa

/-! ## Art. 278 — OSS/IOSS -/

/-- @fonte tu_adempimenti 278 1
By the tenth day after the deadlines of artt. 149 cc. 6, 10 and 151 cc. 10,
14 TU IVA, the administration checks filing and payment on the portal. -/
def termineVerificaOSS (scadenza : Data) : Data := scadenza.addGiorni 10

/-- @fonte tu_adempimenti 278 2
@fonte tu_adempimenti 278 3
A reminder is sent if the return was not transmitted, or the tax not (fully)
paid. -/
def sollecitiOSS (dichiarazioneTrasmessa : Bool) (dovuta versata : Euro) : Nat :=
  (if dichiarazioneTrasmessa then 0 else 1) + (if versata < dovuta then 1 else 0)

/-- @fonte tu_adempimenti 278 4
In the cases of artt. 149 c. 5, 150 c. 4, 151 cc. 8–9 TU IVA, a reasoned
exclusion measure is issued, appealable before the tax courts. -/
def esclusioneRegimeSpeciale (casoEsclusione : Bool) : Bool := casoEsclusione

/-! ## Art. 279 — Liquidazione regimi speciali non residenti -/

/-- @fonte tu_adempimenti 279 1
@fonte tu_adempimenti 279 2 a
@fonte tu_adempimenti 279 2 b
@fonte tu_adempimenti 279 2 c
@fonte tu_adempimenti 279 6
Automated liquidation of returns of artt. 149 and 152 TU IVA for B2C
supplies in Italy: correct calculation errors (a), errors in excesses from
corrections of earlier returns (b), check payments (c); results count as
declared. -/
def impostaRegimeSpeciale (impostaCorretta eccedenze versata : Euro) : Euro :=
  max 0 (impostaCorretta - eccedenze - versata)

/-- @fonte tu_adempimenti 279 3
@fonte tu_adempimenti 279 5
A differing result is communicated electronically or under art. 266 by 31
Dec of the second year after filing, with an order to pay within sixty days
tax, art. 38 penalty and interest; clarifications within the same term;
unpaid, the communication becomes an enforcement title. Returns
(communication deadline, payment deadline). -/
def terminiRegimeSpeciale (annoPresentazione : Int) (ricevimento : Data) : Data × Data :=
  (Data.fineAnno (annoPresentazione + 2), ricevimento.addGiorni 60)

/-- @fonte tu_adempimenti 279 4
If the non-resident has no income or assets in Italy, collection may be
requested directly from a foreign State (dir. 2010/24 or comparable
agreements) without roll entry. -/
def riscossioneEstera (senzaRedditiOBeniInItalia : Bool) : Bool := senzaRedditiOBeniInItalia

/-! ## Art. 280 — Veicoli -/

/-- Origin of a vehicle. -/
inductive OrigineVeicolo | acquistoIntraUE | statiArt50 | importazione
  deriving DecidableEq, Repr

/-- Documents required for registration. -/
inductive Documento | f24ConTelaioEIva | certificazioneDoganale
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 280 1
@fonte tu_adempimenti 280 2
@fonte tu_adempimenti 280 3
@fonte tu_adempimenti 280 4
Registration or transfer of vehicles bought intra-EU for consideration (or
from the States of art. 50 TU IVA) requires the F24 copy with chassis
number and VAT paid on the first domestic sale (exclusion conditions are
checked by the Agenzia and sent to the transport department); imported
vehicles require the customs certificate of VAT payment, referring to any
use of art. 45 c. 2. -/
def documentoImmatricolazione (o : OrigineVeicolo) (aTitoloOneroso esclusioneVerificata : Bool) :
    Option Documento :=
  match o with
  | .acquistoIntraUE | .statiArt50 =>
    if aTitoloOneroso && !esclusioneVerificata then some .f24ConTelaioEIva else none
  | .importazione => some .certificazioneDoganale

/-! ## Art. 281 -/

/-- @fonte tu_adempimenti 281 1
Violations of instrumental receipt-certification duties are ascertained by
the GdF and Agenzia offices; penalties are applied by the office of the
fiscal domicile of the person obliged to issue the document. -/
def ufficioSanzioniCorrispettivi (domicilioObbligato : String) : String := domicilioObbligato

/-- @fonte tu_adempimenti 281 2
Audit planning takes account of non-anonymous reports of violations,
including on receipts. -/
def segnalazioneUtilizzabile (anonima : Bool) : Bool := !anonima

/-! ## Art. 282 — Plafond -/

/-- @fonte tu_adempimenti 282 1
@fonte tu_adempimenti 282 2
Risk analysis on the conditions of art. 46 c. 1 a) TU IVA (habitual
exporter); on an irregular outcome the taxpayer cannot issue new
declarations of intent through the Agenzia's channels. -/
def puoEmettereLettereIntento (esitoIrregolare : Bool) : Bool := !esitoIrregolare

/-- @fonte tu_adempimenti 282 3
The SdI blocks an e-invoice carrying the protocol number of an invalidated
declaration of intent with the non-taxable title of art. 45 c. 1 d). -/
def fatturaAccettataSdI (protocolloLetteraInvalidata titoloNonImponibileArt45 : Bool) : Bool :=
  !(protocolloLetteraInvalidata && titoloNonImponibileArt45)

/-!
@nonnormativo tu_adempimenti 277 3 optional Director's measure on implementing modalities
@nonnormativo tu_adempimenti 280 5 delegation to the Director's measure of start date and exclusion criteria
-/

end LeanLeggi.Codice.Adempimenti.ParteB
