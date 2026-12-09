import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 283–290
VAT assessment: rectification, OSS/IOSS assessment, inductive assessment,
notices, payment and recharge, joint liability, customs, EU cooperation.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 283 — Rettifica IVA -/

/-- @fonte tu_adempimenti 283 1
Rectification when the return shows less tax than due, or a deductible or
refundable excess greater than due. -/
def rettificaIva (impostaDichiarata impostaDovuta eccedenzaDichiarata eccedenzaSpettante : Euro) : Bool :=
  impostaDichiarata < impostaDovuta || eccedenzaDichiarata > eccedenzaSpettante

/-- Sources of evidence for VAT rectification. -/
inductive FonteIva
  | contenutoDichiarazione | liquidazioniPeriodiche | registriEScritture
  | presunzioniGPC (grave preciso concordante : Bool)
  | provaCertaDirettaArt159 | elenchiAltriContribuenti
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 283 2
@fonte tu_adempimenti 283 3
Infidelity not apparent from the return or periodic liquidations must be
established by comparing the return with the registers (artt. 86–88 TU IVA)
and checking records; omissions may be inferred also from grave, precise and
concordant presumptions. Without inspecting the accounts only when higher
taxable operations or wrong deductions result «in modo certo e diretto, e
non in via presuntiva» from the listed documents. -/
def fonteAmmessaIva (ispezioneContabilita : Bool) : FonteIva → Bool
  | .presunzioniGPC g p c => ispezioneContabilita && g && p && c
  | .registriEScritture => ispezioneContabilita
  | _ => true

/-- @fonte tu_adempimenti 283 4
Partial VAT assessment on the same sources as art. 259 (unreported
consideration or tax, undue deductions, unpaid tax), except art. 276
cases. -/
def parzialeIvaAmmesso (fonteQualificata casoArt276 elementi : Bool) : Bool :=
  fonteQualificata && !casoArt276 && elementi

/-- @fonte tu_adempimenti 283 5
@fonte tu_adempimenti 283 6
Partial notices may be notified by registered mail (date of the receipt
signed by the addressee, family member or house employee); they are annulled
by the issuing office if shown unfounded. -/
def residuoParzialeIva (accertato infondato : Euro) : Euro := max 0 (accertato - infondato)

/-! ## Art. 284 — OSS/MOSS -/

/-- @fonte tu_adempimenti 284 1
Rectification by notice of quarterly special-scheme returns filed in the
identification State for telecom, broadcasting and electronic services in
Italy, on reg. 967/2012 art. 63-quater information, cooperation and art. 159
powers. -/
def rettificaOSS (impostaDichiarata impostaDovuta : Euro) : Bool := impostaDichiarata < impostaDovuta

/-- @fonte tu_adempimenti 284 2
For an omitted quarterly return, a reminder to comply within thirty days;
then an art. 285 notice determines the tax. -/
def accertamentoOmessaOSS (sollecito oggi : Data) (adempiuto : Bool) : Bool :=
  !adempiuto && Data.lt (sollecito.addGiorni 30) oggi

/-- @fonte tu_adempimenti 284 3
@fonte tu_adempimenti 284 4
The notice, issued within the art. 293 terms, is an enforcement title; if
the subject has no income or assets in Italy, collection may be requested
abroad (dir. 2010/24). -/
def titoloEsecutivoOSS (emissione termineArt293 : Data) : Bool := Data.le emissione termineArt293

/-! ## Art. 285 — Accertamento induttivo IVA -/

/-- Grounds for inductive VAT assessment. -/
structure FattiInduttivoIva where
  dichiarazioneOmessa : Bool
  /-- return lacking the art. 8 DPR 322/1998 distinctions, not regularised in the following month -/
  dichiarazioneIncompletaNonRegolarizzata : Bool
  registriNonTenutiOSottratti : Bool          -- 1)
  fattureNonEmesseOSottratteParteRilevante : Bool  -- 2)
  irregolaritaGraviNumeroseRipetute : Bool    -- 3)

/-- @fonte tu_adempimenti 285 1
@fonte tu_adempimenti 285 2
Inductive assessment without inspecting accounts for omitted returns, for
returns lacking the required distinctions not regularised within the
following month, and (derogating art. 283) when 1) registers not kept or
withheld, 2) invoices not issued or withheld for a relevant part, 3)
irregularities making the accounts unreliable. Only payments made and
deductible tax from periodic liquidations are credited. -/
def induttivoIva (f : FattiInduttivoIva) : Bool :=
  f.dichiarazioneOmessa || f.dichiarazioneIncompletaNonRegolarizzata || f.registriNonTenutiOSottratti ||
  f.fattureNonEmesseOSottratteParteRilevante || f.irregolaritaGraviNumeroseRipetute

def impostaInduttiva (imponibile : Euro) (aliquotaPct : Int) (versamenti detraibiliDaLiquidazioni : Euro) : Euro :=
  max 0 (pct imponibile aliquotaPct 100 - versamenti - detraibiliDaLiquidazioni)

/-- @fonte tu_adempimenti 285 3
If collection is in danger, inductive assessment for the part of the year
already elapsed, without waiting for the annual return. -/
def induttivoAnticipato (pericolo : Bool) (oggi : Data) : Option (Data × Data) :=
  if pericolo then some (⟨oggi.anno, 1, 1⟩, oggi) else none

/-! ## Art. 286 — Avvisi -/

/-- Notice contents. -/
structure AvvisoIva where
  notificatoDaMesso : Bool
  erroriEProveIndicati : Bool          -- c. 2 for rectification
  fattiCertiPresunzioni : Bool         -- c. 2 for presumptions
  imponibileAliquoteDetrazioniRagioni : Bool  -- c. 3 for inductive
  ragioniPericolo : Bool               -- c. 4
  motivazioneEAllegati : Bool          -- c. 5

/-- Kind of VAT assessment: a rectification (art. 283 cc. 1–3), a partial
assessment (art. 283 c. 4, itself a rectification), an inductive assessment
(art. 285 cc. 1–2) or an early inductive one for danger to collection (art.
285 c. 3). -/
inductive TipoAccIva
  | rettifica (presuntiva : Bool)
  | parziale (presuntiva : Bool)
  | induttivo
  | induttivoAnticipato
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 286 1
@fonte tu_adempimenti 286 2
@fonte tu_adempimenti 286 3
@fonte tu_adempimenti 286 4
@fonte tu_adempimenti 286 5
Notices are reasoned and notified as for income tax by special or
municipal messengers. On pain of annulment: for rectification, the errors
and evidence (and the certain facts behind presumptions); for inductive
assessment, taxable amount, rates, deductions and reasons; in the cases of
art. 283 c. 4 and 285 c. 3, the reasons of danger; always facts and law,
with referenced acts attached. The c. 4 reasons of danger are required
«inoltre», i.e. on top of the c. 2 contents (partial assessment, a kind of
rectification) or the c. 3 contents (early inductive assessment). -/
def avvisoIvaAnnullabile (t : TipoAccIva) (a : AvvisoIva) : Bool :=
  let contenutiRettifica (p : Bool) := a.erroriEProveIndicati && (!p || a.fattiCertiPresunzioni)
  let specifico := match t with
    | .rettifica p => contenutiRettifica p
    | .parziale p => contenutiRettifica p && a.ragioniPericolo
    | .induttivo => a.imponibileAliquoteDetrazioniRagioni
    | .induttivoAnticipato => a.imponibileAliquoteDetrazioniRagioni && a.ragioniPericolo
  !(a.notificatoDaMesso && specifico && a.motivazioneEAllegati)

/-- @fonte tu_adempimenti 286 6
Measures under artt. 117, 118 and 120 TU IVA may also be notified
electronically. -/
def notificaElettronicaAmmessa (articoloTUIVA : Nat) : Bool := [117, 118, 120].contains articoloTUIVA

/-! ## Art. 287 — Pagamento -/

/-- @fonte tu_adempimenti 287 1
Assessed VAT is paid within sixty days of notification. -/
def terminePagamentoIva (notifica : Data) : Data := notifica.addGiorni 60

/-- @fonte tu_adempimenti 287 2
Unpaid VAT from the annual return (and from correction of errors) is
entered on the roll definitively with interest and the art. 38 penalty,
after an invitation to pay within sixty days of receipt. -/
def iscrizioneRuoloIva (ricevimentoInvito oggi : Data) (pagato : Bool) : Bool :=
  !pagato && Data.lt (ricevimentoInvito.addGiorni 60) oggi

/-- @fonte tu_adempimenti 287 3
Recharge to customers only after paying tax, penalties and interest; the
customer may deduct at the latest in the return for the second year after
paying the recharged tax, under the conditions of the original operation. -/
def rivalsaAmmessa (pagatoTuttoImpostaSanzioniInteressi : Bool) : Bool := pagatoTuttoImpostaSanzioniInteressi

def ultimoAnnoDetrazioneRivalsa (annoPagamentoRivalsa : Int) : Int := annoPagamentoRivalsa + 2

/-! ## Art. 288 — Solidarietà -/

/-- @fonte tu_adempimenti 288 2
@fonte tu_adempimenti 288 3
For goods listed by MEF decree (c. 1), a VAT-registered buyer is jointly
liable for the seller's unpaid VAT on sales below normal value, unless it
documents that the lower price is due to objective facts or legal rules
and is unconnected with the non-payment. -/
def solidaleSottovalore (beneInDM soggettoIva : Bool) (prezzo valoreNormale : Euro)
    (impostaNonVersata provaGiustificazione : Bool) : Bool :=
  beneInDM && soggettoIva && prezzo < valoreNormale && impostaNonVersata && !provaGiustificazione

/-- @fonte tu_adempimenti 288 4
For real estate with a stated price different from the actual one, the
buyer (even a consumer) is jointly liable for the VAT on the difference and
the penalty; a consumer may regularise by paying the higher tax within
sixty days of the deed and filing proof within the same term. Returns
(tax on the difference, regularisation deadline). -/
def solidaleImmobile (effettivo indicato : Euro) (aliquotaPct : Int) (stipula : Data) : Euro × Data :=
  (pct (max 0 (effettivo - indicato)) aliquotaPct 100, stipula.addGiorni 60)

/-! ## Artt. 289–290 -/

/-- @fonte tu_adempimenti 289 1
@fonte tu_adempimenti 289 2
Customs offices check art. 32 c. 9 TU sanzioni violations and report to the
Agenzia (quality/quantity disputes under D.Lgs. 141/2024); they cooperate
on VAT of businesses whose warehouses they supervise. -/
def competenzaControversieQualita : String := "D.Lgs. 26 settembre 2024, n. 141"

def cooperazioneDogane (depositoVigilato : Bool) : Bool := depositoVigilato

/-- @fonte tu_adempimenti 290 1
@fonte tu_adempimenti 290 2
@fonte tu_adempimenti 290 3
Exchange with EU authorities of VAT information; presence of foreign
officials may be authorised; information is collected within VAT
assessment limits; on request, accesses and inspections (art. 161) may be
carried out, also with foreign officials, on condition of reciprocity. -/
def ispezioneSuRichiestaUE (richiestaStatoMembro reciprocita : Bool) : Bool :=
  richiestaStatoMembro && reciprocita

/-!
@nonnormativo tu_adempimenti 288 1 delegation to a MEF decree identifying the goods for cc. 2-3
-/

end LeanLeggi.Codice.Adempimenti.ParteB
