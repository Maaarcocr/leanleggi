import LeanLeggi.Codice.Iva.Art011_023
/-!
# TU IVA (D.Lgs. 10/2026), artt. 24–33: effettuazione delle operazioni,
esigibilità, base imponibile, valore normale
-/
namespace LeanLeggi.Codice.Iva
open LeanLeggi.Codice

/-! ## Art. 24 — Effettuazione delle operazioni -/

/-- Facts on the timing of a supply of goods. Days as `Giorno`. -/
structure TempiCessione where
  immobile : Bool
  stipula : Giorno
  /-- delivery or dispatch (movables) -/
  consegna : Giorno
  /-- day on which deferred transfer or constitutive effects arise, if later -/
  effettiTraslativi : Option Giorno
  /-- retention-of-title sale or binding lease-purchase (art. 5 c. 2 a), b)) -/
  art5c2ab : Bool
  /-- days in one year from delivery (calendar input) -/
  giorniAnno : Giorno := 365

/-- @fonte tu_iva 24 1
Immovables: at the deed; movables: at delivery or dispatch. Deferred effects
(not art. 5 c. 2 a), b)): when they arise, and for movables «comunque … dopo il
decorso di un anno dalla consegna». -/
def effettuazioneCessione (t : TempiCessione) : Giorno :=
  let base := if t.immobile then t.stipula else t.consegna
  match t.effettiTraslativi with
  | some e =>
      if t.art5c2ab then base
      else if t.immobile then e else min e (t.consegna + t.giorniAnno)
  | none => base

/-- The derogations of art. 24 c. 2. -/
inductive DerogaC2
  /-- a) public-authority transfers and periodic supply contracts: payment day -/
  | a_pagamento (giornoPagamento : Giorno)
  /-- b) principal → commission agent: sale by the agent -/
  | b_venditaCommissionario (giornoVendita : Giorno)
  /-- c) self-supply: withdrawal of the goods -/
  | c_prelievo (giornoPrelievo : Giorno)
  /-- d) sale-or-return: resale, or for unreturned goods the agreed term and at
  the latest one year from delivery -/
  | d_estimatorio (rivendita : Option Giorno) (termine consegna : Giorno) (giorniAnno : Giorno)
  /-- e) housing cooperatives: notarial deed -/
  | e_rogito (giornoRogito : Giorno)

/-- @fonte tu_iva 24 2
Moments of effect under a)–e), in derogation from c. 1. -/
def effettuazioneDeroga : DerogaC2 → Giorno
  | .a_pagamento g | .b_venditaCommissionario g | .c_prelievo g | .e_rogito g => g
  | .d_estimatorio r termine consegna anno =>
      let limite := min termine (consegna + anno)
      match r with
      | some g => min g limite
      | none => limite

/-- @fonte tu_iva 24 3
Services: at payment; self-supplied services (art. 10 c. 3 first period) when
rendered, or if periodic or continuous in the month after rendering. Returns
the day, or for periodic self-supply the month index. -/
def effettuazioneServizio (pagamento : Option Giorno) (autoconsumo periodico : Bool)
    (giornoResa : Giorno) (meseResa : Mese) : Option (Giorno ⊕ Mese) :=
  if autoconsumo then
    if periodico then some (.inr (meseResa + 1)) else some (.inl giornoResa)
  else pagamento.map .inl

/-- @fonte tu_iva 24 4
Earlier invoice or (partial) payment: the operation is effected, «limitatamente
all'importo fatturato o pagato», at the invoice or payment date. Returns the
list of (day, amount) tranches given the main event and the earlier ones. -/
def tranches (giornoEvento : Giorno) (totale : Euro) (anticipi : List (Giorno × Euro)) :
    List (Giorno × Euro) :=
  let prima := anticipi.filter (fun a => a.1 < giornoEvento)
  let anticipato := somma (prima.map (·.2))
  prima ++ (if totale - anticipato > 0 then [(giornoEvento, totale - anticipato)] else [])

theorem tranches_ex : tranches 100 1000 [(50, 300)] = [(50, 300), (100, 700)] := by decide

/-- Customers and goods for which art. 24 c. 5 defers chargeability to payment. -/
inductive EsigibilitaDifferita
  /-- pharmacists' supplies of table A, part IV, n. 97 medicines -/
  | farmaci
  /-- supplies to members of art. 3 c. 4 entities -/
  | sociEntiArt3c4
  /-- supplies to the State, territorial bodies and their consortia, chambers of
  commerce, universities, ASL, hospitals, scientific institutes, welfare and
  social-security bodies -/
  | entiPubbliciElencati
  /-- art. 72 c. 4 b) goods: deferred invoicing -/
  | art72c4b
  | nessuna
  deriving DecidableEq, Repr

/-- When the tax becomes chargeable. -/
inductive Esigibilita
  | alGiorno (g : Giorno)
  | alMese (m : Mese)
  deriving DecidableEq, Repr

/-- @fonte tu_iva 24 5
Tax is chargeable when the operation is effected (cc. 1–4); for the listed
cases at payment, unless the supplier opts for the ordinary rule; for art. 72
c. 4 b) goods in the month after the operation. Payment terms are in titoli
X–XII. -/
def esigibilita (e : EsigibilitaDifferita) (opzioneOrdinaria : Bool) (giornoEffettuazione : Giorno)
    (meseEffettuazione : Mese) (giornoPagamento : Giorno) : Esigibilita :=
  match e with
  | .farmaci | .sociEntiArt3c4 | .entiPubbliciElencati =>
      if opzioneOrdinaria then .alGiorno giornoEffettuazione else .alGiorno giornoPagamento
  | .art72c4b => .alMese (meseEffettuazione + 1)
  | .nessuna => .alGiorno giornoEffettuazione

/-- @fonte tu_iva 24 6
Cross-border B2B general-rule services (non-established supplier → Italian
customer, or Italian supplier → foreign taxable customer, other than artt.
18–19): effected when completed, or for periodic ones when consideration
matures; earlier payments for the amount paid; continuous services over more
than a year with no payments: at the end of each calendar year until completion.
Returns the list of effect days. -/
def effettuazioneB2BTransfrontaliera (ultimazione : Giorno) (pagamentiAnticipati : List Giorno)
    (oltreUnAnnoSenzaPagamenti : Bool) (fineAnniSolari : List Giorno) : List Giorno :=
  if oltreUnAnnoSenzaPagamenti && pagamentiAnticipati.isEmpty then
    (fineAnniSolari.filter (· < ultimazione)) ++ [ultimazione]
  else (pagamentiAnticipati.filter (· < ultimazione)) ++ [ultimazione]

/-- @fonte tu_iva 24 7
Supplies by and to the deemed-reseller platform of art. 7 are effected, and
tax chargeable, when payment is accepted (derogating cc. 1 and 4). -/
def effettuazionePiattaforma (giornoAccettazionePagamento : Giorno) : Esigibilita :=
  .alGiorno giornoAccettazionePagamento

/-! ## Art. 25 — Mercato elettrico e gas -/

/-- @fonte tu_iva 25 1
Operations on the electricity market (art. 5 c. 1 d.lgs. 79/1999) are effected
at payment, save art. 24 c. 4 (earlier invoice). -/
def effettuazioneMercatoElettrico (pagamento : Giorno) (fatturaAnticipata : Option Giorno) : Giorno :=
  match fatturaAnticipata with
  | some f => min f pagamento
  | none => pagamento

/-- An electricity-market operation, for matching. -/
structure OperazioneElettrica where
  controparte : Nat
  periodo : Nat
  puntoOfferta : Nat
  giornoFattura : Giorno
  numeroFattura : Nat
  deriving DecidableEq, Repr

/-- @fonte tu_iva 25 2
Variations (art. 92) refer to the invoice of the most recent «operazione
omologa» with the same counterparty: same period and same offer point. -/
def fatturaDiRiferimento (storico : List OperazioneElettrica) (op : OperazioneElettrica) :
    Option OperazioneElettrica :=
  let omologhe := storico.filter fun o =>
    o.controparte == op.controparte && o.periodo == op.periodo && o.puntoOfferta == op.puntoOfferta
  omologhe.foldl (fun acc o => match acc with
    | none => some o
    | some a => if o.giornoFattura ≥ a.giornoFattura then some o else some a) none

/-- @fonte tu_iva 25 3
Gas supplies in the natural gas system (art. 2 c. 1 ee) d.lgs. 164/2000) are
effected at payment, save art. 24 c. 4. -/
def effettuazioneGas (pagamento : Giorno) (fatturaAnticipata : Option Giorno) : Giorno :=
  effettuazioneMercatoElettrico pagamento fatturaAnticipata

/-! ## Art. 26 — Effettuazione delle operazioni intraunionali -/

/-- Facts on the timing of an intra-EU supply or acquisition. -/
structure TempiIntra where
  inizioTrasporto : Giorno
  consegna : Giorno
  /-- later transfer effects -/
  effettiSuccessivi : Option Giorno
  /-- sale-or-return and similar: resale/withdrawal day, agreed term, receipt -/
  estimatorio : Option (Option Giorno × Giorno × Giorno)
  /-- art. 101 c. 4 register obligations complied with -/
  adempimentiArt101c4 : Bool
  giorniAnno : Giorno := 365
  /-- invoice issued before the event -/
  fattura : Option Giorno := none

/-- @fonte tu_iva 26 1
At the start of transport; later transfer effects: when they arise and at most
one year after delivery; sale-or-return: resale or withdrawal, or the agreed
term, at most one year after receipt. The second and third periods require
compliance with art. 101 c. 4. -/
def effettuazioneIntraEvento (t : TempiIntra) : Giorno :=
  if !t.adempimentiArt101c4 then t.inizioTrasporto else
  match t.estimatorio with
  | some (riv, termine, ricevimento) =>
      let lim := min termine (ricevimento + t.giorniAnno)
      match riv with
      | some r => min r lim
      | none => lim
  | none =>
      match t.effettiSuccessivi with
      | some e => min e (t.consegna + t.giorniAnno)
      | none => t.inizioTrasporto

/-- @fonte tu_iva 26 2
An invoice issued before the c. 1 event: the operation is effected at the
invoice date «limitatamente all'importo fatturato». -/
def effettuazioneIntra (t : TempiIntra) (importoFatturato totale : Euro) : List (Giorno × Euro) :=
  let g := effettuazioneIntraEvento t
  match t.fattura with
  | some f => if f < g then [(f, importoFatturato), (g, totale - importoFatturato)].filter (·.2 > 0)
              else [(g, totale)]
  | none => [(g, totale)]

/-- @fonte tu_iva 26 3
Supplies and transfers of art. 39 cc. 1 a), 2 a), b) and acquisitions of
art. 8 cc. 2, 3 made continuously over more than a calendar month are effected
at the end of each month. -/
def effettuazioneContinuativa (piuDiUnMese : Bool) (fineMese : Giorno) (evento : Giorno) : Giorno :=
  if piuDiUnMese then fineMese else evento

/-! ## Art. 27 — Base imponibile -/

/-- @fonte tu_iva 27 1
Base: total consideration due under the contract, including costs of
performance and debts to third parties taken on by the customer, plus
supplements directly linked to the price paid by third parties. -/
def baseImponibile (corrispettivo oneriSpese debitiAccollati integrazioniTerzi : Euro) : Euro :=
  corrispettivo + oneriSpese + debitiAccollati + integrazioniTerzi

/-- The special considerations of art. 27 c. 2. -/
inductive CorrispettivoSpeciale
  /-- a) public-authority acts: the indemnity -/
  | a_indennizzo (indennizzo : Euro)
  /-- b) principal → agent: agent's sale price minus commission -/
  | b_committenteACommissionario (prezzoVendita provvigione : Euro)
  /-- b) agent → principal: agent's purchase price plus commission -/
  | b_commissionarioACommittente (prezzoAcquisto provvigione : Euro)
  /-- b) undisclosed agent rendering services: price set by agent minus commission -/
  | b_mandatarioServiziResi (prezzoFornitura provvigione : Euro)
  /-- b) undisclosed agent receiving services: purchase price plus commission -/
  | b_mandatarioServiziRicevuti (prezzoAcquisto provvigione : Euro)
  /-- c) free supplies, self-supply, assignments: purchase price, else cost -/
  | c_autoconsumoBeni (prezzoAcquisto : Option Euro) (prezzoCosto : Euro)
  /-- c) art. 10 c. 3 services and art. 24 c. 6 third period: costs incurred -/
  | c_autoconsumoServizi (spese : Euro)
  /-- d) barter (art. 30): contractual monetary value, not below the costs -/
  | d_permuta (valoreContrattuale costi : Euro)
  /-- e) goods under inward processing / temporary admission: price minus
  customs-assessed value -/
  | e_perfezionamento (corrispettivo valoreDoganale : Euro)

/-- @fonte tu_iva 27 2
The consideration for cases a)–e). -/
def corrispettivoSpeciale : CorrispettivoSpeciale → Euro
  | .a_indennizzo i => i
  | .b_committenteACommissionario p c => p - c
  | .b_commissionarioACommittente p c => p + c
  | .b_mandatarioServiziResi p c => p - c
  | .b_mandatarioServiziRicevuti p c => p + c
  | .c_autoconsumoBeni pa pc => pa.getD pc
  | .c_autoconsumoServizi s => s
  | .d_permuta v c => max v c
  | .e_perfezionamento c v => c - v

/-- Facts for the normal-value adjustments of art. 27 c. 3. -/
structure FattiValoreNormale where
  corrispettivo : Euro
  valoreNormale : Euro
  /-- supplier and customer are in a control relationship (direct or indirect,
  or under common control) -/
  gruppo : Bool
  /-- customer has limited deduction under art. 56 c. 5 (also via art. 94 option) -/
  cessionarioDetrazioneLimitata : Bool
  /-- supplier has limited deduction under art. 56 c. 5 -/
  cedenteDetrazioneLimitata : Bool
  /-- the operation is taxable (or assimilated for deduction), or exempt -/
  esente : Bool
  /-- d) employer provides vehicles or mobile phones to staff -/
  beniAiDipendenti : Bool := false

/-- @fonte tu_iva 27 3
Normal value replaces the price: a) taxable supplies at undervalue to a
group company with limited deduction; b) exempt supplies at undervalue by a
company with limited deduction to its group; c) taxable (or assimilated)
supplies at overvalue by a company with limited deduction to its group;
d) vehicles and phones to employees at undervalue. -/
def baseConValoreNormale (f : FattiValoreNormale) : Euro :=
  let sotto := f.corrispettivo < f.valoreNormale
  let sopra := f.corrispettivo > f.valoreNormale
  if (f.gruppo && !f.esente && f.cessionarioDetrazioneLimitata && sotto) ||   -- a)
     (f.gruppo && f.esente && f.cedenteDetrazioneLimitata && sotto) ||        -- b)
     (f.gruppo && !f.esente && f.cedenteDetrazioneLimitata && sopra) ||       -- c)
     (f.beniAiDipendenti && sotto)                                            -- d)
  then f.valoreNormale else f.corrispettivo

/-- @fonte tu_iva 27 4
Foreign currency: exchange rate of the day of the operation, or failing that
in the invoice, of the invoice date; failing that, the closest previous
quotation; optionally the ECB rate for all operations in the year. Rates as
euro cents per unit × 10,000. -/
def baseInEuro (importo : Int) (cambioEffettuazione cambioFattura cambioPrecedente : Option Int)
    (opzioneBCE : Option Int) : Option Euro :=
  let r := opzioneBCE <|> cambioEffettuazione <|> cambioFattura <|> cambioPrecedente
  r.map fun r => importo * r / 10000

/-- @fonte tu_iva 27 5
Supplies of goods whose purchase deduction was reduced (art. 58 or other
objective restrictions): base × deductible percentage. -/
def baseBeniDetrazioneRidotta (base : Euro) (percentualeDetraibile : Int) : Euro :=
  pct base percentualeDetraibile 100

/-- @fonte tu_iva 27 6
Multi-purpose vouchers: base = consideration paid for the voucher or, absent
information, its monetary value net of the VAT on the goods/services; pro rata
if partly used. Distribution services (art. 14 c. 4) without a specific price:
base, VAT included, = voucher value minus the amount paid for its transfer.
Rate as integer percent. -/
def baseBuonoMultiuso (corrispettivoBuono : Option Euro) (valoreMonetario : Euro)
    (aliquotaPct : Int) (usato totale : Int) : Euro :=
  let lordo := corrispettivoBuono.getD (valoreMonetario * 100 / (100 + aliquotaPct))
  lordo * usato / max totale 1

def baseDistribuzioneBuono (valoreMonetario importoTrasferimento : Euro) : Euro :=
  valoreMonetario - importoTrasferimento

/-- @fonte tu_iva 27 7
The integrative social-security contribution charged by registered
professionals («contributo integrativo») is part of the base; the IVA base
does not affect that contribution. -/
def baseConContributoIntegrativo (corrispettivo contributoIntegrativo : Euro) : Euro :=
  corrispettivo + contributoIntegrativo

/-- @fonte tu_iva 27 8
Crates and containers in wholesale fruit and vegetables are resold «verso il
corrispettivo di un prezzo identico a quello di acquisto», shown separately
on the invoice. Returns the (price, separate line required). -/
def prezzoImballaggiOrtofrutta (prezzoAcquisto : Euro) : Euro × Bool := (prezzoAcquisto, true)

/-! ## Art. 28 — Valore normale -/

/-- @fonte tu_iva 28 1
Normal value: the whole amount a customer at the same marketing stage would
pay an independent supplier in free competition at that time and place
(an observed market fact, given as input). -/
def valoreNormaleMercato (prezzoLiberaConcorrenza : Euro) : Euro := prezzoLiberaConcorrenza

/-- @fonte tu_iva 28 2
Without comparable operations: a) goods: purchase price of the goods or similar
ones, else cost; b) services: costs incurred. -/
def valoreNormaleSussidiario (beni : Bool) (prezzoAcquisto : Option Euro) (costo spese : Euro) : Euro :=
  if beni then prezzoAcquisto.getD costo else spese

def valoreNormale (prezzoComparabile : Option Euro) (beni : Bool) (prezzoAcquisto : Option Euro)
    (costo spese : Euro) : Euro :=
  prezzoComparabile.getD (valoreNormaleSussidiario beni prezzoAcquisto costo spese)

/-- @fonte tu_iva 28 3
For employee vehicles and phones (art. 27 c. 3 d)) a ministerial decree sets
the normal-value criteria: the result is an input.
@parziale the criteria are left to the decree -/
def valoreNormaleBeniDipendenti (valoreDaDecreto : Euro) : Euro := valoreDaDecreto

/-! ## Art. 29 — Esclusioni dalla base imponibile -/

/-- Components of a consideration, for art. 29. -/
structure ComponentiCorrispettivo where
  lordo : Euro
  /-- a) late-payment interest or penalties charged to the customer -/
  interessiMoratoriPenali : Euro := 0
  /-- b) normal value of goods given as discount/bonus per contract, except at a higher rate -/
  beniInSconto : Euro := 0
  /-- c) documented reimbursement of advances in the name and for account of the customer -/
  anticipazioni : Euro := 0
  /-- d) packaging with agreed refund on return -/
  imballaggiARendere : Euro := 0
  /-- e) VAT charged by rivalsa -/
  rivalsaIva : Euro := 0
  /-- c. 2: penalties charged to the supplier (not deductible) -/
  penaliACaricoCedente : Euro := 0

/-- @fonte tu_iva 29 1
Items a)–e) are excluded from the base. -/
def baseNetta (c : ComponentiCorrispettivo) : Euro :=
  c.lordo - c.interessiMoratoriPenali - c.beniInSconto - c.anticipazioni -
    c.imballaggiARendere - c.rivalsaIva

/-- @fonte tu_iva 29 2
Penalties charged to the supplier for delays or irregularities do not reduce
the base. -/
def baseDopoPenali (c : ComponentiCorrispettivo) : Euro := baseNetta c

theorem penali_irrilevanti (c : ComponentiCorrispettivo) :
    baseDopoPenali { c with penaliACaricoCedente := 0 } = baseDopoPenali c := rfl

/-- @fonte tu_iva 29 3
Charges by telephone operators, from 26 December 2004, of amounts given by
customers for aid to natural-disaster victims are outside the scope of IVA
(dates as yyyymmdd). -/
def donazioneTelefonicaFuoriCampo (dataAddebito : Nat) (aiutoCatastrofi : Bool) : Bool :=
  aiutoCatastrofi && dataAddebito ≥ 20041226

/-! ## Art. 30 — Permute e dazioni in pagamento -/

/-- @fonte tu_iva 30 1
Supplies made in exchange for other supplies, or to discharge prior
obligations, are taxed separately. Returns the taxable operations. -/
def operazioniPermuta (a b : Euro) : List Euro := [a, b]

/-- @fonte tu_iva 30 2
Not for the transfer to the processor of residues of the customer's materials
when their art. 28 value «non supera il 5 per cento del corrispettivo in denaro». -/
def residuiTassatiSeparatamente (valoreResidui corrispettivoDenaro : Euro) : Bool :=
  valoreResidui * 100 > corrispettivoDenaro * 5

theorem residui_ex : residuiTassatiSeparatamente 50 1000 = false ∧
    residuiTassatiSeparatamente 51 1000 = true := by decide

/-! ## Art. 31 — Operazioni accessorie -/

/-- @fonte tu_iva 31 1
Transport, installation, packaging and other ancillary supplies made by the
supplier or on its behalf and at its expense are not taxed separately between
the parties. -/
def accessoriaAutonoma (aCuraEspeseCedente accessoria : Bool) : Bool :=
  !(accessoria && aCuraEspeseCedente)

/-- @fonte tu_iva 31 2
If the main supply is taxable, the taxable ancillary considerations are part
of its base. -/
def baseConAccessorie (principaleImponibile : Bool) (base accessorie : Euro) : Euro :=
  if principaleImponibile then base + accessorie else base

/-! ## Art. 32 — Base degli acquisti intraunionali -/

/-- @fonte tu_iva 32 1
Base per artt. 27–29; for excise goods, plus the excise paid or chargeable
because of the acquisition. -/
def baseAcquistoIntra (baseArt27_29 accisa : Euro) (beniAccisa : Bool) : Euro :=
  baseArt27_29 + (if beniAccisa then accisa else 0)

/-- @fonte tu_iva 32 2
In the case of art. 16 c. 2 first period, the base is reduced by the amount
taxed in the destination state. -/
def baseRidottaArt16c2 (base tassatoAltroStato : Euro) : Euro := base - tassatoAltroStato

/-- @fonte tu_iva 32 3
Transfers of own goods (art. 8 c. 3 a)) and art. 39 c. 2 b) dispatches:
purchase price of the goods or similar ones, else cost, at the time. -/
def baseTrasferimentoBeniPropri (prezzoAcquisto : Option Euro) (costo : Euro) : Euro :=
  prezzoAcquisto.getD costo

/-! ## Art. 33 — Imposta all'importazione -/

/-- Facts on an import. -/
structure FattiImport where
  valoreDoganale : Euro
  /-- customs duties due, excluding IVA -/
  dirittiDoganali : Euro
  /-- forwarding costs to the EU destination shown on the transport document -/
  speseInoltro : Euro
  /-- for mass-produced software media: value of data and instructions -/
  valoreSoftware : Euro := 0
  /-- price of the last supply in Italy before clearance, if any -/
  ultimaCessionePrimaSdoganamento : Option Euro := none

/-- @fonte tu_iva 33 1
Customs value + duties (not IVA) + forwarding costs to the EU destination (+
software content for media); if supplied in Italy before clearance, the price
of the last supply. Rates from art. 34. -/
def baseImportazione (f : FattiImport) : Euro :=
  match f.ultimaCessionePrimaSdoganamento with
  | some p => p
  | none => f.valoreDoganale + f.dirittiDoganali + f.speseInoltro + f.valoreSoftware

def impostaImportazione (f : FattiImport) (aliquotaPct : Int) : Euro :=
  imposta (baseImportazione f) aliquotaPct

/-- @fonte tu_iva 33 2
Union goods re-imported after outward processing (save art. 44 c. 1 c)): tax
per art. 86(5) reg. 952/2013 (and art. 75 reg. 2015/2446), i.e. on the value of
the processing; the customs-law result is an input.
@parziale the EU customs computation is external -/
def impostaPerfezionamentoPassivo (art44c1c : Bool) (impostaSecondoArt86par5 : Euro) : Euro :=
  if art44c1c then 0 else impostaSecondoArt86par5

end LeanLeggi.Codice.Iva
