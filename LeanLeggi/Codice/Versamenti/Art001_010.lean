import LeanLeggi.Codice.Versamenti.VocabolarioA
/-!
# TU versamenti e riscossione (D.Lgs. 33/2025), artt. 1–10
Versamenti diretti, sostituto e responsabile, versamento unitario e
compensazione (F24), termini, delega, pagamenti rateali.

Non-normative commi in this file:

@nonnormativo tu_versamenti 3 4 pure delegation to joint provvedimenti AE/INPS/INAIL on start date and implementation of cc. 2-3 and art. 5 c. 4
@nonnormativo tu_versamenti 4 3 pure delegation of implementing rules (provvedimento AE for taxes, DM for contributions)
@nonnormativo tu_versamenti 9 9 generic renvoi: bank rules apply «in quanto compatibili» to the agente della riscossione
@nonnormativo tu_versamenti 10 2 the interest rate is fixed by a DM under l. 244/2007 art. 1 c. 150 (taken as parameter in 10 1)
-/
namespace LeanLeggi.Codice.Versamenti
open LeanLeggi.Codice

/-! ## Art. 1 — Soggetti tenuti ai versamenti -/

/-- How a tax is collected. -/
inductive ModoRiscossione
  | versamentoDiretto (chi : Obbligato)
  | ritenutaDiretta
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 1 1
«Le imposte sono riscosse mediante: a) versamenti diretti del contribuente,
del sostituto d'imposta e del responsabile d'imposta; b) ritenuta diretta.»
The two modes are exhaustive: every `ModoRiscossione` is one of them. -/
def modiRiscossione : List ModoRiscossione :=
  [.versamentoDiretto .contribuente, .versamentoDiretto .sostituto,
   .versamentoDiretto .responsabile, .ritenutaDiretta]

/-! ## Art. 2 — Sostituto e responsabile d'imposta -/

/-- @fonte tu_versamenti 2 1
«Chi … e' obbligato al pagamento di imposte in luogo di altri … anche a titolo
di acconto, deve esercitare la rivalsa se non e' diversamente stabilito in
modo espresso.» Substitute: recourse is an obligation unless excluded. -/
def rivalsaObbligatoriaSostituto (esclusaEspressamente : Bool) : Bool := !esclusaEspressamente

/-- @fonte tu_versamenti 2 2
«Il sostituito ha facolta' di intervenire nel procedimento di accertamento
dell'imposta.» -/
def puoIntervenireAccertamento (contribuente sostituito : Bool) : Bool := contribuente || sostituito

/-- @fonte tu_versamenti 2 3
Responsabile d'imposta: obliged «insieme con altri, per fatti o situazioni
esclusivamente riferibili a questi», has a right (not a duty) of recourse,
for the whole amount paid. Returns the amount recoverable. -/
def rivalsaResponsabile (pagato : Euro) (fattiEsclusivamenteAltrui : Bool) : Euro :=
  if fattiEsclusivamenteAltrui then pagato else 0

/-! ## Art. 3 — Oggetto (versamento unitario e compensazione) -/

/-- A credit to be used in offset. -/
structure CreditoCompensabile where
  voce : VoceF24
  importo : Euro
  /-- IVA, income taxes and surcharges, substitutes, IRAP: the kinds that the
  5,000-euro rule of c. 1 third period covers -/
  soggettoSoglia5000 : Bool
  /-- day the return or claim from which the credit arises was filed -/
  presentazioneDichiarazione : Giorno
  /-- day the next return is filed (end of the offset window, c. 1 second period) -/
  presentazioneDichiarazioneSuccessiva : Giorno

/-- @fonte tu_versamenti 3 1
Offset window. Offsets must be made «entro la data di presentazione della
dichiarazione successiva»; for IVA/income-tax/substitute/IRAP credits
«per importi superiori a 5.000 euro annui» only «a partire dal decimo giorno
successivo a quello di presentazione della dichiarazione o dell'istanza».
`usatoNellAnno` = amount of the same kind of credit already offset in the
year (the 5,000 threshold is annual). Returns the part of `richiesto` that can
be offset on day `oggi`. -/
def compensabileOggi (c : CreditoCompensabile) (usatoNellAnno richiesto : Euro) (oggi : Giorno) : Euro :=
  if oggi > c.presentazioneDichiarazioneSuccessiva then 0
  else
    let disponibile := min richiesto c.importo
    if !c.soggettoSoglia5000 || oggi ≥ c.presentazioneDichiarazione + 10 then disponibile
    else max 0 (min disponibile (euro 5000 - usatoNellAnno))

/-- Who holds an INPS contribution credit (c. 2 a–c). -/
inductive TitolareCreditoInps
  /-- a) non-agricultural employer: `scadenzaUniemens` = deadline of the
  monthly electronic filing; `presentazioneTardiva` = actual filing day if late;
  `notificaRettificaPassiva` = day a correction notice was served, if any -/
  | datoreNonAgricolo (scadenzaUniemens : Giorno) (presentazioneTardiva : Option Giorno)
      (notificaRettificaPassiva : Option Giorno)
  /-- b) agricultural employer: deadline of the payment for the declaration -/
  | datoreAgricolo (scadenzaVersamento : Giorno)
  /-- c) artisans, traders, gestione separata professionals: return filing day -/
  | autonomo (presentazioneDichiarazione : Giorno)
  /-- committente for fees subject to gestione separata: excluded -/
  | committenteGestioneSeparata

/-- @fonte tu_versamenti 3 2
First day from which INPS contribution credits «di qualsiasi importo» may be
offset: a) 15th day after the monthly filing deadline, or after the late
filing, or from notice of the correction; b) from the payment deadline;
c) 10th day after the return; committenti for gestione separata fees are
excluded («Sono escluse dalle compensazioni»). `none` = no offset.
«Resta impregiudicata la verifica sulla correttezza sostanziale del credito».
@parziale for a) the text lists three alternatives joined by «ovvero»; this takes the correction notice when present, else the (late) filing -/
def decorrenzaCompensazioneInps : TitolareCreditoInps → Option Giorno
  | .datoreNonAgricolo _ _ (some n) => some n
  | .datoreNonAgricolo s none none => some (s + 15)
  | .datoreNonAgricolo _ (some t) none => some (t + 15)
  | .datoreAgricolo s => some s
  | .autonomo p => some (p + 10)
  | .committenteGestioneSeparata => none

/-- @fonte tu_versamenti 3 3
INAIL premium credits «di qualsiasi importo» may be offset «a condizione che
il credito certo, liquido ed esigibile sia registrato negli archivi» INAIL. -/
def compensabileInail (certoLiquidoEsigibile registratoArchiviInail : Bool) : Bool :=
  certoLiquidoEsigibile && registratoArchiviInail

/-- @fonte tu_versamenti 3 5
Unified payment and offset cover the debts and credits a)–o): every
`VoceF24` (letter l) = other revenues named by DM, an input). The list is
the whole inductive `VoceF24`. -/
def vociVersamentoUnitario : List VoceF24 :=
  [.a_impostRedditiAddizionaliRitenute, .b_iva, .c_sostitutive, .d_irapAddizionaleRegionale,
   .e_tributiMinoriTitoloV, .f_contributiGestioni, .g_contributiDatoriCommittenti,
   .h_premiInail, .i_interessiRateali, .l_altreEntrateDM, .m_incrementoAddizionaleComunaleInps,
   .n_concessioniGovernative, .o_tasseScolastiche]

/-- @fonte tu_versamenti 3 10
«il limite massimo dei crediti di imposta e dei contributi compensabili …
ovvero rimborsabili ai soggetti intestatari di conto fiscale, e' fissato in 2
milioni di euro per ciascun anno solare» (from 1 January 2022). -/
def limiteAnnuoCompensazione : Euro := euro 2000000

/-- @fonte tu_versamenti 3 6
«Qualora il credito di imposta utilizzato in compensazione risulti superiore
all'importo previsto dalle disposizioni che fissano il limite massimo … il
modello F24 e' scartato.» `limite` defaults to the c. 10 limit; the
year's previous offsets count towards it.
@parziale progressive application and notice of rejection are left to provvedimenti -/
def f24ScartatoPerLimite (usatoNellAnno inQuestoF24 : Euro) (limite : Euro := limiteAnnuoCompensazione) : Bool :=
  usatoNellAnno + inQuestoF24 > limite

/-- Facts on VAT-number measures for cc. 7–9. -/
structure StatoPartitaIva where
  /-- day of notice of the cessation measure (TU IVA art. 68 cc. 19–20), if any -/
  notificaCessazione : Option Giorno := none
  /-- the VAT number is still ceased -/
  ancoraCessata : Bool := false
  /-- day of notice of exclusion from the VIES database (TU IVA art. 68 c. 19) -/
  notificaEsclusioneVies : Option Giorno := none
  /-- the irregularities behind the exclusion have been removed -/
  irregolaritaRimosse : Bool := false

/-- @fonte tu_versamenti 3 7
After notice of cessation of the VAT number, offset of any credit is barred,
«a prescindere dalla tipologia e dall'importo dei crediti», from the notice
date and while the number «risulti cessata». -/
def compensazioneEsclusaCessazione (s : StatoPartitaIva) (oggi : Giorno) : Bool :=
  match s.notificaCessazione with
  | some n => oggi ≥ n && s.ancoraCessata
  | none => false

/-- @fonte tu_versamenti 3 8
After notice of exclusion from the VIES database, offset of VAT credits is
barred from the notice date «fino a quando non siano rimosse le
irregolarita'». -/
def compensazioneIvaEsclusaVies (s : StatoPartitaIva) (oggi : Giorno) : Bool :=
  match s.notificaEsclusioneVies with
  | some n => oggi ≥ n && !s.irregolaritaRimosse
  | none => false

/-- @fonte tu_versamenti 3 9
«Nel caso di utilizzo in compensazione di crediti in violazione di quanto
previsto dai commi 7 e 8, il modello F24 e' scartato», with a receipt to the
sender. -/
def f24ScartatoPerPartitaIva (s : StatoPartitaIva) (oggi : Giorno) (usaCrediti usaCreditiIva : Bool) : Bool :=
  (usaCrediti && compensazioneEsclusaCessazione s oggi) ||
  (usaCreditiIva && compensazioneIvaEsclusaVies s oggi)

/-! ## Art. 4 — «F24 enti pubblici» -/

/-- @fonte tu_versamenti 4 1
Public bodies of l. 720/1984 tables A and B and central administrations (DM 5
Oct 2007 art. 7) that already use «F24 enti pubblici» for IRAP and IRPEF
withholdings use it «per il pagamento di tutti i tributi erariali e dei
contributi e premi». -/
def usaF24EntiPubblici (enteTabelleAB_o_amministrazioneCentrale giaUsaF24EPperIrapRitenute : Bool) : Bool :=
  enteTabelleAB_o_amministrazioneCentrale && giaUsaF24EPperIrapRitenute

/-- Kind of sum, for the unchanged deadlines of art. 4 c. 2 and art. 8 c. 3. -/
inductive TipoScadenza
  | ordinaria
  /-- saldo or acconto under the annual returns: own deadline kept -/
  | saldoAccontoDichiarazione
  /-- December IVA acconto, TU IVA art. 111 c. 1: own deadline kept -/
  | accontoIvaDicembre
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 4 2
F24 EP sums are paid «entro il giorno 16 del mese di scadenza», moved to the
next working day if Saturday or holiday (see `tempestivo`); saldo/acconto from
the annual returns and the December IVA acconto keep their own deadlines.
`none` = deadline set elsewhere. -/
def scadenzaF24EP (t : TipoScadenza) (anno mese : Nat) : Option Data :=
  if t == .ordinaria then some (giorno16 anno mese) else none

/-! ## Art. 5 — Modalità dei versamenti unitari -/

/-- @fonte tu_versamenti 5 1
Persons under DPR 322/1998 art. 3 cc. 2 and 2-bis «hanno facolta'» to make
unified payments electronically, directly or through the art. 3 intermediaries. -/
def facoltaTelematica (soggettoArt3c2_2bisDpr322 : Bool) : Bool := soggettoArt3c2_2bisDpr322

/-- Channel used to pay an F24. -/
inductive Canale
  | serviziTelematiciAgenzia   -- F24 web / online of the Agenzia
  | homeBankingIntermediario   -- electronic, through a bank or Poste
  | cartaceo
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 5 2
From 1 July 2024, when an F24 contains any offset, it is paid «esclusivamente
mediante i servizi telematici messi a disposizione dall'Agenzia delle entrate». -/
def canaleAmmessoConCompensazione (conCompensazione : Bool) (c : Canale) : Bool :=
  !conCompensazione || c == .serviziTelematiciAgenzia

/-- @fonte tu_versamenti 5 3
VAT-number holders must pay taxes, contributions and premiums of art. 3 c. 5
and art. 18 revenues by electronic means (also through intermediaries). -/
def canaleAmmessoPartitaIva (titolarePartitaIva : Bool) (c : Canale) : Bool :=
  !titolarePartitaIva || c != .cartaceo

/-- @fonte tu_versamenti 5 4
Offsetting annual/infra-annual IVA credits, income-tax and surcharge,
substitute, IRAP credits, substitute-withholder credits, quadro RU credits and
INPS/INAIL credits requires «esclusivamente i servizi telematici» of the
Agenzia (whatever the amount). -/
def canaleAmmessoCreditiQualificati (compensaCreditiElencati : Bool) (c : Canale) : Bool :=
  !compensaCreditiElencati || c == .serviziTelematiciAgenzia

/-- Outcome of the risk check on an F24 with offsets. -/
inductive EsitoControllo
  | nonSospesa
  | sospesa (presentazione : Giorno) (esito : Option Bool)  -- esito: some true = credit correctly used
  deriving Repr

/-- @fonte tu_versamenti 5 5
The Agenzia may suspend for up to 30 days F24s with risky offsets. If the
credit is found correctly used, «ovvero decorsi trenta giorni dalla data di
presentazione», the F24 is executed and treated as made on its own date;
otherwise it is not executed and payments and offsets «si considerano non
effettuati». Returns `some true` (executed), `some false` (not executed),
`none` (still pending on day `oggi`). -/
def esecuzioneDelega (e : EsitoControllo) (oggi : Giorno) : Option Bool :=
  match e with
  | .nonSospesa => some true
  | .sospesa _ (some ok) => some ok
  | .sospesa p none => if oggi ≥ p + 30 then some true else none

/-- @fonte tu_versamenti 5 6
If credits turn out not usable, the Agenzia notifies the non-execution within
the c. 5 term (30 days); the taxpayer may send clarifications «entro i trenta
giorni successivi al ricevimento». Returns whether clarifications are timely. -/
def chiarimentiTempestivi (ricevimentoComunicazione invioChiarimenti : Giorno) : Bool :=
  invioChiarimenti ≤ ricevimentoComunicazione + 30

/-- Facts for the art. 5 c. 7 bar. -/
structure DebitiIscritti where
  /-- overdue amounts on rolls/charges for imposte erariali and acts of the
  Agenzia, with no suspension in force -/
  scadutiNonSospesi : Euro
  /-- of which: under instalment plans not forfeited -/
  inRateazioneNonDecaduta : Euro

/-- @fonte tu_versamenti 5 7
Offset under art. 3 is barred if overdue, unsuspended rolls for imposte
erariali (and Agenzia acts, incl. recovery acts of TU adempimenti artt. 161
c. 7 and 247) exceed 50,000 euro in total, except for credits f), g), h) of
art. 3 c. 5; sums under non-forfeited instalment plans do not count.
Otherwise art. 6 applies. Returns whether the credit kind may be offset. -/
def compensazioneAmmessaArt5c7 (d : DebitiIscritti) (v : VoceF24) : Bool :=
  let rilevante := d.scadutiNonSospesi - d.inRateazioneNonDecaduta
  rilevante ≤ euro 50000 ||
    v == .f_contributiGestioni || v == .g_contributiDatoriCommittenti || v == .h_premiInail

/-- @fonte tu_versamenti 5 8
Offsetting IVA, income-tax/surcharge, withholding, substitute or IRAP credits
«per importi superiori a 5.000 euro annui» requires the visto di conformita'
(TU adempimenti art. 81 c. 1 a)) on the return, or alternatively the
signature of the statutory auditor (c.c. 2409-bis). Use without it, or with a
visto by an unqualified person, leads to recovery of the credits used plus
interest and penalties. Returns the amount to recover.
@parziale interest and penalties are computed elsewhere (TU sanzioni) -/
def recuperoSenzaVisto (creditoUsatoAnno : Euro) (vistoOSottoscrizione apposto_da_abilitato : Bool) : Euro :=
  if creditoUsatoAnno > euro 5000 && !(vistoOSottoscrizione && apposto_da_abilitato) then creditoUsatoAnno
  else 0

/-! ## Art. 6 — Preclusione all'autocompensazione -/

/-- @fonte tu_versamenti 6 1
Offset of credits for imposte erariali «e' vietata fino a concorrenza
dell'importo dei debiti, di ammontare superiore a 1.500 euro, iscritti a
ruolo per imposte erariali … per i quali e' scaduto il termine di pagamento».
Paying the roll itself by offset is allowed; any excess is refunded.
Returns the maximum credit that may be offset freely. -/
def creditoLiberamenteCompensabile (credito debitoScadutoRuolo : Euro) : Euro :=
  if debitoScadutoRuolo > euro 1500 then max 0 (credito - debitoScadutoRuolo) else credito

theorem art6_esempio : creditoLiberamenteCompensabile (euro 5000) (euro 2000) = euro 3000 := by decide
theorem art6_sotto_soglia : creditoLiberamenteCompensabile (euro 5000) (euro 1500) = euro 5000 := by decide

/-! ## Art. 7 — Ritenute e compensazioni in appalti -/

/-- Facts for the art. 7 regime. -/
structure Appalto where
  /-- committente is a withholding agent of art. 33 c. 1 resident in Italy -/
  committenteSostitutoResidente : Bool
  /-- total annual value of works/services entrusted to the firm -/
  importoAnnuo : Euro
  /-- prevalent use of labour at the committente's premises with its capital goods -/
  prevalenteManodoperaPressoCommittente : Bool
  /-- the contractors have communicated and certified the c. 5 requirements -/
  requisitiComma5 : Bool

/-- @fonte tu_versamenti 7 1
The regime applies when a resident withholding agent entrusts works or
services «di importo complessivo annuo superiore a euro 200.000» with
prevalent labour at its premises using its capital goods. The committente
must then ask for the F24s of withholdings (artt. 33, 34; IRAP-region and
municipal surcharges), and contractors pay them with a separate F24 per
committente «senza possibilita' di compensazione». -/
def regimeAppalti (a : Appalto) : Bool :=
  a.committenteSostitutoResidente && a.importoAnnuo > euro 200000 &&
    a.prevalenteManodoperaPressoCommittente && !a.requisitiComma5

def compensazioneRitenuteAmmessa (a : Appalto) : Bool := !regimeAppalti a

/-- @fonte tu_versamenti 7 2
Within «cinque giorni lavorativi successivi alla scadenza del versamento»
(art. 8 c. 1) the contractors send the committente (and subcontractors also
the main contractor) the F24s and a list of workers with hours, pay and
withholdings. `giorniLavorativiDopo` = working days elapsed since the deadline. -/
def trasmissioneTempestiva (giorniLavorativiDopo : Nat) : Bool := giorniLavorativiDopo ≤ 5

/-- @fonte tu_versamenti 7 3
If payment is due and the documents are missing, or withholdings are
omitted or short, the committente must suspend payment «sino a concorrenza
del 20 per cento del valore complessivo dell'opera o del servizio ovvero per
un importo pari all'ammontare delle ritenute non versate», notifying the
Agenzia within 90 days; the contractor cannot enforce meanwhile.
Returns the amount to withhold from payment.
@parziale the text joins the two caps with «ovvero»; read as: 20% when documents are missing, unpaid withholdings when documents show a shortfall -/
def sospensionePagamento (valoreOpera ritenuteNonVersate : Euro) (documentiMancanti : Bool) : Euro :=
  if documentiMancanti then pct valoreOpera 20 100 else ritenuteNonVersate

/-- @fonte tu_versamenti 7 3
Full rule: the duty arises only if, on the c. 2 date, the right to fees has
accrued («sia maturato il diritto a ricevere corrispettivi») and either the
documents are missing or the documents show omitted/short withholdings; what
is suspended is «il pagamento dei corrispettivi maturati», so never more
than the accrued fees.
@parziale the «ovvero» between the two caps is read as in `sospensionePagamento` -/
def sospensioneCorrispettivi (corrispettiviMaturati valoreOpera ritenuteDovuteDaDocumenti
    ritenuteVersate : Euro) (documentiMancanti : Bool) : Euro :=
  let shortfall := max 0 (ritenuteDovuteDaDocumenti - ritenuteVersate)
  if corrispettiviMaturati ≤ 0 then 0
  else if documentiMancanti then min corrispettiviMaturati (pct valoreOpera 20 100)
  else if shortfall > 0 then min corrispettiviMaturati shortfall
  else 0

/-- «e' preclusa all'impresa appaltatrice … ogni azione esecutiva … fino a
quando non sia stato eseguito il versamento delle ritenute». -/
def azioneEsecutivaPreclusa (pagamentoSospeso ritenuteVersate : Bool) : Bool :=
  pagamentoSospeso && !ritenuteVersate

def comunicazioneSospensioneTempestiva (inizioSospensione comunicazione : Giorno) : Bool :=
  comunicazione ≤ inizioSospensione + 90

/-- @fonte tu_versamenti 7 4
If the committente fails the duties of cc. 1 and 3 it pays «una somma pari
alla sanzione irrogata all'impresa» for wrong withholding or late payment,
without offset. -/
def sommaDovutaCommittente (inadempiente : Bool) (sanzioneImpresa : Euro) : Euro :=
  if inadempiente then sanzioneImpresa else 0

/-- Requirements of art. 7 c. 5, checked on the last day of the month
before the c. 2 deadline. -/
structure RequisitiAppaltatore where
  anniAttivita : Nat
  inRegolaDichiarazioni : Bool
  /-- total payments recorded in the conto fiscale over the periods of the
  last three years' returns -/
  versamentiTriennio : Euro
  /-- revenues or fees in those returns -/
  ricaviTriennio : Euro
  /-- overdue, unsuspended rolls/charges for income taxes, IRAP, withholdings,
  contributions, net of non-forfeited instalment plans -/
  debitiScaduti : Euro

/-- @fonte tu_versamenti 7 5
The duties do not apply if the contractor certifies: a) at least three years
in business, returns in order, payments «non inferiore al 10 per cento» of
revenues; b) no rolls above 50,000 euro overdue and unsuspended (excluding
non-forfeited instalment plans). -/
def esoneroAppalti (r : RequisitiAppaltatore) : Bool :=
  r.anniAttivita ≥ 3 && r.inRegolaDichiarazioni &&
    10 * r.versamentiTriennio ≥ r.ricaviTriennio && r.debitiScaduti ≤ euro 50000

/-- @fonte tu_versamenti 7 6
The certificate is issued by the Agenzia and «ha validita' di quattro mesi
dalla data del rilascio». Months as a count from an origin. -/
def certificazioneValida (meseRilascio meseUso : Nat) : Bool :=
  meseRilascio ≤ meseUso && meseUso < meseRilascio + 4

/-- @fonte tu_versamenti 7 7
A provvedimento «possono essere disciplinate ulteriori modalita' di
trasmissione» simplifying the c. 2 check: the c. 2 data may also be sent by
the further electronic means it sets. -/
def modalitaTrasmissioneAmmessa (standard ulterioreDaProvvedimento : Bool) : Bool :=
  standard || ulterioreDaProvvedimento

/-- @fonte tu_versamenti 7 8
Contractors under c. 1 cannot offset contributions and premiums accrued
on the pay of staff directly employed on the contract, for the contract's
duration; not for those meeting c. 5. -/
def compensazioneContributiAmmessa (sottoComma1 requisitiComma5 relativiAPersonaleImpiegato : Bool) : Bool :=
  !(sottoComma1 && !requisitiComma5 && relativiAPersonaleImpiegato)

/-- @fonte tu_versamenti 7 9
Subcontractors under reverse charge (TU IVA art. 64 c. 6) keep the
infra-annual offset; if at least 80% of last year's turnover is from
subcontracts, the limit of art. 3 c. 10 (2 million euro) applies.
Returns the annual offset limit (none = the ordinary rules). -/
def limiteSubappaltatore (reverseCharge : Bool) (volumeAffari daSubappalto : Euro) : Option Euro :=
  if reverseCharge && 100 * daSubappalto ≥ 80 * volumeAffari then some limiteAnnuoCompensazione
  else none

/-! ## Art. 8 — Termini di versamento -/

/-- @fonte tu_versamenti 8 1
«Le somme di cui all'articolo 3 devono essere versate entro il giorno 16 del
mese di scadenza»; Saturday or holiday moves it to the next working day
(`tempestivo`). -/
def scadenzaUnitaria (anno mese : Nat) : Data := giorno16 anno mese

/-- @fonte tu_versamenti 8 2
INPS contributions within the minimum are paid «nei mesi di febbraio, maggio,
agosto e novembre». -/
def mesiMinimaleInps : List Nat := [2, 5, 8, 11]

/-- @fonte tu_versamenti 8 3
The deadlines of saldo/acconto from annual returns and of the December IVA
acconto (TU IVA art. 111 c. 1) «rimangono invariati». -/
def scadenzaArt8 (t : TipoScadenza) (anno mese : Nat) : Option Data :=
  if t == .ordinaria then some (scadenzaUnitaria anno mese) else none

/-- @fonte tu_versamenti 8 4
Saldo and acconto of contributions to social-security bodies are paid «entro
gli stessi termini previsti per il versamento delle somme dovute in base alla
dichiarazione dei redditi». -/
def scadenzaContributiSaldoAcconto (scadenzaDichiarazioneRedditi : Data) : Data :=
  scadenzaDichiarazioneRedditi

/-! ## Art. 9 — Versamento mediante delega -/

/-- Who may receive the irrevocable payment mandate. -/
inductive Delegato
  | bancaConvenzionata | posteItaliane | agenteRiscossioneConvenzionato | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 9 1
Payments, «al netto della compensazione», are made by «delega irrevocabile a
una banca convenzionata o a Poste italiane». Returns the cash to be paid. -/
def importoDelega (debiti crediti : Euro) : Euro := max 0 (debiti - crediti)

def delegatoAmmessoBanca (d : Delegato) : Bool := d == .bancaConvenzionata || d == .posteItaliane

/-- What the receipt must show (c. 2). -/
structure Attestazione where
  datiVersante : Bool
  data : Bool
  causaleEImporti : Bool
  impegnoAPagare : Bool
  creditiCompensati : Bool

/-- @fonte tu_versamenti 9 2
The intermediary gives a receipt showing payer, date, reason and amounts,
the undertaking to pay the recipients, and the credits offset. -/
def attestazioneConforme (a : Attestazione) : Bool :=
  a.datiVersante && a.data && a.causaleEImporti && a.impegnoAPagare && a.creditiCompensati

/-- @fonte tu_versamenti 9 3
The mandate is due «anche nell'ipotesi in cui le somme dovute risultano
totalmente compensate»; the unused credit «e' utilizzata in occasione del
primo versamento successivo». Returns (mandate required, credit carried). -/
def delegaECreditoResiduo (debiti crediti : Euro) : Bool × Euro :=
  (debiti > 0 || crediti > 0, max 0 (crediti - debiti))

theorem art9_saldo_zero : delegaECreditoResiduo 100 150 = (true, 50) := by decide

/-- @fonte tu_versamenti 9 4
The convention with the intermediaries «ha durata triennale e puo' essere
tacitamente rinnovata»; the fee reflects cost, number of forms and
operations, type of task and total volume.
@parziale fee amount set by the convention -/
def conventionVigente (anniDallaStipula : Nat) (rinnovataTacitamente : Bool) : Bool :=
  anniDallaStipula < 3 || rinnovataTacitamente

/-- @fonte tu_versamenti 9 5
For «versamenti ricorrenti, rateizzati e predeterminati» made through the
Agenzia's services, the taxpayer or intermediary may pre-authorise debits for
future deadlines on an account with a convened intermediary. -/
def addebitoPreventivoAmmesso (ricorrenteRateizzatoPredeterminato viaServiziAgenzia contoPressoConvenzionato : Bool) : Bool :=
  ricorrenteRateizzatoPredeterminato && viaServiziAgenzia && contoPressoConvenzionato

/-- @fonte tu_versamenti 9 6
The taxpayer may also pay art. 3 sums through the pagoPA platform (CAD art. 5
c. 2). @parziale terms of progressive implementation set by provvedimenti -/
def pagoPAAmmesso (sommaArt3 : Bool) : Bool := sommaArt3

/-- @fonte tu_versamenti 9 7
Unified payments may also be made by irrevocable mandate «all'agente della
riscossione convenzionato». -/
def delegatoAmmesso (d : Delegato) (agenteConvenzionato : Bool) : Bool :=
  delegatoAmmessoBanca d || (d == .agenteRiscossioneConvenzionato && agenteConvenzionato)

/-- @fonte tu_versamenti 9 8
The convention with the agente della riscossione «ha durata triennale» (no
tacit renewal mentioned, unlike c. 4). -/
def convenzioneAgenteVigente (anniDallaStipula : Nat) : Bool := anniDallaStipula < 3

/-! ## Art. 10 — Pagamenti rateali -/

/-- Articles whose sums cannot be paid in instalments (c. 1 last period). The
text excludes «43, commi 1 e 2», «45, commi da 1 a 6», «48, commi da 1 a 8»,
«51, commi da 1 a 3», «56, commi 1 e 2»: for those, the comma matters. -/
def esclusoDaRateazione (art : Nat) (comma : Nat) : Bool :=
  [33, 34, 38, 39, 40, 42, 44, 50, 53, 55, 57, 58].contains art ||
  (art == 43 && comma ≤ 2) || (art == 45 && comma ≤ 6) || (art == 48 && comma ≤ 8) ||
  (art == 51 && comma ≤ 3) || (art == 56 && comma ≤ 2)

/-- @fonte tu_versamenti 10 1
Saldo and acconto of taxes and INPS contributions (not the December IVA
acconto, nor withholdings of the listed articles) may be paid «in rate
mensili di uguale importo», plus interest from the due month; payment must
end «entro il 16 dicembre dello stesso anno». Given the amount, the number of
instalments `n` and the month of the first deadline, returns the instalment
schedule (month, capital) or `none` if not allowed (too many instalments or
excluded sum). Interest at the DM rate (c. 2) is added separately. -/
def pianoRateale (importo : Euro) (n meseScadenza : Nat) (accontoIvaDicembre escluso : Bool) :
    Option (List (Nat × Euro)) :=
  if accontoIvaDicembre || escluso || n == 0 || meseScadenza + n - 1 > 12 then none
  else
    let q := importo / n
    let r := importo - q * n
    some ((List.range n).map fun i => (meseScadenza + i, if i == 0 then q + r else q))

/-- Interest on instalment `i` (0-based) at the DM rate `tassoMensile`
(per ten-thousand, per month), «decorrenti dal mese di scadenza». -/
def interessiRata (quota : Euro) (i : Nat) (tassoMensileDiecimillesimi : Int) : Euro :=
  quota * tassoMensileDiecimillesimi * i / 10000

theorem art10_rate : pianoRateale 1000 3 6 false false = some [(6, 334), (7, 333), (8, 333)] := by decide
theorem art10_oltre_dicembre : pianoRateale 1000 8 6 false false = none := by decide

/-- @fonte tu_versamenti 10 3
The instalment option is open «anche dai soggetti non ammessi alla
compensazione» of art. 3 c. 1. -/
def rateazioneAmmessa (accontoIvaDicembre escluso _ammessoCompensazione : Bool) : Bool :=
  !accontoIvaDicembre && !escluso

theorem rateazione_indipendente_da_compensazione (a e : Bool) :
    rateazioneAmmessa a e false = rateazioneAmmessa a e true := rfl

/-- @fonte tu_versamenti 10 4
«I versamenti rateali sono effettuati entro il giorno 16 di ciascun mese.» -/
def scadenzaRata (anno mese : Nat) : Data := giorno16 anno mese

/-- @fonte tu_versamenti 10 5
The DM rate of c. 2 also applies to interest of DPR 395/1992 art. 3 cc. 8–9
(control of returns and assessment of taxes and SSN contribution). -/
def tassoInteressiDpr395 (tassoDMcomma2 : Int) : Int := tassoDMcomma2

end LeanLeggi.Codice.Versamenti
