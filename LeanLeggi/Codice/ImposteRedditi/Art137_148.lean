import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), IRES: artt. 137–148
Worldwide tax group (consolidato mondiale).
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 137 — Soggetti ammessi -/
namespace A137

/-- Facts on the would-be consolidating parent. -/
structure Controllante where
  soggetto : SoggettoIres
  /-- a) listed on regulated markets -/
  quotata : Bool
  /-- b) controlled (art. 2359 c. 1 n. 1) only by the State, public bodies, or
  resident natural persons who (with related parties and the family members of
  art. 5 c. 5, c. 3) do not control another commercial company -/
  controllataSoloDaStatoOPersoneFisiche : Bool
  /-- c. 4: is a subsidiary in a national tax group -/
  controllataInConsolidatoNazionale : Bool

/-- @fonte tu_imposte_redditi 137 1
Art. 82 c. 1 a), b) subjects may include pro rata in their base, «indipendente-
mente dalla distribuzione», the income of all their non-resident subsidiaries
(art. 140).
@fonte tu_imposte_redditi 137 2 a
Allowed to listed companies,
@fonte tu_imposte_redditi 137 2 b
or to those controlled only by the State, public bodies or resident natural
persons not controlling other commercial companies;
@fonte tu_imposte_redditi 137 3
family holdings (art. 5 c. 5) are aggregated for b);
@fonte tu_imposte_redditi 137 4
a qualifying parent cannot also join a national group as subsidiary. -/
def ammessa (c : Controllante) : Bool :=
  (c.soggetto == .societaResidente || c.soggetto == .enteCommerciale) &&
  (c.quotata || c.controllataSoloDaStatoOPersoneFisiche) && !c.controllataInConsolidatoNazionale

/-- Aggregated family holding (c. 3), in parts per million. -/
def partecipazioneFamiliare (propria : Nat) (familiariArt5c5 : List Nat) : Nat :=
  propria + familiariArt5c5.foldl (· + ·) 0

end A137

/-! ## Art. 140 — Requisito di controllo -/
namespace A140

/-- @fonte tu_imposte_redditi 140 1
Non-resident entities of any kind whose shares, votes and profit rights are
held, directly or indirectly, «per una percentuale superiore al 50 per cento»
by the parent and the resident subsidiaries of art. 138 c. 2, taking the chain
into account. Shares in parts per million. -/
def controllata (quotaAzioni quotaVoti quotaUtili : Nat) : Bool :=
  quotaAzioni > 500000 && quotaVoti > 500000 && quotaUtili > 500000

/-- @fonte tu_imposte_redditi 140 2
Holdings must exist at the parent's year-end, but income and losses are
excluded if control arose «entro i sei mesi precedenti la fine dell'esercizio».
-/
def inclusa (controlloAFineEsercizio : Bool) (mesiControlloPrimaDellaFine : Nat) : Bool :=
  controlloAFineEsercizio && mesiControlloPrimaDellaFine > 6

end A140

/-! ## Art. 138 — Effetti dell'opzione -/
namespace A138

/-- @fonte tu_imposte_redditi 138 1
Income and losses of the non-resident subsidiaries are imputed to the parent
«per la quota parte corrispondente alla quota di partecipazione agli utili»
of the parent and the resident subsidiaries, with demultiplication.
@fonte tu_imposte_redditi 138 2
Holdings via resident subsidiaries require that they all be in the national
group (section III); the share is the sum of each resident's share.
@fonte tu_imposte_redditi 138 4
The profit share is the one at the foreign year-end or, if greater, at the
approval or audit of its accounts. Shares in parts per million. -/
def quotaImputata (reddito : Euro) (quoteResidenti : List Nat) (quotaApprovazione : Option Nat)
    (residentiInConsolidatoNazionale : Bool) : Option Euro :=
  if !residentiInConsolidatoNazionale then none
  else
    let q : Nat := quoteResidenti.foldl (· + ·) 0
    let q' : Nat := match quotaApprovazione with | some a => max q a | none => q
    some (reddito * (q' : Int) / 1000000)

/-- @fonte tu_imposte_redditi 138 3
Imputation in the period of the parent in progress at the foreign year-end;
without mandatory accounts, on the last day of the period of the voluntary
accounts of art. 139 c. 2. Returns the reference date. -/
def dataImputazione (obbligoBilancio : Bool) (chiusuraEsercizioEstero fineBilancioVolontario : Giorno) : Giorno :=
  if obbligoBilancio then chiusuraEsercizioEstero else fineBilancioVolontario

/-- @fonte tu_imposte_redditi 138 5
Balance and advances are paid by the parent; the advance is based on the
previous group tax (first year: on the sum of the residents' individual
returns). -/
def baseAcconto (primoEsercizio : Bool) (impostaGruppoPrecedente : Euro) (impostaResidentiPrecedente : List Euro) : Euro :=
  if primoEsercizio then somma impostaResidentiPrecedente else impostaGruppoPrecedente

end A138

/-! ## Art. 139 — Condizioni di efficacia -/
namespace A139

/-- @fonte tu_imposte_redditi 139 1
While control lasts, the option lasts «cinque esercizi del soggetto
controllante» and is irrevocable; then tacitly renewed for three-year terms
unless revoked. Returns whether revocation is possible at the start of year
`n` (0-based). -/
def revocabile (n : Nat) : Bool := n ≥ 5 && (n - 5) % 3 == 0

/-- Conditions of c. 2. -/
structure Condizioni where
  /-- a) the option covers all non-resident subsidiaries -/
  tutteLeControllate : Bool
  /-- b) same financial year, unless local law forbids -/
  stessoEsercizioOVincoloLocale : Bool
  /-- c) audited accounts (registered auditors; foreign subsidiaries also
  others if the parent's auditor relies on them); voluntary accounts where none
  are mandatory -/
  bilanciRevisionati : Bool
  /-- d) 1) each foreign subsidiary consents to the audit -/
  consensoRevisione : Bool
  /-- d) 2) and undertakes to cooperate and answer the administration within
  `giorniRisposta` days -/
  impegnoCollaborazione : Bool
  giorniRisposta : Nat

/-- @fonte tu_imposte_redditi 139 2
The option is also effective only if
@fonte tu_imposte_redditi 139 2 a
@fonte tu_imposte_redditi 139 2 b
@fonte tu_imposte_redditi 139 2 c
@fonte tu_imposte_redditi 139 2 d
hold (answers «entro un periodo non superiore a 60 giorni»). -/
def efficace (c : Condizioni) : Bool :=
  c.tutteLeControllate && c.stessoEsercizioOVincoloLocale && c.bilanciRevisionati &&
    c.consensoRevisione && c.impegnoCollaborazione && c.giorniRisposta ≤ 60

/-- Contents of the ruling request, c. 3 a)–e). -/
structure Istanza where
  qualificazione137c2 : Bool
  strutturaEstera : Bool
  datiControllate : Bool
  revisoriIncaricati : Bool
  elencoImposteArt185 : Bool

/-- @fonte tu_imposte_redditi 139 3
The parent accesses the regime when the conditions are met and may file a
ruling showing
@fonte tu_imposte_redditi 139 3 a
@fonte tu_imposte_redditi 139 3 b
@fonte tu_imposte_redditi 139 3 c
@fonte tu_imposte_redditi 139 3 d
@fonte tu_imposte_redditi 139 3 e
the listed elements. -/
def istanzaCompleta (i : Istanza) : Bool :=
  i.qualificazione137c2 && i.strutturaEstera && i.datiControllate && i.revisoriIncaricati && i.elencoImposteArt185

/-- @fonte tu_imposte_redditi 139 4
A positive answer may be conditional on further duties; the parent may ask
simplifications, including the exclusion of non-relevant subsidiaries in
EU/EEA or non-art. 186 c. 4 a) States.
@parziale the content of the Agenzia's conditions is discretionary -/
def esclusioneAmmessa (rilevante : Bool) (ueSeeONonParadiso : Bool) (concessaInInterpello : Bool) : Bool :=
  !rilevante && ueSeeONonParadiso && concessaInInterpello

/-- @fonte tu_imposte_redditi 139 5
«Le variazioni dei dati di cui al comma 3 possono essere comunicate … entro il
mese successivo alla fine del periodo d'imposta durante il quale si possono
essere verificate.» Months counted from the start of the period in which the
change occurred (`durataPeriodoMesi` = its length). -/
def variazioneTempestiva (meseComunicazione durataPeriodoMesi : Nat) : Bool :=
  meseComunicazione ≤ durataPeriodoMesi + 1

/-- @fonte tu_imposte_redditi 139 5
«La societa' o ente controllante che intende accedere al regime … ma non ha
presentato l'istanza di interpello prevista dal comma 3 ovvero, avendola
presentata, non ha ricevuto risposta positiva deve segnalare detta circostanza
nella dichiarazione dei redditi.» -/
def obbligoSegnalazione (intendeAccedere interpelloPresentato rispostaPositiva : Bool) : Bool :=
  intendeAccedere && !(interpelloPresentato && rispostaPositiva)

end A139

/-! ## Art. 141 — Rettifiche di consolidamento -/
namespace A141

/-- Opening-balance fund treatment, c. 1 b). -/
inductive Fondo
  | analogoConMassimo (importo massimo : Euro)
  | analogoSenzaMassimo (importo deducibileRideterminato : Euro)
  | finalitaDiversa (importo : Euro)

/-- @fonte tu_imposte_redditi 141 1
The parent recomputes each foreign subsidiary's income from the audited
accounts under section I and parte I, titoli III–IV, with:
@fonte tu_imposte_redditi 141 1 a
uniform treatment; costs deductible in the accrual year even if charged in a
later year;
@fonte tu_imposte_redditi 141 1 b
opening values recognised if consistent with past criteria, but:
1) funds with analogous aims up to the maximum; 2) without a maximum, in full
or at the lower deductible amount recomputed by the parent; 3) other funds not
recognised; 4) inventories not above art. 101 c. 5 normal value. -/
def fondoRiconosciuto : Fondo → Euro
  | .analogoConMassimo i m => min i m
  | .analogoSenzaMassimo i r => min i r
  | .finalitaDiversa _ => 0

def rimanenzeRiconosciute (valoreBilancio valoreNormaleArt101c5 : Euro) : Euro := min valoreBilancio valoreNormaleArt101c5

/-- @fonte tu_imposte_redditi 141 1 c
FX gains and losses on intra-group loans over 18 months, in the debtor's or
creditor's accounting currency, are excluded.
@fonte tu_imposte_redditi 141 1 d
Income is converted at the rate of the foreign year-end.
Returns the income in euro. -/
def redditoInEuro (redditoValuta differenzeCambioEscluse : Int) (cambioChiusura : Int) : Euro :=
  (redditoValuta - differenzeCambioEscluse) * cambioChiusura / 10000

def cambioEscluso (durataMesi : Nat) (infragruppo valutaDebitoreOCreditore : Bool) : Bool :=
  durataMesi > 18 && infragruppo && valutaDebitoreOCreditore

/-- @fonte tu_imposte_redditi 141 1 e
Artt. 104 cc. 2, 3, 7, 108 c. 1 second period, 109, 111 cc. 11 and 14, 117 c. 2
second period and 168 do not apply. -/
def normaInapplicabile (art comma : Nat) : Bool :=
  (art == 104 && (comma == 2 || comma == 3 || comma == 7)) || (art == 108 && comma == 1) ||
  art == 109 || (art == 111 && (comma == 11 || comma == 14)) || (art == 117 && comma == 2) || art == 168

/-- @fonte tu_imposte_redditi 141 1 f
Old art. 109 c. 4 b) TUIR (extra-accounting deductions) applies within the
local deductions: the lower of the Italian measure and what the subsidiary
actually deducted; otherwise not deductible if not in its P&L. -/
def deduzioneExtracontabile (misuraNazionale dedottoLocalmente : Euro) (previstaLocalmente : Bool) : Euro :=
  if previstaLocalmente then min misuraNazionale dedottoLocalmente else 0

/-- @fonte tu_imposte_redditi 141 2
«Non rilevano le perdite delle controllate non residenti relative agli
esercizi precedenti l'esercizio dell'opzione». -/
def perditaPregressaRilevante (esercizio esercizioOpzione : Nat) : Bool := esercizio ≥ esercizioOpzione

end A141

/-! ## Art. 142 — Determinazione dell'imposta dovuta -/
namespace A142

/-- @fonte tu_imposte_redditi 142 1
The parent sums its own and the foreign subsidiaries' taxable income and
computes the tax.
@fonte tu_imposte_redditi 142 2
Besides its own credits, foreign taxes paid definitively are deductible under
art. 185 and cc. 3–6. Returns the tax due. -/
def imposta (imponibileProprio : Euro) (imponibiliEsteri : List Euro) (creditiPropri creditiEsteri : Euro) : Euro :=
  pct (max 0 (imponibileProprio + somma imponibiliEsteri)) 24 100 - creditiPropri - creditiEsteri

/-- @fonte tu_imposte_redditi 142 3
For the Italian tax share on foreign income, subsidiaries' income counts
first and the cap is computed per subsidiary; excess foreign tax can be
carried back or forward under art. 185. Returns (credit, excess). -/
def creditoPerControllata (impostaEstera quotaImpostaItaliana : Euro) : Euro × Euro :=
  (min impostaEstera quotaImpostaItaliana, max 0 (impostaEstera - quotaImpostaItaliana))

/-- @fonte tu_imposte_redditi 142 4
Within the Italian tax share of post-option income, the credit is re-computed
in the years in which further foreign taxes are definitively paid on the same
income, even if distributed.
@fonte tu_imposte_redditi 142 5
The most recent income is deemed distributed first. Returns the extra credit. -/
def riliquidazione (ulterioriImposteEstere capienzaResidua : Euro) : Euro := min ulterioriImposteEstere capienzaResidua

/-- @fonte tu_imposte_redditi 142 6
If a foreign State has a group regime analogous to section III and the
subsidiaries do not use it, the foreign tax for art. 185 is the one due had
they used it; group members count as one or more companies depending on full
or partial offsetting. -/
def impostaEsteraRilevante (impostaEffettiva impostaConConsolidatoLocale : Euro) (consolidatoLocaleDisponibileNonUsato : Bool) : Euro :=
  if consolidatoLocaleDisponibileNonUsato then impostaConConsolidatoLocale else impostaEffettiva

end A142

/-! ## Artt. 143–145 — Interruzione e revoca -/
namespace A143

/-- @fonte tu_imposte_redditi 143 1
If the parent loses the art. 137 c. 2 qualification before the end of the
art. 139 c. 1 period, effects cease from its next period, unless the new
parent itself has opted. Returns the first period without effects. -/
def cessazione (periodoPerditaQualifica : Nat) (nuovoControllanteHaOptato : Bool) : Option Nat :=
  if nuovoControllanteHaOptato then none else some (periodoPerditaQualifica + 1)

/-- @fonte tu_imposte_redditi 143 2
The parent's unused art. 93 losses are reduced by the ratio of the losses of
the non-resident companies in the option period to the losses of all
companies in that period.
@fonte tu_imposte_redditi 145 1
The same applies on revocation. -/
def perditeRidotte (perditeControllante perditeEstereNelPeriodo perditeTotaliNelPeriodo : Euro) : Euro :=
  if perditeTotaliNelPeriodo = 0 then perditeControllante
  else perditeControllante - perditeControllante * perditeEstereNelPeriodo / perditeTotaliNelPeriodo

end A143

namespace A144

/-- @fonte tu_imposte_redditi 144 1
If control over some foreign subsidiaries ends before the option period,
income is increased by the interest deducted under old art. 97 c. 2 TUIR in
the two previous years of the period.
@fonte tu_imposte_redditi 144 2
If control ends over more than two thirds of them, art. 143 c. 2 applies too,
pro rata of those companies' losses. Returns (income increase, loss reduction
applies?). -/
def interruzioneParziale (interessiDedottiDueEsercizi : Euro) (uscite totali : Nat) : Euro × Bool :=
  (interessiDedottiDueEsercizi, 3 * uscite > 2 * totali)

end A144

/-! ## Art. 146 — Recupero delle perdite compensate -/
namespace A146

/-- @fonte tu_imposte_redditi 146 1
After interruption or revocation, the exempt part of dividends and gains on
consolidated subsidiaries taxes back «fino a concorrenza della differenza tra
le perdite della societa' estera che si considerano dedotte e i redditi della
stessa societa' inclusi»; also on a reduced holding during the option.
Returns the amount recaptured. -/
def recupero (quotaEsenteOEsclusa perditeDedotte redditiInclusi giaRecuperato : Euro) : Euro :=
  min quotaEsenteOEsclusa (max 0 (perditeDedotte - redditiInclusi - giaRecuperato))

end A146

/-! ## Art. 147 — Coordinamento con l'articolo 186 -/
namespace A147

/-- @fonte tu_imposte_redditi 147 1
CFC rules (art. 186) «non si applicano» to foreign subsidiaries included under
art. 137. -/
def applicaCfc (inclusaNelConsolidatoMondiale : Bool) : Bool := !inclusaNelConsolidatoMondiale

end A147

/-! ## Art. 148 — Disposizioni applicative -/
namespace A148

/-- @fonte tu_imposte_redditi 148 2
The decree may allow revaluation of depreciation for subsidiaries in
high-inflation countries: those whose CPI change exceeds the ISTAT index «di
almeno 10 punti percentuali». Rates in basis points.
@parziale the criteria themselves are left to the decree -/
def altaInflazione (inflazioneEsteraBp inflazioneIstatBp : Int) : Bool :=
  inflazioneEsteraBp ≥ inflazioneIstatBp + 1000

/-- @fonte tu_imposte_redditi 148 3
Until the c. 2 criteria are issued, art. 141 c. 1 c) does not apply. -/
def applica141c (criteriEmanati : Bool) : Bool := criteriEmanati

/-- @fonte tu_imposte_redditi 148 4
Until the c. 1 decree, the DM 1 March 2018 applies as far as compatible. -/
def decretoApplicabile (decretoNuovoAdottato : Bool) : String :=
  if decretoNuovoAdottato then "DM art. 148" else "DM 1 marzo 2018"

end A148

/-!
@nonnormativo tu_imposte_redditi 146 2 pure delegation: «Con il decreto di cui all'articolo 148 sono stabilite le disposizioni attuative del comma 1»
@nonnormativo tu_imposte_redditi 148 1 pure delegation: «Con decreto di natura non regolamentare del Ministro … sono adottate le disposizioni applicative della presente sezione»
-/

end LeanLeggi.Codice.ImposteRedditi.ParteB
