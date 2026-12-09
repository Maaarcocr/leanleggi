import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), IRES reddito d'impresa: artt. 94–100
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 94 — Ricavi -/
namespace A94

/-- Kinds of receipt listed in art. 94 c. 1. -/
inductive Voce
  /-- a) sales of goods/services the business is directed at -/
  | a_beniMerce
  /-- b) raw materials, semi-finished and other non-capital movables bought or
  produced for production -/
  | b_materiePrime
  /-- c) shares in art. 82 entities, not financial fixed assets, not exempt
  under art. 96 (`esteroLetteraD`: issuer under art. 82 c. 1 d)) -/
  | c_partecipazioni (immobilizzazione esenteArt96 esteroLetteraD : Bool)
  /-- d) instruments similar to shares (art. 46), same conditions -/
  | d_similari (immobilizzazione esenteArt96 : Bool)
  /-- e) bonds and other mass securities, not financial fixed assets -/
  | e_obbligazioni (immobilizzazione : Bool)
  /-- f) damages, also insurance, for loss or damage of a)–e) goods -/
  | f_indennita (beneRicavo : Bool)
  /-- g) contractual contributions, cash or normal value in kind -/
  | g_contributiContratto
  /-- h) contributions «esclusivamente in conto esercizio a norma di legge» -/
  | h_contributiLegge (soloContoEsercizio : Bool)

/-- @fonte tu_imposte_redditi 94 1 a
«i corrispettivi delle cessioni di beni e delle prestazioni di servizi alla
cui produzione o al cui scambio e' diretta l'attivita' dell'impresa»
@fonte tu_imposte_redditi 94 1 b
«materie prime e sussidiarie, … semilavorati e … altri beni mobili, esclusi
quelli strumentali, acquistati o prodotti per essere impiegati nella
produzione»
@fonte tu_imposte_redditi 94 1 c
shares «che non costituiscono immobilizzazioni finanziarie, diverse da quelle
cui si applica l'esenzione di cui all'articolo 96» (for non-resident issuers
art. 46 c. 2 applies: see `similareArt46`)
@fonte tu_imposte_redditi 94 1 d
similar instruments, same conditions
@fonte tu_imposte_redditi 94 1 e
bonds and mass securities not financial fixed assets
@fonte tu_imposte_redditi 94 1 f
damages for loss or damage of the goods of a)–e)
@fonte tu_imposte_redditi 94 1 g
«i contributi in denaro, o il valore normale di quelli, in natura, spettanti
… in base a contratto»
@fonte tu_imposte_redditi 94 1 h
«i contributi spettanti esclusivamente in conto esercizio a norma di legge» -/
def ricavo : Voce → Bool
  | .a_beniMerce | .b_materiePrime | .g_contributiContratto => true
  | .c_partecipazioni imm es _ => !imm && !es
  | .d_similari imm es => !imm && !es
  | .e_obbligazioni imm => !imm
  | .f_indennita b => b
  | .h_contributiLegge s => s

/-- @fonte tu_imposte_redditi 94 1 c
«Se le partecipazioni sono nelle societa' o enti di cui all'articolo 82, comma
1, lettera d), si applica l'articolo 46, comma 2»: a foreign holding counts as
a share only if its remuneration is fully non-deductible abroad. -/
def similareArt46 (esteroLetteraD remunerazioneIndeducibileEstero : Bool) : Bool :=
  !esteroLetteraD || remunerazioneIndeducibileEstero

/-- @fonte tu_imposte_redditi 94 2
«Si comprende inoltre tra i ricavi il valore normale dei beni di cui al comma 1
assegnati ai soci o destinati a finalita' estranee all'esercizio
dell'impresa.» -/
def ricavoDaAutoconsumo (assegnatoOEstraneo : Bool) (valoreNormale : Euro) : Euro :=
  if assegnatoOEstraneo then valoreNormale else 0

/-- @fonte tu_imposte_redditi 94 3
c), d), e) items «costituiscono immobilizzazioni finanziarie se sono iscritti
come tali nel bilancio».
@fonte tu_imposte_redditi 94 4
For IAS adopters, financial fixed assets are «gli strumenti finanziari diversi
da quelli detenuti per la negoziazione». -/
def immobilizzazioneFinanziaria (ias iscrittoComeImmobilizzazione detenutoPerNegoziazione : Bool) : Bool :=
  if ias then !detenutoPerNegoziazione else iscrittoComeImmobilizzazione

end A94

/-! ## Art. 95 — Plusvalenze patrimoniali -/
namespace A95

inductive Realizzo
  | a_cessioneOnerosa | b_risarcimento | c_assegnazioneOEstraneo | nessuno
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 95 1 a
«se sono realizzate mediante cessione a titolo oneroso»
@fonte tu_imposte_redditi 95 1 b
«se sono realizzate mediante il risarcimento, anche in forma assicurativa»
@fonte tu_imposte_redditi 95 1 c
«se i beni vengono assegnati ai soci o destinati a finalita' estranee»
Gains on business assets other than art. 94 goods are taxable in these cases. -/
def plusvalenzaRilevante (beneRicavoArt94 : Bool) (r : Realizzo) : Bool :=
  !beneRicavoArt94 && r != .nessuno

/-- @fonte tu_imposte_redditi 95 2
a), b): «la differenza fra il corrispettivo o l'indennizzo conseguito, al netto
degli oneri accessori di diretta imputazione, e il costo non ammortizzato»;
going-concern sales include goodwill; if the consideration is only
depreciable assets booked at the same value, only the cash adjustment counts.
@fonte tu_imposte_redditi 95 3
c): «la differenza tra il valore normale e il costo non ammortizzato». -/
def plusvalenza (r : Realizzo) (corrispettivo oneriAccessori valoreNormale costoNonAmmortizzato : Euro)
    (permutaBeniAmmortizzabiliStessoValore : Bool) (conguaglioDenaro : Euro) : Euro :=
  match r with
  | .a_cessioneOnerosa | .b_risarcimento =>
      if permutaBeniAmmortizzabiliStessoValore then conguaglioDenaro
      else corrispettivo - oneriAccessori - costoNonAmmortizzato
  | .c_assegnazioneOEstraneo => valoreNormale - costoNonAmmortizzato
  | .nessuno => 0

/-- Kind of gain for the spreading rule of c. 4. -/
inductive Tipo | ordinaria | azienda | dirittiAtleta
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 95 4
Realised gains (other than art. 96) are taxed in full in the year; for going
concerns held ≥ 3 years, or athletes' rights held ≥ 2 years (limited to the
part proportional to cash consideration), the taxpayer may opt for equal
instalments over that year and the following ones, «ma non oltre il quarto»;
the choice must appear in the return, otherwise full taxation.
Returns the amount taxed in each period (first element = year of sale). -/
def ripartizione (t : Tipo) (plus : Euro) (anniPossesso : Nat) (rate : Nat) (sceltaInDichiarazione : Bool)
    (quotaDenaro : Quota) : List Euro :=
  let ammessa := match t with
    | .ordinaria => false
    | .azienda => anniPossesso ≥ 3
    | .dirittiAtleta => anniPossesso ≥ 2
  if ammessa && sceltaInDichiarazione && 1 ≤ rate && rate ≤ 5 then
    let rateizzabile := if t == .dirittiAtleta then applicaQuota plus quotaDenaro else plus
    let resto := plus - rateizzabile
    let q := rateizzabile / rate
    (List.range rate).map fun i =>
      (if i = 0 then resto + (rateizzabile - q * (rate - 1)) else q)
  else [plus]

theorem ripartizione_azienda : ripartizione .azienda 500 3 5 true (1, 1) = [100, 100, 100, 100, 100] := by decide
theorem ripartizione_senza_scelta : ripartizione .azienda 500 3 5 false (1, 1) = [500] := by decide

/-- @fonte tu_imposte_redditi 95 5
Gains on holdings in privileged-tax entities (art. 162 c. 1) meeting the
condition of art. 162 c. 2 a): the resident controlling seller (or its
controlled sellers) gets an art. 185 credit for the taxes paid by the investee
on profits accrued during the holding, pro rata of the shares sold and within
the Italian tax on the gain; the credit not used under art. 98 c. 4 is
deductible and is added to the reddito complessivo.
Returns (credit, increase of income). -/
def creditoParadisi (condizione162c2a cedenteControllante : Bool)
    (imposteEstereProQuota creditoGiaUsato98c4 impostaItalianaSullaPlusvalenza : Euro) : Euro × Euro :=
  if condizione162c2a && cedenteControllante then
    let c := min (max 0 (imposteEstereProQuota - creditoGiaUsato98c4)) impostaItalianaSullaPlusvalenza
    (c, c)
  else (0, 0)

/-- @fonte tu_imposte_redditi 95 6
«La cessione dei beni ai creditori in sede di concordato preventivo non
costituisce realizzo delle plusvalenze e minusvalenze dei beni, comprese
quelle relative alle rimanenze e il valore di avviamento.» -/
def realizzoInConcordato (cessioneAiCreditoriConcordato : Bool) : Bool := !cessioneAiCreditoriConcordato

/-- @fonte tu_imposte_redditi 95 7
In the cases of art. 49 cc. 5 and 7 (return of capital and capital reserves),
the sums or normal value received are a gain «per la parte che eccede il
valore fiscalmente riconosciuto delle partecipazioni». -/
def plusvalenzaRestituzioneCapitale (ricevuto valoreFiscale : Euro) : Euro := max 0 (ricevuto - valoreFiscale)

/-- @fonte tu_imposte_redditi 95 8
For IAS adopters, a negative difference between price and value of the
business acquired (operations of art. 1 c. 237 l. 234/2021), for the part
booked in profit and loss, is taxed «in quote costanti … nell'esercizio stesso
e nei quattro successivi». Returns the annual instalment. -/
def quotaBadwill (differenzaContoEconomico : Euro) : Euro := differenzaContoEconomico / 5

end A95

/-! ## Art. 96 — Plusvalenze esenti -/
namespace A96

/-- Facts on a holding for the participation exemption. -/
structure Partecipazione where
  /-- a) held without interruption since the first day of the 12th month
  before the sale (LIFO) -/
  mesiPossesso : Nat
  /-- b) booked as financial fixed asset in the first accounts closed while held -/
  immobilizzazionePrimoBilancio : Bool
  /-- c) investee not in a privileged-tax State (art. 162 c. 1) -/
  nonParadiso : Bool
  /-- c) or proof (also by ruling) of the condition of art. 162 c. 2 b) -/
  prova162c2b : Bool
  /-- c. 3 / c) the c) requirement held since the first period, or, for holdings
  over five periods sold outside the group, for the last five periods -/
  requisitoCContinuativo : Bool
  /-- d) the investee runs a commercial enterprise (art. 64) -/
  impresaCommerciale : Bool
  /-- d) patrimony mainly real estate not used in the business (absolute
  presumption of non-commerciality); leased-financed buildings and farmland
  used by the investee count as used -/
  patrimonioPrevalentementeImmobiliare : Bool
  /-- c. 3: d) held without interruption since the start of the third period
  before the sale -/
  requisitoDTrePeriodi : Bool
  /-- c. 5: listed on regulated markets -/
  quotata : Bool
  /-- c. 5: sold through a public offer -/
  offertaPubblica : Bool
  /-- c. 1: investee is an art. 5 company other than a società semplice, or an
  art. 82 entity -/
  soggettoAmmesso : Bool

/-- @fonte tu_imposte_redditi 96 1 a
«ininterrotto possesso dal primo giorno del dodicesimo mese precedente quello
dell'avvenuta cessione» -/
def requisitoA (p : Partecipazione) : Bool := p.mesiPossesso ≥ 12

/-- @fonte tu_imposte_redditi 96 1 b
«classificazione nella categoria delle immobilizzazioni finanziarie nel primo
bilancio chiuso durante il periodo di possesso» -/
def requisitoB (p : Partecipazione) : Bool := p.immobilizzazionePrimoBilancio

/-- @fonte tu_imposte_redditi 96 1 c
non-privileged residence of the investee, or proof of art. 162 c. 2 b),
continuously (c. 3) -/
def requisitoC (p : Partecipazione) : Bool := (p.nonParadiso || p.prova162c2b) && p.requisitoCContinuativo

/-- @fonte tu_imposte_redditi 96 1 d
«esercizio da parte della societa' partecipata di un'impresa commerciale …
Senza possibilita' di prova contraria si presume che questo requisito non
sussista» for mainly-real-estate companies.
@fonte tu_imposte_redditi 96 3
«Il requisito di cui al comma 1, lettera d), deve sussistere ininterrottamente
… almeno dall'inizio del terzo periodo d'imposta anteriore al realizzo».
@fonte tu_imposte_redditi 96 5
d) is irrelevant for listed companies and for sales by public offer. -/
def requisitoD (p : Partecipazione) : Bool :=
  p.quotata || p.offertaPubblica ||
    (p.impresaCommerciale && !p.patrimonioPrevalentementeImmobiliare && p.requisitoDTrePeriodi)

/-- @fonte tu_imposte_redditi 96 1
Gains on qualifying holdings are «esenti nella misura del 95 per cento».
Returns the taxable part. -/
def plusvalenzaImponibile (p : Partecipazione) (plus : Euro) : Euro :=
  if p.soggettoAmmesso && requisitoA p && requisitoB p && requisitoC p && requisitoD p
  then plus - pct plus 95 100 else plus

theorem pex_esempio :
    plusvalenzaImponibile ⟨12, true, true, false, true, true, false, true, false, false, true⟩ 10000 = 500 := by decide

/-- @fonte tu_imposte_redditi 96 1 c
If the taxpayer relies on art. 162 c. 2 b) without a favourable ruling, the
gain from a privileged-tax holding «deve essere segnalata nella dichiarazione
dei redditi». -/
def obbligoSegnalazione (paradiso invocaC2b interpelloFavorevole : Bool) : Bool :=
  paradiso && invocaC2b && !interpelloFavorevole

/-- @fonte tu_imposte_redditi 96 2
Sales of fixed-asset and current-asset holdings «vanno considerate
separatamente con riferimento a ciascuna categoria»: LIFO applies within each
category. Returns the holdings of the same category as the one sold. -/
def stessaCategoria (lotti : List (Bool × Nat)) (immobilizzazione : Bool) : List (Bool × Nat) :=
  lotti.filter (·.1 == immobilizzazione)

/-- @fonte tu_imposte_redditi 96 3
The c) requirement since the first period, or, for holdings over five
periods sold to non-group parties (control under art. 186 c. 2), for the five
periods before the sale. -/
def requisitoCContinuativo (periodiPossesso : Nat) (controparteDelGruppo : Bool)
    (periodiConsecutiviConRequisito : Nat) : Bool :=
  if periodiPossesso > 5 && !controparteDelGruppo then periodiConsecutiviConRequisito ≥ 5
  else periodiConsecutiviConRequisito ≥ periodiPossesso

/-- @fonte tu_imposte_redditi 96 4
The exemption also covers holdings in capital or net worth, similar
instruments (art. 46 c. 2 a)) and contracts of art. 118 c. 15 b);
profits of such contracts not meeting art. 46 c. 2 a) last period are taxed in
full. -/
def esenzioneEstesa (similareArt46 : Bool) (requisiti : Bool) : Bool := similareArt46 && requisiti

/-- @fonte tu_imposte_redditi 96 6
For holding companies the c) and d) requirements are tested on the indirect
investees «che rappresentano la maggior parte del valore del patrimonio
sociale della partecipante». `partecipate` = (value, requirements met). -/
def requisitiHolding (patrimonio : Euro) (partecipate : List (Euro × Bool)) : Bool :=
  2 * somma ((partecipate.filter (·.2)).map (·.1)) > patrimonio

/-- @fonte tu_imposte_redditi 96 7
«Le disposizioni del presente articolo si applicano anche alle plusvalenze di
cui all'articolo 95, comma 7.» -/
def plusvalenzaRestituzioneImponibile (p : Partecipazione) (ricevuto valoreFiscale : Euro) : Euro :=
  plusvalenzaImponibile p (A95.plusvalenzaRestituzioneCapitale ricevuto valoreFiscale)

end A96

/-! ## Art. 97 — Sopravvenienze attive -/
namespace A97

/-- @fonte tu_imposte_redditi 97 1
Contingent gains: receipts against costs or liabilities deducted or booked
earlier, receipts exceeding the amount previously taxed, and «la sopravvenuta
insussistenza di spese, perdite od oneri dedotti o di passivita' iscritte».
-/
def sopravvenienza (proventiAFronteDiDedotti eccedenzaSuTassato insussistenzaPassivita : Euro) : Euro :=
  proventiAFronteDiDedotti + max 0 eccedenzaSuTassato + insussistenzaPassivita

/-- @fonte tu_imposte_redditi 97 2
If indemnities of art. 95 c. 1 b) exceed what was taxed earlier, the excess is
taxed «a norma del comma 4 del suddetto articolo» (instalments allowed). -/
def eccedenzaIndennita (indennita giaTassata : Euro) : Euro := max 0 (indennita - giaTassata)

/-- @fonte tu_imposte_redditi 97 3 a
«le indennita' conseguite a titolo di risarcimento, anche in forma
assicurativa, di danni diversi da quelli considerati all'articolo 94, comma 1,
lettera f) e all'articolo 95, comma 1, lettera b)»: damages for the loss of
art. 94 goods are revenue, for the loss of other business goods they are a
realised gain; any other damage is a contingent gain. -/
def risarcimentoAltriDanni (dannoBeniArt94c1f dannoBeniArt95c1b : Bool) (importo : Euro) : Euro :=
  if dannoBeniArt94c1f || dannoBeniArt95c1b then 0 else importo

/-- Kinds of grant for art. 97 c. 3 b). -/
inductive Contributo
  | contrattualeOContoEsercizio   -- art. 94 c. 1 g), h): revenue, not here
  | beniAmmortizzabili
  | edilizaResidenzialePubblica   -- to IACP or in-house equivalents existing at 31.12.2013, or housing cooperatives
  | altro
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 97 3 b
Grants and gifts other than art. 94 g), h) and capital-goods grants are
contingent gains «nell'esercizio in cui sono stati incassati»; public housing
financing to IACP-type bodies and housing cooperatives is not a grant.
@parziale the safeguard of mountain-area and Mezzogiorno incentives is not modelled -/
def contributoSopravvenienza (c : Contributo) (incassato : Euro) : Euro :=
  match c with
  | .altro => incassato
  | _ => 0

/-- @fonte tu_imposte_redditi 97 4
Gifts received by entities in insolvency proceedings (liquidazione giudiziale,
concordato, ristrutturazione, LCA, amministrazione straordinaria, crisis
procedures), or within 24 months after closure, are excluded, except those
from group companies. -/
def contributoProceduraEscluso (inProcedura : Bool) (mesiDallaChiusura : Option Nat)
    (daSocietaDelGruppo : Bool) : Bool :=
  (inProcedura || (match mesiDallaChiusura with | some m => m ≤ 24 | none => false)) && !daSocietaDelGruppo

/-- @fonte tu_imposte_redditi 97 5
«Non si considerano sopravvenienze attive i versamenti in denaro o in natura
fatti a fondo perduto o in conto capitale alle societa' e agli enti di cui
all'articolo 82, comma 1, lettere a) e b), dai propri soci, ne' gli apporti
effettuati dai possessori di strumenti similari alle azioni.» The second
exclusion is not limited to lettere a)–b) recipients. -/
def versamentoSociEscluso (s : SoggettoIres) (versamentoFondoPerdutoOContoCapitaleDaSocio
    apportoDaPossessoreStrumentiSimilari : Bool) : Bool :=
  (versamentoFondoPerdutoOContoCapitaleDaSocio && (s == .societaResidente || s == .enteCommerciale))
  || apportoDaPossessoreStrumentiSimilari

/-- @fonte tu_imposte_redditi 97 6
«La rinuncia dei soci ai crediti si considera sopravvenienza attiva per la
parte che eccede il relativo valore fiscale»; without the shareholder's sworn
statement the tax value is zero; on conversion into shares, the new shares'
tax value = credit's tax value net of the creditor's deductible losses.
Returns (contingent gain, tax value of shares received). -/
def rinunciaCrediti (nominale : Euro) (valoreFiscaleComunicato : Option Euro) (perditeDeducibili : Euro) :
    Euro × Euro :=
  let vf := valoreFiscaleComunicato.getD 0
  (max 0 (nominale - vf), vf - perditeDeducibili)

/-- Procedures relevant for art. 97 c. 7. -/
inductive Procedura
  | liquidatoria        -- concordato in liquidazione giudiziale / preventivo liquidatorio / foreign equivalents
  | perditeAssociato    -- losses borne by the associato in partecipazione
  | continuita          -- concordato in continuità, accordo omologato art. 57, piano attestato art. 56
  | nessuna
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 97 7
Debt reductions are not contingent gains in liquidating procedures; in
going-concern procedures the reduction is exempt only «per la parte che eccede
le perdite, pregresse e di periodo, … senza considerare il limite dell'80 per
cento, l'eccedenza [ACE] … e gli interessi passivi … di cui all'articolo 105,
comma 5» (losses transferred to the national consolidation count); also for
c. 6 waivers. Returns the taxable part of the reduction. -/
def riduzioneDebitiImponibile (p : Procedura) (riduzione perdite eccedenzaAce interessiRiportati : Euro) : Euro :=
  match p with
  | .liquidatoria | .perditeAssociato => 0
  | .continuita => min riduzione (perdite + eccedenzaAce + interessiRiportati)
  | .nessuna => riduzione

/-- @fonte tu_imposte_redditi 97 8
«In caso di cessione del contratto di locazione finanziaria il valore normale
del bene costituisce sopravvenienza attiva.» -/
def cessioneLeasing (valoreNormaleBene : Euro) : Euro := valoreNormaleBene

end A97

/-! ## Art. 98 — Dividendi ed interessi -/
namespace A98

/-- @fonte tu_imposte_redditi 98 1
Profits from resident società semplici, snc and sas follow art. 5
(transparency, pro rata share). -/
def utileSocietaPersone (redditoSocieta : Euro) (quota : Quota) : Euro := applicaQuota redditoSocieta quota

/-- Origin of a dividend. -/
structure Dividendo where
  importo : Euro
  /-- from art. 82 c. 1 a), b), c) entity -/
  residente : Bool
  /-- c. 3: IAS adopter, shares held for trading -/
  iasNegoziazione : Bool
  /-- c. 4: foreign issuer meets art. 46 c. 2 a) last period (non-deductible abroad) -/
  indeducibileEstero : Bool
  /-- privileged-tax State (art. 162 c. 1) -/
  paradiso : Bool
  /-- proof of art. 162 c. 2 b) since the first holding period -/
  prova162c2b : Bool
  /-- proof of art. 162 c. 2 a) -/
  prova162c2a : Bool

/-- @fonte tu_imposte_redditi 98 2
Dividends from art. 82 c. 1 a)–c) entities are «esclusi … per il 95 per cento
del loro ammontare» (also remuneration of art. 118 c. 15 b) contracts).
@fonte tu_imposte_redditi 98 3
IAS adopters: dividends on shares held for trading are taxed in full.
@fonte tu_imposte_redditi 98 4
Foreign dividends: 95 % exclusion if not from a privileged State (or proof of
162 c. 2 b)); from a privileged State with proof of 162 c. 2 a): 50 %
exclusion; otherwise taxed in full. Returns the taxable part. -/
def quotaImponibile (d : Dividendo) : Euro :=
  if d.iasNegoziazione then d.importo
  else if d.residente then d.importo - pct d.importo 95 100
  else if !d.indeducibileEstero then d.importo
  else if !d.paradiso || d.prova162c2b then d.importo - pct d.importo 95 100
  else if d.prova162c2a then d.importo - pct d.importo 50 100
  else d.importo

theorem dividendo_residente : quotaImponibile ⟨1000, true, false, false, false, false, false⟩ = 50 := by decide

/-- @fonte tu_imposte_redditi 98 4
With the 50 % regime, the resident controller (art. 186 c. 2) or its
controlled recipients get an art. 185 credit for the investee's taxes on the
profits accrued, «in proporzione alla quota imponibile degli utili … e nei
limiti dell'imposta italiana»; the credit is added to income. Indirect
holdings through controlled foreign companies count as privileged. Undeclared
reliance on 162 c. 2 b) must be reported. Returns (credit, income increase). -/
def credito50 (d : Dividendo) (controllante : Bool) (imposteEstereProQuotaImponibile impostaItaliana : Euro) :
    Euro × Euro :=
  if d.paradiso && !d.prova162c2b && d.prova162c2a && controllante then
    let c := min imposteEstereProQuotaImponibile impostaItaliana; (c, c)
  else (0, 0)

/-- Facts for the EU parent-subsidiary rule of c. 6. -/
structure SocietaUE where
  formaAllegatoIA : Bool
  partecipazioneDiretta : Quota
  mesiPossesso : Nat
  /-- a) EU tax resident, not resident outside the EU under a treaty -/
  residenteUE : Bool
  /-- b) subject, without option or exemption, to an Annex I-B tax -/
  soggettaImpostaAllegatoIB : Bool

/-- @fonte tu_imposte_redditi 98 6
«una partecipazione diretta nel capitale non inferiore al 10 per cento,
ininterrottamente per almeno un anno», Annex I-A form, and a) EU residence,
b) subject to an Annex I-B tax.
@fonte tu_imposte_redditi 98 6 a
@fonte tu_imposte_redditi 98 6 b -/
def requisitiMadreFiglia (s : SocietaUE) : Bool :=
  s.formaAllegatoIA && 10 * s.partecipazioneDiretta.1 ≥ s.partecipazioneDiretta.2 &&
    s.mesiPossesso ≥ 12 && s.residenteUE && s.soggettaImpostaAllegatoIB

/-- @fonte tu_imposte_redditi 98 5 a
Remuneration of art. 118 c. 15 a), b) instruments: 95 % of the
non-deductible part is excluded.
@fonte tu_imposte_redditi 98 5 b
Remuneration from c. 6 companies: 95 % of the part not deductible by the
payer is excluded. Returns the taxable amount. -/
def remunerazioneImponibile (importo quotaNonDeducibile : Euro) (ammessa : Bool) : Euro :=
  if ammessa then importo - pct quotaNonDeducibile 95 100 else importo

/-- @fonte tu_imposte_redditi 98 7
«Si applicano le disposizioni di cui agli articoli 48 e 49, ove compatibili.»
@parziale pure cross-reference to artt. 48–49 (other range) -/
def rinvioArtt48_49 (compatibile : Bool) : Bool := compatibile

/-- @fonte tu_imposte_redditi 98 8
«Se la misura non e' determinata per iscritto gli interessi si computano al
saggio legale.» Rates in basis points. -/
def tassoInteressi (tassoScritto : Option Nat) (saggioLegale : Nat) : Nat := tassoScritto.getD saggioLegale

/-- @fonte tu_imposte_redditi 98 9
Repo: interest accrues to the buyer for the contract term; the spot/forward
difference net of interest accrued is taxed «per la quota maturata
nell'esercizio». Returns the year's income (days pro rata). -/
def prontiControTermine (interessiMaturatiNelPeriodo prezzoPronti prezzoTermine interessiTotali : Euro)
    (giorniEsercizio giorniContratto : Int) : Euro :=
  let diff := prezzoTermine - prezzoPronti - interessiTotali
  interessiMaturatiNelPeriodo + (if giorniContratto = 0 then 0 else diff * giorniEsercizio / giorniContratto)

/-- @fonte tu_imposte_redditi 98 10
Securities-lending financing (art. 7 c. 2 d.l. 6/1996) follows c. 9 first
period and art. 103 c. 2: interest accrues pro rata over the term. -/
def prestitoTitoli (interessiTotali : Euro) (giorniEsercizio giorniContratto : Int) : Euro :=
  if giorniContratto = 0 then 0 else interessiTotali * giorniEsercizio / giorniContratto

/-- @fonte tu_imposte_redditi 98 11
In current accounts «si considerano maturati anche gli interessi compensati a
norma di legge o di contratto». -/
def interessiContoCorrente (accreditati compensati : Euro) : Euro := accreditati + compensati

/-- @fonte tu_imposte_redditi 98 12
Issue discount is interest; it accrues daily: «dividendo l'ammontare della
differenza per il numero dei giorni di durata del titolo»; the part linked to
uncertain events accrues entirely to the holder when they become relevant.
Returns the discount accrued over `giorniPossesso`. -/
def scartoMaturato (rimborso emissione : Euro) (durataGiorni giorniPossesso : Int) : Euro :=
  if durataGiorni = 0 then 0 else (rimborso - emissione) / durataGiorni * giorniPossesso

/-- @fonte tu_imposte_redditi 98 12
«Qualora l'importo della differenza sia in tutto o in parte determinabile in
funzione di eventi o di parametri non ancora certi … la parte di detto importo
proporzionalmente riferibile al periodo di tempo intercorrente fra la data di
emissione e quella in cui l'evento o il parametro assumono rilevanza … si
considera interamente maturata in capo al possessore del titolo a tale ultima
data.» Returns the uncertain part accrued to the holder at the event date
(nothing before it). Dates are days. -/
def scartoIncertoMaturato (parteIncerta : Euro) (emissione scadenza evento oggi : Giorno) : Euro :=
  if oggi < evento || scadenza ≤ emissione then 0
  else parteIncerta * (evento - emissione) / (scadenza - emissione)

end A98

/-! ## Art. 99 — Proventi immobiliari -/
namespace A99

/-- @fonte tu_imposte_redditi 99 1
Income of non-instrumental, non-trading buildings is computed under capo II
titolo I parte I (Italian ones) or art. 79 (foreign ones), not for farm land
income under art. 34; historic buildings: average ordinary income «ridotto
del 50 per cento» and art. 43 never applies; let buildings: rent less
documented maintenance costs up to 15 % of rent if higher than the ordinary
income; let historic buildings: rent less 35 % if higher. Returns the income. -/
def redditoImmobile (redditoMedioOrdinario : Euro) (storico : Bool) (canone : Option Euro)
    (speseManutenzione : Euro) : Euro :=
  let rmo := if storico then redditoMedioOrdinario - pct redditoMedioOrdinario 50 100 else redditoMedioOrdinario
  match canone with
  | none => rmo
  | some c =>
    let netto := if storico then c - pct c 35 100 else c - min speseManutenzione (pct c 15 100)
    if netto > rmo then netto else rmo

/-- @fonte tu_imposte_redditi 99 2
«Le spese e gli altri componenti negativi relativi ai beni immobili indicati
nel comma 1 non sono ammessi in deduzione.» -/
def speseDeducibili (_spese : Euro) : Euro := 0

/-- @fonte tu_imposte_redditi 99 3
Undivided housing cooperatives deduct «un importo pari alla rendita catastale
di ciascuna unita' immobiliare adibita ad abitazione principale dei soci
assegnatari e delle relative pertinenze». -/
def deduzioneCooperativa (renditeAbitazioniPrincipaliSoci : List Euro) : Euro := somma renditeAbitazioniPrincipaliSoci

end A99

/-! ## Art. 100 — Proventi e oneri non computabili -/
namespace A100

inductive Voce
  | a_cespiteEsente | b_ritenutaImpostaOSostitutiva | c_annullamentoAzioniProprie
  | d_sopraprezzoOConguaglio | altro
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 100 1 a
«i proventi dei cespiti che fruiscono di esenzione dall'imposta»
@fonte tu_imposte_redditi 100 1 b
«i proventi soggetti a ritenuta alla fonte a titolo di imposta o a imposta
sostitutiva»
@fonte tu_imposte_redditi 100 1 c
the difference between cost of cancelled own shares and the matching quota of
net equity
@fonte tu_imposte_redditi 100 1 d
«i sopraprezzi di emissione … e gli interessi di conguaglio»
None of these «concorrono alla formazione del reddito». -/
def computabile (v : Voce) : Bool := v == .altro

end A100

end LeanLeggi.Codice.ImposteRedditi.ParteB
