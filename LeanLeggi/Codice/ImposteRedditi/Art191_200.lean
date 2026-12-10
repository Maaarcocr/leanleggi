import LeanLeggi.Codice.ImposteRedditi.VocabolarioC
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 191–200

Cross-border reorganisations (perdite, valori in ingresso, exit tax),
interpello on foreign permanent establishments, and the anti-hybrid rules
(artt. 195–200).

Non-normative commi of this file:

@nonnormativo tu_imposte_redditi 192 6 only delegates to a provvedimento of the Agenzia the way values are reported (second period suppressed)
@nonnormativo tu_imposte_redditi 193 15 only allows provvedimenti of the Agenzia to set implementing rules (option, guarantees, monitoring)
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteC
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.VocC

/-! ## Art. 191 — Perdite fiscali -/
namespace A191

/-- @fonte tu_imposte_redditi 191 1
«le perdite fiscali, l'eccedenza di interessi indeducibili … nonche'
l'eccedenza relativa all'aiuto alla crescita economica … sono ammesse in
deduzione da parte del soggetto non residente alle condizioni e nei limiti di
cui all'articolo 172, comma 7, proporzionalmente alla differenza tra gli
elementi dell'attivo e del passivo effettivamente connessi alla stabile
organizzazione … e nei limiti di detta differenza.»
Applies to the operations of art. 188 c. 1 a), b). `ammessoArt172c7` is the
amount that art. 172 c. 7 lets through; the proportion is taken against the
net equity of the whole transferred patrimony.
@parziale the denominator of the proportion (whole net equity) is implied, not stated -/
def perditeAmmesse (operazioneArt188ab : Bool) (ammessoArt172c7 attivoSO passivoSO
    patrimonioNettoComplessivo : Euro) : Euro :=
  if !operazioneArt188ab then 0 else
  let diff := max 0 (attivoSO - passivoSO)
  min diff (quota ammessoArt172c7 (diff, patrimonioNettoComplessivo))

/-- Facts for the EU/EEA cross-border merger loss rule of c. 1-bis. -/
structure FusioneUE where
  /-- the foreign company is resident in the EU, or in an EEA State with an
  effective exchange-of-information agreement -/
  statoAmmesso : Bool
  /-- the resulting or absorbing company is resident -/
  risultanteResidente : Bool
  /-- a) control (c. 1-ter) existed both in the loss years and at the
  effective date of the merger (art. 35 D.Lgs. 19/2023) -/
  controlloNeiPeriodiPerdita : Bool
  controlloAllaFusione : Bool
  /-- b) the company has ceased its activity and disposed of all business assets -/
  cessataEDismessa : Bool
  /-- b) under the foreign State's law the losses cannot be used if control is
  transferred to third parties -/
  perditeInutilizzabiliSeCeduta : Bool

/-- @fonte tu_imposte_redditi 191 1-bis
«le sue perdite … possono essere portate in diminuzione del reddito della
societa' risultante dalla fusione o incorporante qualora sussistano tutte le
seguenti condizioni» a) control in the loss years and at the merger date;
b) losses no longer usable in the State of residence. -/
def perditeEstereUtilizzabili (f : FusioneUE) : Bool :=
  f.statoAmmesso && f.risultanteResidente &&
  f.controlloNeiPeriodiPerdita && f.controlloAllaFusione &&
  f.cessataEDismessa && f.perditeInutilizzabiliSeCeduta

/-- @fonte tu_imposte_redditi 191 1-ter
«per controllo si intendono le fattispecie di cui all'articolo 2359, primo
comma, numero 1), e secondo comma, del codice civile»: majority of votes in
the ordinary meeting, counting votes held through controlled companies,
trust companies and nominees. -/
def controllo (maggioranzaVotiDiretta maggioranzaVotiTramiteControllateOFiduciarie : Bool) : Bool :=
  maggioranzaVotiDiretta || maggioranzaVotiTramiteControllateOFiduciarie

/-- @fonte tu_imposte_redditi 191 1-quater
Extension to a participated company without an ordinary meeting, in which
the participation in equity or capital exceeds 50 %, «calcolata tenendo conto
della eventuale demoltiplicazione prodotta dalla catena partecipativa». -/
def estensioneSenzaAssemblea (privaAssemblea : Bool) (catena : List Frazione) : Bool :=
  privaAssemblea && oltre (demoltiplica catena) 50 100

theorem esempio_catena : estensioneSenzaAssemblea true [(80, 100), (70, 100)] = true := by decide
theorem esempio_catena2 : estensioneSenzaAssemblea true [(70, 100), (70, 100)] = false := by decide

end A191

/-! ## Art. 192 — Valori fiscali in ingresso -/
namespace A192

/-- @fonte tu_imposte_redditi 192 1
«Le disposizioni del presente articolo si applicano alle seguenti ipotesi»
a)–e): the scope is exactly the constructors below. -/
inductive Ipotesi
  /-- a) a business transfers its tax residence to Italy -/
  | a_trasferimentoResidenza
  /-- b) a non-resident transfers assets to its Italian PE -/
  | b_attiviASOItaliana
  /-- c) a non-resident transfers a going concern to Italy -/
  | c_complessoAziendale
  /-- d) a resident with an exempt foreign PE (art. 184) moves PE assets to head office -/
  | d_attiviDaSOEsenteASede
  /-- e) inbound merger, demerger to residents, contribution of a foreign PE to a resident -/
  | e_operazioneStraordinaria
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 192 2
For b) and d), assets are transferred to or from a PE when, under OECD
criteria treating the PE as a separate and independent entity (functions,
risks, assets), they are considered to have entered or left its patrimony.
The OECD attribution is a fact. -/
def trasferimentoAttivi (ipotesi : Ipotesi) (attribuzioneOCSECambiata : Bool) : Bool :=
  (ipotesi == .b_attiviASOItaliana || ipotesi == .d_attiviDaSOEsenteASede) && attribuzioneOCSECambiata

/-- A State qualifies for c. 3 if in the EU or on the exchange-of-information list. -/
def statoQualificato (s : StatoEstero) : Bool := s.ue || s.listaScambioInfo

/-- @fonte tu_imposte_redditi 192 3
Assets and liabilities «assumono quale valore fiscale il loro valore di
mercato se» the relevant State (a) prior residence, b), c), e) residence of
the transferor, d) State of the PE) is in the EU or on the list of art. 71
c. 4 c) TU versamenti. `stato` is that relevant State for the case. -/
def valoreDiMercatoAmmesso (_ : Ipotesi) (stato : StatoEstero) : Bool := statoQualificato stato

/-- @fonte tu_imposte_redditi 192 4
«Il valore di mercato … e' determinato con riferimento alle condizioni e ai
prezzi che sarebbero stati pattuiti tra soggetti indipendenti» including, for
a going concern or branch, goodwill computed on the functions and risks
transferred, taking account of the decree under art. 119 c. 8.
@parziale the arm's-length price is an external valuation, taken as input -/
def valoreDiMercato (prezzoLiberaConcorrenza avviamento : Euro) (complessoAziendale : Bool) : Euro :=
  prezzoLiberaConcorrenza + (if complessoAziendale then avviamento else 0)

/-- An item entering Italy. -/
structure Elemento where
  attivo : Bool          -- true = asset, false = liability
  costoAcquisto : Euro
  valoreBilancio : Euro
  valoreMercato : Euro    -- determined under c. 4

/-- @fonte tu_imposte_redditi 192 5
If c. 3 does not apply, the tax value is the market value fixed by the
advance agreement (art. 115 TU adempimenti); without it, assets take «il
minore tra il costo di acquisto, il valore di bilancio e il valore di
mercato» and liabilities «il maggiore tra questi». -/
def valoreFiscale (ipotesi : Ipotesi) (stato : StatoEstero) (e : Elemento)
    (valoreAccordoPreventivo : Option Euro) : Euro :=
  if valoreDiMercatoAmmesso ipotesi stato then e.valoreMercato else
  match valoreAccordoPreventivo with
  | some v => v
  | none =>
    if e.attivo then min e.costoAcquisto (min e.valoreBilancio e.valoreMercato)
    else max e.costoAcquisto (max e.valoreBilancio e.valoreMercato)

theorem esempio_attivo :
    valoreFiscale .a_trasferimentoResidenza {} ⟨true, 100, 80, 120⟩ none = 80 := by decide

end A192

/-! ## Art. 193 — Imposizione in uscita -/
namespace A193

/-- The outbound cases of c. 1 (for businesses). -/
inductive Ipotesi
  /-- a) resident transfers tax residence abroad -/
  | a_trasferimentoResidenza
  /-- b) resident transfers assets to an exempt foreign PE (art. 184) -/
  | b_attiviASOEsenteEstera
  /-- c) non-resident transfers its whole Italian PE abroad -/
  | c_interaSO
  /-- d) non-resident transfers assets of its Italian PE abroad -/
  | d_attiviDaSOItaliana
  /-- e) outbound merger, demerger to non-residents, contribution of a foreign PE -/
  | e_operazioneStraordinaria
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 193 1
«Le disposizioni del presente articolo si applicano ai soggetti che
esercitano imprese commerciali qualora si verifichi una delle seguenti
ipotesi» a)–e). -/
def ambito (impresaCommerciale : Bool) (ipotesi : Option Ipotesi) : Bool :=
  impresaCommerciale && ipotesi.isSome

/-- @fonte tu_imposte_redditi 193 2
For b) and d), assets are transferred to or from a PE when under OECD
criteria they are considered to have entered or left its patrimony. -/
def trasferimentoAttivi (ipotesi : Ipotesi) (attribuzioneOCSECambiata : Bool) : Bool :=
  (ipotesi == .b_attiviASOEsenteEstera || ipotesi == .d_attiviDaSOItaliana) && attribuzioneOCSECambiata

/-- An item leaving the Italian tax net. -/
structure Elemento where
  valoreMercato : Euro
  costoFiscale : Euro
  /-- a) / e): the item stays in (or flows into) an Italian PE -/
  confluisceInSOItaliana : Bool := false

/-- @fonte tu_imposte_redditi 193 3
Taxable income: in a), c), e) a single («unitariamente determinata»)
plusvalenza = total market value minus tax cost of the items not flowing into
an Italian PE (a, e) or of the whole PE (c); in b), d) the difference for the
transferred assets. -/
def redditoImponibile (ipotesi : Ipotesi) (elementi : List Elemento) : Euro :=
  let rilevanti : List Elemento := match ipotesi with
    | .a_trasferimentoResidenza | .e_operazioneStraordinaria =>
        elementi.filter (fun (e : Elemento) => !e.confluisceInSOItaliana)
    | _ => elementi
  somma (rilevanti.map (fun e => e.valoreMercato)) - somma (rilevanti.map (fun e => e.costoFiscale))

/-- @fonte tu_imposte_redditi 193 4
Market value at arm's length, including goodwill for a going concern, taking
account of the decree under art. 119 c. 8 (same rule as art. 192 c. 4).
@parziale the arm's-length price is an external valuation, taken as input -/
def valoreDiMercato (prezzoLiberaConcorrenza avviamento : Euro) (complessoAziendale : Bool) : Euro :=
  prezzoLiberaConcorrenza + (if complessoAziendale then avviamento else 0)

/-- @fonte tu_imposte_redditi 193 5
In a) and e), tax-suspended reserves in the last balance sheet are taxed
«se, e nella misura in cui, non sono ricostituite nel patrimonio contabile di
una stabile organizzazione» in Italy; in c), all such reserves in the PE's
statement (art. 150 c. 1) are taxed. -/
def riserveTassate (ipotesi : Ipotesi) (riserveSospensione ricostituiteInSO : Euro) : Euro :=
  match ipotesi with
  | .a_trasferimentoResidenza | .e_operazioneStraordinaria => max 0 (riserveSospensione - ricostituiteInSO)
  | .c_interaSO => riserveSospensione
  | _ => 0

/-- Facts for the loss rule of c. 6. -/
structure FattiPerdite where
  ipotesi : Ipotesi
  /-- after the event an Italian PE remains (a, e) / only a branch of the PE is
  transferred (c) -/
  rimaneSO : Bool
  /-- e): the operation is one of art. 188 c. 1 a), b), c) -/
  operazioneArt188 : Bool := true
  perdite : Euro
  redditoPeriodo : Euro
  plusvalenza : Euro
  /-- the share of losses referable to the remaining PE (art. 191) -/
  quotaSO : Euro
  /-- the limit of art. 93 c. 1: how much of the period's income losses may
  offset -/
  limiteArt93 : Euro → Euro

/-- @fonte tu_imposte_redditi 193 6
Losses up to the last period are «in primo luogo compensate» with that
period's income (without the art. 93 c. 1 limit when no Italian PE remains,
with it when one remains or a PE branch is transferred), and the excess, net
of the share referable to the PE, reduces the plusvalenza of c. 3 without
the limit. Returns (against income, against plusvalenza, left over).
In e) the rule applies only to art. 188 c. 1 a), b), c) operations. -/
def compensaPerdite (f : FattiPerdite) : Euro × Euro × Euro :=
  if f.ipotesi == .e_operazioneStraordinaria && !f.operazioneArt188 then (0, 0, f.perdite) else
  if !(f.ipotesi == .a_trasferimentoResidenza || f.ipotesi == .c_interaSO
       || f.ipotesi == .e_operazioneStraordinaria) then (0, 0, f.perdite) else
  let capienza := if f.rimaneSO then f.limiteArt93 f.redditoPeriodo else f.redditoPeriodo
  let r := min f.perdite (max 0 capienza)
  let eccedenza := f.perdite - r
  let residuaDopoSO := if f.rimaneSO then max 0 (eccedenza - f.quotaSO) else eccedenza
  let p := min residuaDopoSO (max 0 f.plusvalenza)
  (r, p, f.perdite - r - p)

/-- Moment at which the income is determined definitively (c. 7). -/
inductive Momento
  | fineUltimoPeriodoResidenza | trasferimentoASOEstera | trasferimentoInteraSO
  | trasferimentoASedeOSOEstera | effettoOperazione
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 193 7
«I redditi di cui al comma 3 sono determinati in via definitiva» a) at the
end of the last period of residence; b)–d) when the transfer is deemed made;
e) when the operation takes effect. -/
def momentoDefinitivo : Ipotesi → Momento
  | .a_trasferimentoResidenza => .fineUltimoPeriodoResidenza
  | .b_attiviASOEsenteEstera => .trasferimentoASOEstera
  | .c_interaSO => .trasferimentoInteraSO
  | .d_attiviDaSOItaliana => .trasferimentoASedeOSOEstera
  | .e_operazioneStraordinaria => .effettoOperazione

/-- @fonte tu_imposte_redditi 193 8
«non si tiene conto delle minusvalenze o delle plusvalenze realizzate
successivamente» to the moment of c. 7. Keeps only gains/losses realised by
that day. -/
def componentiRilevanti (momento : Giorno) (realizzi : List (Giorno × Euro)) : Euro :=
  somma ((realizzi.filter (fun r => r.1 ≤ momento)).map (·.2))

/-- c. 9 a): a qualifying destination State. -/
def statoRateizzazione (s : StatoEstero) : Bool :=
  s.ue || (s.see && s.listaScambioInfo && s.assistenzaRiscossione)

/-- @fonte tu_imposte_redditi 193 9
The tax on the c. 3 income, less the c. 6 losses, «previa opzione e
subordinatamente alla prestazione di eventuali garanzie, puo' essere versata
in cinque rate annuali di pari importo se» the destination State (residence,
PE, head office, or absorbing / beneficiary / receiving company) is in the EU
or an EEA State on the information list with a recovery-assistance agreement.
Returns the instalments, or `none` if not allowed. -/
def rate (imposta : Euro) (destinazione : StatoEstero) (opzione garanzieOk : Bool) : Option (List Euro) :=
  if opzione && garanzieOk && statoRateizzazione destinazione then
    let r := imposta / 5
    some [imposta - 4 * r, r, r, r, r]
  else none

theorem rate_cinque : ((rate 1000 { ue := true } true true).map List.length) = some 5 := by decide

/-- @fonte tu_imposte_redditi 193 10
«L'opzione … riguarda necessariamente l'intera imposta … unitariamente
determinata»: the deferred amount must equal the whole tax. -/
def opzioneValida (imposta importoRateizzato : Euro) : Bool := importoRateizzato == imposta

/-- @fonte tu_imposte_redditi 193 11
Interest is due on each instalment after the first, at the rate set under
art. 10 TU versamenti (`tassoArt10` in basis points per year). -/
def interessiRata (numeroRata : Nat) (importoRata : Euro) (anni : Nat) (tassoArt10 : Int) : Euro :=
  if numeroRata ≤ 1 then 0 else importoRata * tassoArt10 * anni / 10000

/-- Events of c. 12 a)–l). -/
inductive Decadenza
  | a_residenzaInStatoNonQualificato | b_attiviInStatoNonQualificato
  | c_SOInStatoNonQualificato | d_sedeOAttiviInStatoNonQualificato
  | e_incorporanteInStatoNonQualificato | f_operazioneVersoStatoNonQualificato
  | g_cessioneORealizzoAttivi | h_liquidazioneGiudizialeOEstinzione
  /-- i) an unpaid instalment not regularised within `mesiRitardo` months -/
  | i_rataNonVersata (mesiRitardo : Nat)
  | l_cessioneQuoteSociArt5
  deriving Repr

/-- @fonte tu_imposte_redditi 193 12
The listed events end the instalment plan, «e pertanto, comportano il
versamento dell'imposta residua entro il termine previsto per il successivo
versamento»; for i), only if the instalment is not regularised «entro 5 mesi
dalla data di scadenza». -/
def decade : Decadenza → Bool
  | .i_rataNonVersata m => m > 5
  | _ => true

/-- Amount due at the next deadline after a decadence event. -/
def dovutoAlProssimoVersamento (ev : Decadenza) (residuo prossimaRata : Euro) : Euro :=
  if decade ev then residuo else prossimaRata

/-- @fonte tu_imposte_redditi 193 13
«Per le imprese individuali e le societa' di persone si applica l'articolo
19, comma 1, lettere h) e o)» (separate taxation). -/
def tassazioneSeparataArt19 (t : TipoSoggetto) : Bool :=
  t == .personaFisica || t == .societaSemplice || t == .snc || t == .sas

/-- @fonte tu_imposte_redditi 193 14
«Il trasferimento all'estero della residenza fiscale di una societa' di
capitali non comporta di per se' alcuna imposizione dei soci». -/
def imponibileSoci (_trasferimentoResidenzaSocieta : Bool) : Euro := 0

end A193

/-! ## Art. 194 — Interpello sulla stabile organizzazione all'estero -/
namespace A194

/-- @fonte tu_imposte_redditi 194 1
For artt. 184 and 185 «l'impresa residente … puo' interpellare l'Agenzia
delle entrate ai sensi dell'articolo 11, comma 1, lettera b), della legge
27 luglio 2000, n. 212, in merito alla sussistenza di una stabile
organizzazione all'estero», assessed also under tax treaties. -/
def puoInterpellare (impresaResidente : Bool) : Bool := impresaResidente

end A194

/-! ## Art. 195 — Definizioni (anti-hybrid rules) -/
namespace A195

/-- The facts about one negative component (payment) used in artt. 195–200.
Every field is an assessment under foreign or domestic law: an input. -/
structure Componente where
  /-- deducted in the payer's jurisdiction -/
  dedottoPagatore : Bool
  /-- deducted also in the investor's jurisdiction -/
  dedottoInvestitore : Bool
  /-- included in the beneficiary's jurisdiction -/
  inclusoBeneficiario : Bool
  /-- the positive component benefits from a relief due only to its
  qualification under the beneficiary's law (lettera e), second period) -/
  sgravioDaQualificazione : Bool := false
  /-- the deduction is set against dual-inclusion income -/
  compensatoDaDoppiaInclusione : Bool := false

/-- @fonte tu_imposte_redditi 195 1 b
«doppia deduzione», a deduction of the same component in the payer's and
in the investor's jurisdiction. -/
def doppiaDeduzione (c : Componente) : Bool := c.dedottoPagatore && c.dedottoInvestitore

/-- @fonte tu_imposte_redditi 195 1 e
«inclusione»: the amount relevant to taxable income in the beneficiary's
jurisdiction; a positive component of a financial instrument is not
included «nella misura in cui esso beneficia di sgravi fiscali che sono
esclusiva conseguenza della sua qualificazione». -/
def incluso (c : Componente) : Bool := c.inclusoBeneficiario && !c.sgravioDaQualificazione

/-- @fonte tu_imposte_redditi 195 1 c
«deduzione senza inclusione»: deduction in the payer's jurisdiction without
the corresponding inclusion in the beneficiary's. -/
def deduzioneSenzaInclusione (c : Componente) : Bool := c.dedottoPagatore && !incluso c

/-- @fonte tu_imposte_redditi 195 1 a
«disallineamento», un effetto di doppia deduzione o di deduzione senza
inclusione. -/
def disallineamento (c : Componente) : Bool := doppiaDeduzione c || deduzioneSenzaInclusione c

/-- @fonte tu_imposte_redditi 195 1 d
«deduzione», the amount deductible under the law of the payer's or
investor's jurisdiction; this is the `dedotto…` amount of a component. -/
def deduzione (deducibilePerLeggeLocale importo : Euro) : Euro := min importo deducibilePerLeggeLocale

/-- Kinds of relief (lettera f). -/
inductive Sgravio
  | esenzione | esclusioneDallaBase | riduzioneAliquota | creditoORimborso (ritenutaAllaFonte : Bool)

/-- @fonte tu_imposte_redditi 195 1 f
«sgravio fiscale»: exemption, exclusion from the base, reduced rate or any
credit or refund, «diverso da un credito per ritenute alla fonte». -/
def eSgravio : Sgravio → Bool
  | .creditoORimborso true => false
  | _ => true

/-- @fonte tu_imposte_redditi 195 1 g
«reddito a doppia inclusione»: income included under the laws of both
jurisdictions of the mismatch. -/
def redditoDoppiaInclusione (inclusoGiur1 inclusoGiur2 : Bool) : Bool := inclusoGiur1 && inclusoGiur2

/-- @fonte tu_imposte_redditi 195 1 h
«soggetto» un individuo o un'entita'. -/
inductive Soggetto | individuo | entita

/-- @fonte tu_imposte_redditi 195 1 i
«entita' ibrida»: a taxpayer under one State's law whose income and costs
are attributed to other taxpayers under another jurisdiction's law. -/
def entitaIbrida (soggettoPassivoInUnoStato trasparenteInAltraGiurisdizione : Bool) : Bool :=
  soggettoPassivoInUnoStato && trasparenteInAltraGiurisdizione

/-- @fonte tu_imposte_redditi 195 1 l
«strumento finanziario»: gives rise to financing or equity returns taxed
under debt, equity or derivative rules in the beneficiary's or payer's
jurisdiction. -/
def strumentoFinanziario (rendimentoFinanziamentoOCapitale tassatoComeDebitoCapitaleDerivato : Bool) : Bool :=
  rendimentoFinanziamentoOCapitale && tassatoComeDebitoCapitaleDerivato

/-- @fonte tu_imposte_redditi 195 1 m
«operatore finanziario»: regularly buys or sells financial instruments on
own account for profit. -/
def operatoreFinanziario (regolarmente proprioConto scopoLucro : Bool) : Bool :=
  regolarmente && proprioConto && scopoLucro

/-- @fonte tu_imposte_redditi 195 1 n
«trasferimento ibrido»: a transfer of a financial instrument whose
underlying return is treated as derived by more than one party, or is
relevant to fixing its remuneration. -/
def trasferimentoIbrido (rendimentoPiuParti rendimentoRilevantePerRemunerazione : Bool) : Bool :=
  rendimentoPiuParti || rendimentoRilevantePerRemunerazione

/-- @fonte tu_imposte_redditi 195 1 o
«trasferimento ibrido sul mercato»: by a financial trader in its ordinary
business «e non nel quadro di un accordo strutturato». -/
def trasferimentoIbridoSulMercato (ibrido operatore attivitaOrdinaria accordoStrutturato : Bool) : Bool :=
  ibrido && operatore && attivitaOrdinaria && !accordoStrutturato

/-- @fonte tu_imposte_redditi 195 1 p
«stabile organizzazione disconosciuta»: a PE under the residence
jurisdiction that is not one under the other jurisdiction. -/
def soDisconosciuta (SOPerResidenza SOPerAltraGiurisdizione : Bool) : Bool :=
  SOPerResidenza && !SOPerAltraGiurisdizione

/-- @fonte tu_imposte_redditi 195 1 q
«accordo strutturato»: mismatch priced into the terms, or designed to
produce it, «salvo che il contribuente o un'impresa associata possa
ragionevolmente non essere consapevole … e non abbia condiviso il valore del
beneficio». -/
def accordoStrutturato (prezzato finalizzato nonConsapevole nonCondiviso : Bool) : Bool :=
  (prezzato || finalizzato) && !(nonConsapevole && nonCondiviso)

/-- The eight hybrid situations of lettera r). -/
inductive CasoIbrido
  /-- 1) financial instrument / hybrid transfer -/
  | strumento (inclusoEntro12Mesi differenzaQualificazione statusOregimeSpeciale : Bool)
  /-- 3) payment to a hybrid entity, allocation differences -/
  | aEntitaIbrida (differenzaAllocazione : Bool)
  /-- 4) payment to an entity with PEs, allocation differences -/
  | aEntitaConSO (differenzaAllocazione : Bool)
  /-- 5) payment allocated to a disregarded PE -/
  | aSODisconosciuta
  /-- 6) payment by a hybrid entity, not recognised by the beneficiary -/
  | daEntitaIbrida (nonRiconosciuto : Bool)
  /-- 7) deemed payment between head office and PE, not recognised -/
  | figurativoSedeSO (nonRiconosciuto : Bool)
  /-- 8) double deduction -/
  | doppiaDeduzione

/-- @fonte tu_imposte_redditi 195 1 r
«disallineamento da ibridi»: one of situations 1)–8). In 1) the positive
component is not included in a period starting within twelve months of the
payer's period end and the mismatch stems from qualification differences;
2) none if the relief is due solely to the beneficiary's status or a special
regime; in 3)–7) none «a causa dello status di esenzione dall'imposta del
beneficiario». -/
def disallineamentoDaIbridi (c : Componente) (caso : CasoIbrido) (beneficiarioEsente : Bool) : Bool :=
  match caso with
  | .strumento inclusoEntro12 diffQual status =>
      deduzioneSenzaInclusione c && !inclusoEntro12 && diffQual && !status
  | .aEntitaIbrida d => deduzioneSenzaInclusione c && d && !beneficiarioEsente
  | .aEntitaConSO d => deduzioneSenzaInclusione c && d && !beneficiarioEsente
  | .aSODisconosciuta => deduzioneSenzaInclusione c && !beneficiarioEsente
  | .daEntitaIbrida nr => deduzioneSenzaInclusione c && nr && !beneficiarioEsente
  | .figurativoSedeSO nr => deduzioneSenzaInclusione c && nr && !beneficiarioEsente
  | .doppiaDeduzione => doppiaDeduzione c

/-- @fonte tu_imposte_redditi 195 1 s
«TUIR», il presente testo unico. A pure naming convention. -/
def tuir : String := "TU imposte sui redditi (D.Lgs. 117/2026)"

/-- @fonte tu_imposte_redditi 195 1 t
«soggetto passivo»: companies and entities of art. 82 c. 1 a), b); c)
entities with business income; Italian PEs of d) entities; art. 5
partnerships except società semplici and assimilated; individuals carrying
on a business. -/
def soggettoPassivo (art82ab art82cConRedditoImpresa SOArt82d societaArt5 societaSempliceOAssimilata
    personaFisicaImprenditore : Bool) : Bool :=
  art82ab || art82cConRedditoImpresa || SOArt82d ||
  (societaArt5 && !societaSempliceOAssimilata) || personaFisicaImprenditore

/-- Links between the taxpayer and another person (lettera u). -/
structure Legame where
  /-- share of votes or capital held by the taxpayer in the entity -/
  partecipazioneDetenuta : Frazione := (0, 1)
  utiliDetenuti : Frazione := (0, 1)
  /-- share held by the other person in the taxpayer -/
  partecipazioneSubita : Frazione := (0, 1)
  utiliSubiti : Frazione := (0, 1)
  stessoGruppoConsolidato : Bool := false
  influenzaDominanteEsercitata : Bool := false
  influenzaDominanteSubita : Bool := false

/-- @fonte tu_imposte_redditi 195 1 u
«impresa associata» 1)–5): ≥ 50 % votes, capital or profits either way; same
consolidated group; dominant influence (art. 2359 c.c.) either way. The
threshold is a parameter because c. 4 lowers it to 25 %. -/
def impresaAssociataSoglia (n : Int) (l : Legame) : Bool :=
  almeno l.partecipazioneDetenuta n 100 || almeno l.utiliDetenuti n 100 ||
  almeno l.partecipazioneSubita n 100 || almeno l.utiliSubiti n 100 ||
  l.stessoGruppoConsolidato || l.influenzaDominanteEsercitata || l.influenzaDominanteSubita

def impresaAssociata (l : Legame) : Bool := impresaAssociataSoglia 50 l

/-- @fonte tu_imposte_redditi 195 1 v
«gruppo consolidato a fini di contabilita' finanziaria»: all entities fully
included in the IFRS or national-GAAP consolidated accounts. -/
def nelGruppoConsolidato (inclusaIntegralmenteNelConsolidato : Bool) : Bool :=
  inclusaIntegralmenteNelConsolidato

/-- @fonte tu_imposte_redditi 195 1 z
«componente negativo di reddito»: a cost with a cash flow in the same, an
earlier or a later period, or a cost deemed incurred under PE profit
attribution rules. -/
def componenteNegativo (flussoFinanziarioAssociato figurativoSO : Bool) : Bool :=
  flussoFinanziarioAssociato || figurativoSO

/-- @fonte tu_imposte_redditi 195 2
Qualifications of lettera r): a) no mismatch under 1) for a market hybrid
transfer if the amounts received are fully taxable (by the taxpayer, or by
the foreign trader's jurisdiction); b) 6)–8) arise only to the extent the
payer's jurisdiction allows a deduction against non dual-inclusion income;
c) only between associated enterprises, head office and PE, PEs of the same
entity, or in a structured arrangement; d) valuation and transfer-pricing
differences are not hybrid mismatches; e) ACE benefits never are. -/
def qualificaDisallineamento (caso : CasoIbrido) (c : Componente)
    (mercatoIntegralmenteImponibile tralAssociateOSOOStrutturato
     differenzaValorizzazione beneficioACE : Bool) : Bool :=
  let aOk := match caso with
    | .strumento .. => !mercatoIntegralmenteImponibile
    | _ => true
  let bOk := match caso with
    | .daEntitaIbrida _ | .figurativoSedeSO _ | .doppiaDeduzione => !c.compensatoDaDoppiaInclusione
    | _ => true
  aOk && bOk && tralAssociateOSOOStrutturato && !differenzaValorizzazione && !beneficioACE

/-- @fonte tu_imposte_redditi 195 3
If one person holds ≥ 50 % in the taxpayer and in one or more entities, «tutte
le entita' interessate e il soggetto passivo, sono considerate imprese
associate». -/
def associateTramiteComune (quotaNelSoggetto quotaNellEntita : Frazione) : Bool :=
  almeno quotaNelSoggetto 50 100 && almeno quotaNellEntita 50 100

/-- @fonte tu_imposte_redditi 195 4
For mismatches under r) 1), «il requisito del 50 per cento e' sostituito da
un requisito del 25 per cento». -/
def impresaAssociataPer (caso : CasoIbrido) (l : Legame) : Bool :=
  match caso with
  | .strumento .. => impresaAssociataSoglia 25 l
  | _ => impresaAssociataSoglia 50 l

/-- @fonte tu_imposte_redditi 195 5
A person acting in concert with another is deemed to hold all the other's
votes or capital. -/
def partecipazioneDiConcerto (propria altrui : Frazione) (diConcerto : Bool) : Frazione :=
  if diConcerto then (propria.1 * altrui.2 + altrui.1 * propria.2, propria.2 * altrui.2) else propria

/-- @fonte tu_imposte_redditi 195 6
For r) 8): income later earned through a foreign PE or a CFC opted under art.
137 ff. «e' escluso da imposizione fino a concorrenza dell'ammontare dei costi
la cui deduzione e' stata negata» under art. 197 c. 1; the foreign tax on it
does not count for art. 185. Returns (taxable income, residual denied costs,
foreign tax creditable under art. 185). The relief applies only to income
earned through a foreign PE or through a non-resident controlled company for
which the option of art. 137 ff. was exercised; the foreign tax on the
excluded part is dropped pro rata. -/
def recuperoDoppiaDeduzione (tramiteSOEsteraOCFCOptata : Bool) (reddito costiNegatiResidui
    impostaEstera : Euro) : Euro × Euro × Euro :=
  if !tramiteSOEsteraOCFCOptata then (reddito, costiNegatiResidui, impostaEstera) else
  let escluso := min (max 0 reddito) costiNegatiResidui
  let impostaRilevante := if reddito ≤ 0 then impostaEstera
    else impostaEstera - impostaEstera * escluso / reddito
  (reddito - escluso, costiNegatiResidui - escluso, impostaRilevante)

theorem esempio_recupero : recuperoDoppiaDeduzione true 100 60 20 = (40, 0, 8) := by decide

end A195

/-! ## Art. 196 — Giurisdizione -/
namespace A196

/-- @fonte tu_imposte_redditi 196 1
Italy is the payer's State if the component is deductible in a taxable
person's Italian income. -/
def statoPagatore (deducibileInItalia : Bool) : Bool := deducibileInItalia

/-- @fonte tu_imposte_redditi 196 2
Italy is the investor's State if a component borne by a PE or a non-resident
is attributed to an Italian taxable person and deductible by it. -/
def statoInvestitore (sostenutoDaSOONonResidente imputatoASoggettoPassivo deducibile : Bool) : Bool :=
  sostenutoDaSOONonResidente && imputatoASoggettoPassivo && deducibile

/-- @fonte tu_imposte_redditi 196 3
Italy is the beneficiary's State if the positive component is attributed to
an Italian taxable person under the payer's jurisdiction. -/
def statoBeneficiario (attribuitoASoggettoPassivo : Bool) : Bool := attribuitoASoggettoPassivo

end A196

/-! ## Art. 197 — Disallineamenti da ibridi -/
namespace A197

/-- @fonte tu_imposte_redditi 197 1
Double deduction: deduction denied if Italy is the investor's State, or the
payer's State and the deduction is not denied in the investor's State
(proved by a declaration of the foreign taxpayer or other certain and
precise elements). -/
def deduzioneNegataDoppia (doppiaDeduzioneIbrida italiaInvestitore italiaPagatore
    negataNelloStatoInvestitoreProvata : Bool) : Bool :=
  doppiaDeduzioneIbrida &&
  (italiaInvestitore || (italiaPagatore && !negataNelloStatoInvestitoreProvata))

/-- Outcome of c. 2 for a deduction without inclusion. -/
structure EsitoDSI where
  deduzioneNegata : Bool
  /-- amount taxed in Italy as beneficiary -/
  inclusioneForzata : Euro

/-- @fonte tu_imposte_redditi 197 2 a
Italy payer: deduction denied «salvo che il disallineamento non sia
neutralizzato in un altro Stato». -/
def dsiPagatore (dsiIbrida italiaPagatore neutralizzatoAltrove : Bool) : Bool :=
  dsiIbrida && italiaPagatore && !neutralizzatoAltrove

/-- @fonte tu_imposte_redditi 197 2 b
Italy beneficiary and deduction not denied by the payer's State: the positive
component is taxable, unless neutralised elsewhere. -/
def dsiBeneficiario (dsiIbrida italiaBeneficiario negataNelloStatoPagatore neutralizzatoAltrove : Bool)
    (importo : Euro) : Euro :=
  if dsiIbrida && italiaBeneficiario && !negataNelloStatoPagatore && !neutralizzatoAltrove then importo else 0

/-- @fonte tu_imposte_redditi 197 2 c
A deduction denied under a) becomes deductible when the beneficiary's State
later includes the positive component in a period starting more than twelve
months after the end of the period of denial. -/
def deduzioneRecuperata (negataPerLetteraA : Bool) (mesiTraFinePeriodoEInizioInclusione : Int)
    (inclusoSuccessivamente : Bool) : Bool :=
  negataPerLetteraA && inclusoSuccessivamente && mesiTraFinePeriodoEInizioInclusione > 12

/-- @fonte tu_imposte_redditi 197 3
Imported mismatches: no deduction to the extent the cost finances, directly or
indirectly, deductible costs generating a hybrid mismatch between associated
enterprises or under a structured arrangement, unless a State involved made
an equivalent adjustment neutralising it. Returns the deductible part. -/
def deducibileImportato (costo quotaCheFinanziaIbridi : Euro)
    (associateOStrutturato adeguamentoEquivalente : Bool) : Euro :=
  if associateOStrutturato && !adeguamentoEquivalente then max 0 (costo - quotaCheFinanziaIbridi) else costo

/-- @fonte tu_imposte_redditi 197 4
Income of a disregarded PE of a resident taxpayer involved in a hybrid
mismatch is taxable on the resident, unless a treaty requires Italy to
exempt it. -/
def redditoSODisconosciutaImponibile (coinvolgeIbrido convenzioneImponeEsenzione : Bool) : Bool :=
  coinvolgeIbrido && !convenzioneImponeEsenzione

/-- @fonte tu_imposte_redditi 197 5
For repos and securities lending of art. 46 c. 1 i), l) (and equivalent
operations) on bonds, «il credito per le imposte estere spetta in misura
corrispondente alla differenza positiva tra il provento … e l'onere
finanziario». -/
def creditoImposteEstereRepo (creditoTeorico provento onereFinanziario : Euro) : Euro :=
  min creditoTeorico (max 0 (provento - onereFinanziario))

end A197

/-! ## Art. 198 — Disallineamenti da ibridi inversi -/
namespace A198

/-- @fonte tu_imposte_redditi 198 1
If non-resident associated enterprises holding together ≥ 50 % of votes,
capital or profits of a hybrid entity set up in Italy are in jurisdictions
that treat it as a taxable person (so it is transparent for them), its income is taxed in Italy «nella misura in
cui … non e' altrimenti soggetto a imposta». Returns the taxable amount. -/
def redditoTassatoIbridoInverso (quotaAssociateNonResidenti : Frazione)
    (giurisdizioniLaConsideranoImponibile : Bool) (reddito tassatoAltrove : Euro) : Euro :=
  if almeno quotaAssociateNonResidenti 50 100 && giurisdizioniLaConsideranoImponibile
  then max 0 (reddito - tassatoAltrove) else 0

/-- @fonte tu_imposte_redditi 198 2
C. 1 does not apply to Italian investment funds of art. 82 c. 9. -/
def applicabile (oicrArt82c9 : Bool) : Bool := !oicrArt82c9

end A198

/-! ## Art. 199 — Disallineamenti da residenza fiscale -/
namespace A199

/-- @fonte tu_imposte_redditi 199 1
Dual resident in another EU State (resident there also under the treaty):
no deduction if deductible there and not offset by dual-inclusion income,
provided the other State does not neutralise the mismatch. -/
def indeducibileUE (residenteAncheUEPerConvenzione deducibileNelloStatoEstero
    compensatoDoppiaInclusione neutralizzatoDallAltroStato : Bool) : Bool :=
  residenteAncheUEPerConvenzione && deducibileNelloStatoEstero &&
  !compensatoDoppiaInclusione && !neutralizzatoDallAltroStato

/-- @fonte tu_imposte_redditi 199 2
Same rule for a taxpayer also resident in a non-EU country. -/
def indeducibileExtraUE (residenteAncheExtraUE deducibileNelPaeseTerzo
    compensatoDoppiaInclusione neutralizzatoDalPaeseTerzo : Bool) : Bool :=
  residenteAncheExtraUE && deducibileNelPaeseTerzo &&
  !compensatoDoppiaInclusione && !neutralizzatoDalPaeseTerzo

/-- @fonte tu_imposte_redditi 199 3
Later dual-inclusion income is excluded from tax «sino a concorrenza
dell'ammontare del componente negativo di reddito la cui deduzione e' stata
negata». Returns (taxable, residual denied amount). -/
def recupero (redditoDoppiaInclusione negatoResiduo : Euro) : Euro × Euro :=
  let e := min (max 0 redditoDoppiaInclusione) negatoResiduo
  (redditoDoppiaInclusione - e, negatoResiduo - e)

end A199

/-! ## Art. 200 — Controlli -/
namespace A200

/-- @fonte tu_imposte_redditi 200 1
Violations of this Capo are assessed by a separate act, preceded «a pena di
nullita'» by a request for clarifications, with reasons, to be answered
«entro il termine di sessanta giorni». -/
def termineChiarimenti : Nat := 60

def attoValido (richiestaChiarimentiNotificata motiviIndicati : Bool) : Bool :=
  richiestaChiarimentiNotificata && motiviIndicati

/-- @fonte tu_imposte_redditi 200 2
The request is served under art. 266 TU adempimenti within the assessment
deadline; at least sixty days must run between the reply (or the expiry of
the reply term) and the deadline, otherwise the deadline «e'
automaticamente prorogato … fino a concorrenza dei sessanta giorni».
Returns the effective deadline. -/
def termineDecadenzaEffettivo (decadenzaOrdinaria dataRispostaOScadenza : Giorno) : Giorno :=
  max decadenzaOrdinaria (dataRispostaOScadenza + 60)

def richiestaTempestiva (dataNotificaRichiesta decadenzaOrdinaria : Giorno) : Bool :=
  dataNotificaRichiesta ≤ decadenzaOrdinaria

theorem proroga : termineDecadenzaEffettivo 100 70 = 130 := by decide

end A200

end LeanLeggi.Codice.ImposteRedditi.ParteC
