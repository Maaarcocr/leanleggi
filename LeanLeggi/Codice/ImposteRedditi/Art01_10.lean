import LeanLeggi.Codice.Base
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), Titolo I, Capo I: artt. 1–10
-/
namespace LeanLeggi.Codice.ImposteRedditi
open LeanLeggi.Codice

/-! ## Art. 1 — Presupposto dell'imposta -/

/-- A single item of income, with its category. -/
structure Reddito where
  categoria : Categoria
  importo : Euro
  inNatura : Bool := false
  deriving Repr

/-- @fonte tu_imposte_redditi 1 1
«Presupposto dell'imposta sul reddito delle persone fisiche e' il possesso di
redditi in denaro o in natura rientranti nelle categorie indicate
nell'articolo 6.» Every `Reddito` has a category by construction, so the
presupposto is possession of at least one. -/
def presupposto (redditi : List Reddito) : Bool := !redditi.isEmpty

/-! ## Art. 2 — Soggetti passivi -/

/-- Facts about a natural person relevant to residence. Hour `h` ranges over
the hours of the tax period. -/
structure FattiResidenza where
  bisestile : Bool
  /-- residence under the civil code (art. 43 c.c.) at hour h -/
  residenzaCivile : Ora → Bool
  /-- «luogo in cui si sviluppano, in via principale, le relazioni personali e
  familiari» is in Italy at hour h -/
  domicilio : Ora → Bool
  /-- physically present in Italy at hour h -/
  presenza : Ora → Bool
  /-- registered in the anagrafe della popolazione residente at hour h -/
  iscrizioneAnagrafe : Ora → Bool
  /-- Italian citizen -/
  cittadinoItaliano : Bool
  /-- removed from the anagrafe and moved abroad -/
  cancellatoETrasferito : Bool
  /-- the destination state is on the list of the decreto ministeriale of c. 3 -/
  destinazioneInListaDM : Bool
  /-- the taxpayer has proved the contrary (rebuts the presumptions) -/
  provaContraria : Bool

/-- @fonte tu_imposte_redditi 2 1
«Soggetti passivi dell'imposta sono le persone fisiche, residenti e non
residenti nel territorio dello Stato.» -/
def soggettoPassivoIrpef (t : TipoSoggetto) : Bool := t == .personaFisica

/-- @fonte tu_imposte_redditi 2 2
First period: resident if for most of the period, counting fractions of a
day, the person has civil-law residence, or domicile, or is present. -/
def residenteRegola (f : FattiResidenza) : Bool :=
  maggiorParte f.bisestile fun h => f.residenzaCivile h || f.domicilio h || f.presenza h

/-- @fonte tu_imposte_redditi 2 2
Third period: «Salvo prova contraria, si presumono altresi' residenti le
persone iscritte per la maggior parte del periodo di imposta nelle anagrafi
della popolazione residente.» -/
def presuntoResidenteAnagrafe (f : FattiResidenza) : Bool :=
  presunzione (maggiorParte f.bisestile f.iscrizioneAnagrafe) f.provaContraria

/-- @fonte tu_imposte_redditi 2 3
«Si considerano altresi' residenti, salvo prova contraria, i cittadini italiani
cancellati dalle anagrafi … e trasferiti in Stati o territori diversi da
quelli individuati con decreto del Ministro …». -/
def presuntoResidenteEstero (f : FattiResidenza) : Bool :=
  presunzione (f.cittadinoItaliano && f.cancellatoETrasferito && !f.destinazioneInListaDM)
    f.provaContraria

/-- Residence for income-tax purposes: art. 2 cc. 2–3 together. -/
def residente (f : FattiResidenza) : Bool :=
  residenteRegola f || presuntoResidenteAnagrafe f || presuntoResidenteEstero f

/-! ## Art. 3 — Base imponibile -/

/-- Exclusions of c. 3 (a)–(g). -/
inductive Esclusione
  | esenteORitenutaImpostaOSostitutiva      -- a)
  | assegnoMantenimentoFigli                  -- b)
  | assegniFamiliari                          -- c)
  | maggiorazioneSociale                      -- d)
  | borsaStudioStranieri                      -- e)
  | marittimiNaviEstere                       -- f) (> 183 days in 12 months)
  | onorariUfficiElettorali                   -- g)
  deriving DecidableEq, Repr

/-- An income item as it enters the base. -/
structure VoceReddito where
  reddito : Reddito
  /-- produced in Italy (for non-residents) -/
  prodottoInItalia : Bool
  /-- listed in art. 19 (separate taxation) and not brought back by its cc. 2–3 -/
  tassazioneSeparata : Bool := false
  esclusione : Option Esclusione := none

/-- @fonte tu_imposte_redditi 3 3
«Sono in ogni caso esclusi dalla base imponibile» items (a)–(g). -/
def escluso (v : VoceReddito) : Bool := v.esclusione.isSome

/-- @fonte tu_imposte_redditi 3 3 b
Child-support allowance: if the court order does not split it, half of the
allowance paid to the spouse «anche per il mantenimento dei figli» is for the
children. Returns the part excluded from the recipient's base. -/
def quotaFigliAssegno (assegno : Euro) (quotaFigliDaProvvedimento : Option Euro) : Euro :=
  quotaFigliDaProvvedimento.getD (assegno / 2)

/-- @fonte tu_imposte_redditi 3 3 f
Seafarers: income from employment of seafarers resident in Italy is excluded
when they were on board «per un periodo superiore a 183 giorni nell'arco di
dodici mesi» of foreign-flag ships other than those of art. 6-ter c. 1 of
D.L. 457/1997 entered in the list of its c. 2. -/
def marittimoEscluso (residenteItalia : Bool) (giorniImbarcoDodiciMesi : Nat)
    (bandieraEstera naveArt6terIscrittaElenco : Bool) : Bool :=
  residenteItalia && giorniImbarcoDodiciMesi > 183 && bandieraEstera && !naveArt6terIscrittaElenco

/-- @fonte tu_imposte_redditi 3 3 b
Child-support allowances are excluded «nella misura in cui risultano da
provvedimenti dell'autorita' giudiziaria»: the excluded amount, given the
allowance received and whether a court order provides for it. -/
def assegnoFigliEscluso (assegno : Euro) (daProvvedimento : Bool) (quotaFigliDaProvvedimento : Option Euro) : Euro :=
  if daProvvedimento then quotaFigliAssegno assegno quotaFigliDaProvvedimento else 0

/-- @fonte tu_imposte_redditi 3 2
Items taxed separately (art. 19) stay out of the reddito complessivo. -/
def concorreAlComplessivo (residente : Bool) (v : VoceReddito) : Bool :=
  !escluso v && !v.tassazioneSeparata && (residente || v.prodottoInItalia)

/-- @fonte tu_imposte_redditi 3 1
«L'imposta si applica sul reddito complessivo del soggetto, formato per i
residenti da tutti i redditi posseduti al netto degli oneri deducibili … e per
i non residenti soltanto da quelli prodotti nel territorio dello Stato.»
The reddito complessivo itself is computed by art. 8; this is the base. -/
def baseImponibile (complessivo oneriDeducibili : Euro) : Euro :=
  max 0 (complessivo - oneriDeducibili)

/-! ## Art. 4 — Coniugi e figli minori -/

/-- Kinds of jointly held source of income. -/
inductive TitoloBene
  /-- comunione legale (c.c. 177 ss.); `quotaDiversa` = share under c.c. 210 -/
  | comunioneLegale (quotaDiversa : Option (Int × Int))
  /-- proceeds of a spouse's separate activity -/
  | attivitaSeparata
  /-- fondo patrimoniale; `art171Unico` = the c.c. 171 case where all goes to
  the surviving or administering spouse -/
  | fondoPatrimoniale (art171Unico : Bool)
  /-- minor's property under legal usufruct; `unGenitore` = only one parent or
  usufruct to one parent -/
  | usufruttoLegale (unGenitore : Bool)

/-- @fonte tu_imposte_redditi 4 1
Share (num, den) of the net income attributed to the person concerned
(a spouse, the spouse carrying on the separate activity, the surviving or
administering spouse, or a parent). -/
def quotaImputata : TitoloBene → Int × Int
  | .comunioneLegale none => (1, 2)
  | .comunioneLegale (some q) => q
  | .attivitaSeparata => (1, 1)
  | .fondoPatrimoniale false => (1, 2)
  | .fondoPatrimoniale true => (1, 1)
  | .usufruttoLegale false => (1, 2)
  | .usufruttoLegale true => (1, 1)

def imputa (netto : Euro) (t : TitoloBene) : Euro :=
  let (n, d) := quotaImputata t; netto * n / d

/-! ## Art. 5 — Redditi prodotti in forma associata -/

/-- @fonte tu_imposte_redditi 5 1
Income of resident società semplici, snc and sas goes to each partner in
proportion to their profit share, whether or not received. -/
def imputazioneSocio (redditoSocieta : Euro) (quotaUtili : Int × Int) : Euro :=
  redditoSocieta * quotaUtili.1 / quotaUtili.2

/-- @fonte tu_imposte_redditi 5 2
Profit shares: as fixed by a qualifying deed dated before the start of the
period; otherwise in proportion to contributions; if contributions are
not determined, equal. Returns the share of partner `i`. -/
def quotaPresunta (n : Nat) (quotaAtto : Option (Int × Int))
    (conferimenti : Option (Euro × Euro)) : Int × Int :=
  match quotaAtto, conferimenti with
  | some q, _ => q
  | none, some (mio, totale) => (mio, totale)
  | none, none => (1, n)

/-- @fonte tu_imposte_redditi 5 3
Assimilations a)–c) and residence of companies d). -/
def equiparazione : TipoSoggetto → (costituitaAllUnanimita oggettoCommerciale : Bool) → TipoSoggetto
  | .societaArmamento, true, _ => .snc
  | .societaArmamento, false, _ => .sas
  | .societaDiFatto, _, true => .snc
  | .societaDiFatto, _, false => .societaSemplice
  | .associazioneProfessionale, _, _ => .societaSemplice
  | t, _, _ => t

/-- @fonte tu_imposte_redditi 5 3 d
A company or association is resident if for most of the period it has in
Italy its registered office, or its place of effective management, or its
ordinary management «in via principale». -/
def societaResidente (bisestile : Bool) (sedeLegale direzioneEffettiva gestioneOrdinaria : Ora → Bool) : Bool :=
  maggiorParte bisestile fun h => sedeLegale h || direzioneEffettiva h || gestioneOrdinaria h

/-- Conditions of art. 5 c. 4 for a family business. -/
structure ImpresaFamiliare where
  /-- a) family members named in a public or authenticated deed dated before the period -/
  attoAnteriore : Bool
  /-- b) the entrepreneur's return states the shares and certifies proportionality -/
  dichiarazioneImprenditore : Bool
  /-- c) each family member certifies continuous and prevailing work -/
  attestazioniFamiliari : Bool

/-- @fonte tu_imposte_redditi 5 4
At most 49% of the entrepreneur's declared income goes to the family members
who worked «in modo continuativo e prevalente», in proportion to their
shares, if conditions a)–c) hold. Returns the total attributable to family
members, given the sum of their shares as a fraction of the business. -/
def quotaFamiliari (i : ImpresaFamiliare) (redditoDichiarato : Euro) (quote : Int × Int) : Euro :=
  if i.attoAnteriore && i.dichiarazioneImprenditore && i.attestazioniFamiliari then
    min (pct redditoDichiarato 49 100) (redditoDichiarato * quote.1 / quote.2)
  else 0

/-- Kinship, for art. 5 c. 5. -/
inductive Legame
  | coniuge | parente (grado : Nat) | affine (grado : Nat)

/-- @fonte tu_imposte_redditi 5 5
«Si intendono per familiari … il coniuge, i parenti entro il terzo grado e gli
affini entro il secondo grado.» -/
def familiare : Legame → Bool
  | .coniuge => true
  | .parente g => g ≤ 3
  | .affine g => g ≤ 2

/-! ## Art. 6 — Classificazione dei redditi -/

/-- @fonte tu_imposte_redditi 6 1
The six categories: `Categoria` in `Base.lean`. -/
def categorie : List Categoria :=
  [.fondiari, .capitale, .lavoroDipendente, .lavoroAutonomo, .impresa, .diversi]

/-- What a substitute receipt replaces. -/
inductive Provento
  | sostitutivo (categoriaSostituita : Categoria)
  | risarcimentoPerditaRedditi (categoriaPersa : Categoria) (daInvaliditaOMorte : Bool)
  | interessiMoratori (categoriaCredito : Categoria)

/-- @fonte tu_imposte_redditi 6 2
Substitute receipts and damages for lost income fall in the category of the
income they replace, except damages for permanent disability or death;
default and deferral interest follows the category of the underlying credit.
`none` = not income under this rule. -/
def categoriaProvento : Provento → Option Categoria
  | .sostitutivo c => some c
  | .risarcimentoPerditaRedditi _ true => none
  | .risarcimentoPerditaRedditi c false => some c
  | .interessiMoratori c => some c

/-- @fonte tu_imposte_redditi 6 3
Income of snc and sas is business income whatever its source. -/
def categoriaPerSoggetto (t : TipoSoggetto) (c : Categoria) : Categoria :=
  if t == .snc || t == .sas then .impresa else c

/-- @fonte tu_imposte_redditi 6 4
Proceeds of unlawful acts fall in the category they would belong to, unless
already seized or confiscated. -/
def illecitoImponibile (classificabile sequestrato : Bool) : Bool :=
  classificabile && !sequestrato

/-- Stage of criminal proceedings for art. 6 c. 5. -/
inductive StatoProcedimento
  | nessuno
  | azionePenaleODecretoGiudizio          -- action brought, or decree ordering trial (424 c.p.p.)
  | nonLuogoPrescrizione                  -- 425 c.p.p. based on 157 c.p.
  | assoluzione530 | nonLuogoAltro425 | nonDoversiProcedere529

/-- @fonte tu_imposte_redditi 6 5
Costs directly used for a non-negligent crime are not deductible once the
prosecution has started (or on the listed decisions); a final acquittal or
the listed decisions give a refund of the extra tax and interest.
Returns (deductible?, refund due?). -/
def costiDaReato : StatoProcedimento → Bool × Bool
  | .nessuno => (true, false)
  | .azionePenaleODecretoGiudizio => (false, false)
  | .nonLuogoPrescrizione => (false, false)
  | .assoluzione530 | .nonLuogoAltro425 | .nonDoversiProcedere529 => (false, true)

/-! ## Art. 7 — Periodo di imposta -/

/-- @fonte tu_imposte_redditi 7 1
Tax is due by calendar year, each an autonomous obligation, save art. 8 c. 3
(loss carry-forward) and art. 11 c. 5 (credit carry-forward). -/
def periodo (anno : Anno) : Anno := anno

/-- @fonte tu_imposte_redditi 7 2
Allocation of income to a period follows the rules of its category; this is
a pure reference, realised by each category's `imputazione`. -/
def imputazioneSecondoCategoria : Unit := ()

/-- @fonte tu_imposte_redditi 7 3
On death, income attributable on a cash basis and received by heirs or
legatees is taxed separately on them (artt. 21, 23), save art. 19 c. 3. -/
def tassazioneSeparataEredi (percettoDaErede imputabilePerCassa : Bool) : Bool :=
  percettoDaErede && imputabilePerCassa

/-! ## Art. 8 — Determinazione del reddito complessivo -/

/-- @fonte tu_imposte_redditi 8 1
Sum of the income of each category, minus losses from arts and professions;
fees not deductible under art. 71 do not count for the recipient. -/
def redditoComplessivo (redditiPerCategoria : List Euro) (perditeProfessionali compensiArt71 : Euro) : Euro :=
  redditiPerCategoria.foldl (· + ·) 0 - perditeProfessionali - compensiArt71

/-- @fonte tu_imposte_redditi 8 2
Partnership losses go to partners in the art. 5 proportion; for an sas,
losses beyond the share capital go only to the general partners. Returns the
loss attributed to one partner. -/
def perditaSocio (perdita capitale : Euro) (quota : Int × Int) (accomandatario : Bool)
    (quotaAccomandatari : Int × Int) : Euro :=
  let entro := min perdita capitale
  let oltre := perdita - entro
  entro * quota.1 / quota.2 + (if accomandatario then oltre * quotaAccomandatari.1 / quotaAccomandatari.2 else 0)

/-- @fonte tu_imposte_redditi 8 3
Business losses are set against the income of the same kind in the same
period and, for the rest, in later periods, up to 80% of that income
(«in misura non superiore all'80 per cento dei relativi redditi»), or up to
all of it for losses of the first three periods of a new activity (art. 93
c. 2, recalled by the second period); for snc and sas only, no carry-forward
when art. 93 c. 3 applies (majority of votes transferred and main activity
changed: `snc_sasCambioControlloEAttivita`).
Returns (loss used this period, loss carried forward). -/
def riportoPerdite (perditaPregressa redditoPeriodo : Euro)
    (primiTrePeriodiNuovaAttivita : Bool := false)
    (snc_sasCambioControlloEAttivita : Bool := false) : Euro × Euro :=
  -- art. 93 c. 2 (recalled by the second period): losses of the first three
  -- periods of a new productive activity are usable up to the whole income
  let limite := if primiTrePeriodiNuovaAttivita then redditoPeriodo else pct redditoPeriodo 80 100
  let usabile := if snc_sasCambioControlloEAttivita then 0 else min perditaPregressa (max 0 limite)
  (usabile, perditaPregressa - usabile)

/-! ## Art. 9 — Determinazione dei redditi e delle perdite -/

/-- @fonte tu_imposte_redditi 9 1
Income and losses are determined per category, as the net result of all
sources in that category. -/
def risultatoCategoria (cespiti : List Euro) : Euro := cespiti.foldl (· + ·) 0

/-- @fonte tu_imposte_redditi 9 2
Foreign-currency amounts at the exchange rate of the day received or paid
(or the closest previous day, or else that month's rate). Rates are given as
euro cents per unit ×10,000. -/
def inEuro (importo : Int) (cambioGiorno cambioPrecedente cambioMese : Option Int) : Option Euro :=
  (cambioGiorno <|> cambioPrecedente <|> cambioMese).map fun r => importo * r / 10000

/-- How a security is traded, for art. 9 c. 4. -/
inductive Titolo
  | quotato (prezziUltimoMese : List Euro)
  | partecipazioneNonQuotata (patrimonioNetto : Euro) (quota : Int × Int)
  | partecipazioneNuovaCostituzione (conferimenti : Euro) (quota : Int × Int)
  | altro (valoreComparativo : Euro)

/-- @fonte tu_imposte_redditi 9 4
Normal value of securities: a) average of the last month's prices; b) pro
rata of net equity (or of contributions for new entities); c) by comparison. -/
def valoreNormaleTitolo : Titolo → Euro
  | .quotato ps => if ps.isEmpty then 0 else ps.foldl (· + ·) 0 / ps.length
  | .partecipazioneNonQuotata pn q => pn * q.1 / q.2
  | .partecipazioneNuovaCostituzione c q => c * q.1 / q.2
  | .altro v => v

/-- @fonte tu_imposte_redditi 9 3
Normal value of other goods and services: «il prezzo o corrispettivo
mediamente praticato … in condizioni di libera concorrenza»; looked up in the
supplier's price lists, else chamber-of-commerce lists and professional
tariffs; for price-controlled goods, the measures in force.
@parziale the market average is an input, not computed -/
def valoreNormale (prezzoAmministrato listinoFornitore listinoCamera mediaMercato : Option Euro) : Option Euro :=
  prezzoAmministrato <|> listinoFornitore <|> listinoCamera <|> mediaMercato

/-- @fonte tu_imposte_redditi 9 2
Contributions in kind and contributions to companies are valued at normal
value; for a proportional contribution against listed shares, not below the
listed normal value of c. 4 a). -/
def corrispettivoConferimento (valoreNormaleBeni : Euro) (titoliQuotatiProporzionale : Option Euro) : Euro :=
  match titoliQuotatiProporzionale with
  | some v => max valoreNormaleBeni v
  | none => valoreNormaleBeni

/-- @fonte tu_imposte_redditi 9 5
Rules on sales for consideration also cover onerous acts creating or
transferring rights in rem of enjoyment, and contributions to companies. -/
inductive AttoOneroso | cessione | dirittoRealeGodimento | conferimento
def trattatoComeCessione (_ : AttoOneroso) : Bool := true

/-! ## Art. 10 — Oneri deducibili -/

/-- The deductible charges of art. 10 c. 1, letters a)–u). -/
inductive Onere
  | a_oneriImmobili | b_speseMedicheDisabili | c_assegniConiuge | d_assegniTestamentoAlimenti
  | e_sommeRestituite | f_contributiPrevidenziali | g_maggiorazioneContributiva
  | h_previdenzaComplementare | i_fondiSanitari | l_ufficiElettorali | m_ong
  | n_indennitaAvviamento | o_istitutoClero | p_confessioni | q_comunitaEbraiche
  | r_adozione | s_patrocinioStato | t_universitaRicerca | u_riscattoLaurea
  deriving DecidableEq, Repr

/-- A charge paid in the year. -/
structure OnereSostenuto where
  tipo : Onere
  importo : Euro
  /-- already deductible in computing a single income -/
  giaDedottoNelReddito : Bool := false
  /-- for c): the part the court order assigns to the children, if stated -/
  quotaFigli : Option Euro := none
  /-- for f): paid for a domestic or care worker (c. 2) -/
  addettoServiziDomestici : Bool := false

/-- @fonte tu_imposte_redditi 10 1
Deductible amount of one charge, with the caps of the text:
c) excludes the children's part (half if the order is silent); g) 50%;
i) up to 3,615.20 euro (shared with art. 53 c. 2 a) contributions);
m) up to 2% of declared income; o) up to 1,032.91 euro; r) 50%.
For h), p), q) the caps are set in other laws («nei limiti … ivi previsti»).
@parziale h), p), q) caps are external inputs; e) carry-forward via `restituzioniNonDedotte` -/
def deducibile (complessivo : Euro) (contributiSanitariArt53 : Euro) (o : OnereSostenuto) : Euro :=
  if o.giaDedottoNelReddito then 0 else
  match o.tipo with
  | .c_assegniConiuge => o.importo - o.quotaFigli.getD (o.importo / 2)
  | .g_maggiorazioneContributiva => pct o.importo 50 100
  | .i_fondiSanitari => max 0 (min o.importo (361520 - contributiSanitariArt53))
  | .m_ong => min o.importo (pct complessivo 2 100)
  | .o_istitutoClero => min o.importo 103291
  | .r_adozione => pct o.importo 50 100
  | .f_contributiPrevidenziali => if o.addettoServiziDomestici then min o.importo 154937 else o.importo
  | _ => o.importo

/-- @fonte tu_imposte_redditi 10 1 e
Repaid sums not deducted in the year of repayment can be deducted in later
years, or refunded. Returns (deducted now, carried forward). -/
def restituzioniNonDedotte (restituito capienza : Euro) : Euro × Euro :=
  (min restituito capienza, max 0 (restituito - capienza))

/-- @fonte tu_imposte_redditi 10 2
Medical expenses b) are deductible also for the relatives of art. 433 c.c.;
f) contributions for those relatives only if dependants; domestic workers'
contributions up to 1,549.37 euro (applied in `deducibile`).
The unnumbered sentence about c. 1 e) («Le somme … se assoggettate a ritenuta,
sono restituite al netto della ritenuta subita e non costituiscono oneri
deducibili») is the lost comma 3 (finding E02). -/
def deducibilePerFamiliare (tipo : Onere) (familiare433 aCarico : Bool) : Bool :=
  match tipo with
  | .b_speseMedicheDisabili => familiare433
  | .f_contributiPrevidenziali => familiare433 && aCarico
  | _ => false

/-- @fonte tu_imposte_redditi 10 2
Unnumbered «3» printed inside c. 2 (see E02): «Le somme di cui al comma 1,
lettera e), se assoggettate a ritenuta, sono restituite al netto della
ritenuta subita e non costituiscono oneri deducibili.» Returns (amount to be
repaid, deductible amount): when withholding was applied, the repayment is
net of it and nothing is deductible; otherwise the gross is repaid and
deductible under c. 1 e). -/
def sommaRestituitaDeducibile (lordo ritenuta : Euro) : Euro × Euro :=
  if ritenuta > 0 then (lordo - ritenuta, 0) else (lordo, lordo)

/-- @fonte tu_imposte_redditi 10 4
Charges l), m), n) borne by a società semplice are deducted by the partners
in the art. 5 proportion. -/
def onereSocietaSemplice (importo : Euro) (quota : Int × Int) : Euro := importo * quota.1 / quota.2

/-- @fonte tu_imposte_redditi 10 5
Main home: deduction up to the cadastral rent of the home and appurtenances,
pro rata of the months of use and of the ownership share. Pertinenze and
abitazione principale are defined in the same comma; a permanent move into
a care home does not change the main home if it is not let. -/
def deduzioneAbitazionePrincipale (redditoAbitazione rendita : Euro) (giorni giorniAnno : Int)
    (quota : Int × Int) : Euro :=
  min redditoAbitazione (rendita * giorni / giorniAnno * quota.1 / quota.2)

def abitazionePrincipale (posseduta dimoraAbitualeOFamiliari ricoveroPermanente locata : Bool) : Bool :=
  posseduta && (dimoraAbitualeOFamiliari || (ricoveroPermanente && !locata))

/-- @fonte tu_imposte_redditi 10 6
Contributions whose payment is suspended for a public calamity stay
deductible in the year of suspension and are not deducted again when paid. -/
def deducibileAlVersamento (giaDedottoInSospensione : Bool) : Bool := !giaDedottoInSospensione

end LeanLeggi.Codice.ImposteRedditi
