import LeanLeggi.Codice.ImposteRedditi.CollegamentiA
import LeanLeggi.Codice.ImposteRedditi.Art081_093
import LeanLeggi.Codice.ImposteRedditi.Art109_110
import LeanLeggi.Codice.ImposteRedditi.Art119_125
import LeanLeggi.Codice.ImposteRedditi.Art137_148
import LeanLeggi.Codice.ImposteRedditi.Art149_156
import LeanLeggi.Codice.ImposteRedditi.Art172
import LeanLeggi.Codice.ImposteRedditi.Art191_200
/-!
# TU imposte sui redditi: links inside the act, artt. 81–200 (IRES)

Wired variants of the IRES encodings (`ParteB`) that took another
provision's result as a parameter. Conventions as in `CollegamentiA`.
-/
namespace LeanLeggi.Codice.ImposteRedditi.Collegamenti
set_option linter.constructorNameAsVariable false
open LeanLeggi.Codice
open LeanLeggi.Codice.ImposteRedditi.ParteB (SoggettoIres)

/-! ## Artt. 82 c. 7, 137 c. 3 ← art. 5 c. 5: family votes and holdings -/

/-- Votes or holdings of a relative, with the kinship. -/
abbrev QuotaFamiliare := Legame × Nat

/-- @fonte tu_imposte_redditi 82 7
«i familiari di cui all'articolo 5, comma 5»: only the spouse, relatives up
to the third degree and in-laws up to the second count.
@collega tu_imposte_redditi 5 5 -/
def soloFamiliariArt5c5 (xs : List QuotaFamiliare) : List Nat :=
  (xs.filter fun x => familiare x.1).map (·.2)

/-- @fonte tu_imposte_redditi 82 7
@collega tu_imposte_redditi 5 5 -/
def votiPersonaFisicaC (votiPropri : Nat) (parenti : List QuotaFamiliare) : Nat :=
  ParteB.A82.votiPersonaFisica votiPropri (soloFamiliariArt5c5 parenti)

theorem votiPersonaFisicaC_eq (v : Nat) (ps : List QuotaFamiliare) :
    votiPersonaFisicaC v ps = ParteB.A82.votiPersonaFisica v (soloFamiliariArt5c5 ps) := rfl

/-- A cousin (fourth degree) does not count; a brother-in-law (second
degree affinity) does. -/
theorem votiPersonaFisicaC_esempio :
    votiPersonaFisicaC 30 [(.parente 4, 25), (.affine 2, 10), (.coniuge, 15)] = 55 := by decide

/-- @fonte tu_imposte_redditi 137 3
@collega tu_imposte_redditi 5 5 -/
def partecipazioneFamiliareC (propria : Nat) (parenti : List QuotaFamiliare) : Nat :=
  ParteB.A137.partecipazioneFamiliare propria (soloFamiliariArt5c5 parenti)

theorem partecipazioneFamiliareC_eq (p : Nat) (ps : List QuotaFamiliare) :
    partecipazioneFamiliareC p ps = ParteB.A137.partecipazioneFamiliare p (soloFamiliariArt5c5 ps) := rfl

/-! ## Art. 85 c. 1 ← artt. 89, 93 -/

/-- @fonte tu_imposte_redditi 85 1
The two links between periods, computed by art. 89 (excess of credits,
withholdings and advances over the tax, as carried forward) and art. 93 c. 1
(loss left after the 80 % use).
@collega tu_imposte_redditi 89 1
@collega tu_imposte_redditi 93 1 -/
def collegamentoPeriodiC (creditiEsteri ritenute acconti impostaDovuta : Euro)
    (scelta : ParteB.A89.Scelta) (perditaPregressa reddito : Euro) : ParteB.A85.CollegamentoPeriodi :=
  ⟨(ParteB.A89.destinazione (ParteB.A89.eccedenza creditiEsteri ritenute acconti impostaDovuta) scelta).1,
   (ParteB.A93.utilizzo perditaPregressa reddito).2⟩

theorem collegamentoPeriodiC_esempio :
    let c := collegamentoPeriodiC 0 300 500 600 .riporto 1000 1000
    c.eccedenzaRiportataArt89 = 200 ∧ c.perditeRiportateArt93 = 200 := by decide

/-! ## Art. 86 c. 1 ↔ art. 93 c. 1: the rate behind «l'imposta corrispondente» -/

/-- @fonte tu_imposte_redditi 93 1
«in misura tale che l'imposta corrispondente al reddito imponibile risulti
compensata da eventuali crediti»: the income to leave untouched is the one
whose art. 86 tax equals the credits.
@collega tu_imposte_redditi 86 1 -/
def utilizzoPerCreditiC (differenza reddito crediti : Euro) : Euro :=
  let redditoDaLasciare := crediti * ParteB.aliquotaIres.2 / ParteB.aliquotaIres.1
  min differenza (max 0 (reddito - redditoDaLasciare))

theorem utilizzoPerCreditiC_eq (d r c : Euro) :
    utilizzoPerCreditiC d r c = ParteB.A93.utilizzoPerCrediti d r c := rfl

/-- The income left by `utilizzoPerCrediti` bears an art. 86 tax that covers the
credits, to the cent: with 2,400 of credits, 10,000 of income stays and its
24 % tax is 2,400. -/
theorem utilizzoPerCrediti_coerente :
    ParteB.A93.utilizzoPerCrediti 1000000 1500000 240000 = 500000 ∧
    ParteB.A86.imposta (1500000 - 500000) = 240000 := by decide

/-! ## Art. 87 ← art. 14 c. 1 u), dd) -/

/-- @fonte tu_imposte_redditi 87 1
@fonte tu_imposte_redditi 87 2
19 % of «l'onere di cui all'articolo 14, comma 1, lettera u)» (donations to
amateur sports clubs, at most 1,500 euro a period) and «… lettera dd)» (gifts
to the fund for government bonds), each as art. 14 defines it.
@collega tu_imposte_redditi 14 1 u
@collega tu_imposte_redditi 14 1 dd -/
def detrazioneIresC (impostaLorda erogazioniSportive erogazioniFondoTitoli : Euro) : Euro :=
  ParteB.A87.detrazione impostaLorda (ParteA.onereU erogazioniSportive) (ParteA.onereDD erogazioniFondoTitoli)

theorem detrazioneIresC_eq (l u dd : Euro) :
    detrazioneIresC l u dd = ParteB.A87.detrazione l (ParteA.onereU u) (ParteA.onereDD dd) := rfl

/-- 5,000 euro given to a sports club: only the 1,500 of art. 14 c. 1 u)
count, so the IRES detrazione is 285 euro, not 950. -/
theorem detrazioneIresC_tetto :
    detrazioneIresC 1000000 500000 0 = 1000000 - 28500 ∧
    ParteB.A87.detrazione 1000000 500000 0 = 1000000 - 95000 := by decide

/-! ## Art. 95 c. 1 ← art. 94 c. 1 -/

/-- @fonte tu_imposte_redditi 95 1 a
Gains on business assets «diversi da quelli … di cui all'articolo 94, comma 1»:
a good is an art. 94 good when its sale or damage gives a revenue there.
@collega tu_imposte_redditi 94 1 -/
def beneRicavoArt94 (v : Option ParteB.A94.Voce) : Bool := (v.map ParteB.A94.ricavo).getD false

/-- @fonte tu_imposte_redditi 95 1 a
@collega tu_imposte_redditi 94 1 -/
def plusvalenzaRilevanteC (v : Option ParteB.A94.Voce) (r : ParteB.A95.Realizzo) : Bool :=
  ParteB.A95.plusvalenzaRilevante (beneRicavoArt94 v) r

theorem plusvalenzaRilevanteC_eq (v : Option ParteB.A94.Voce) (r : ParteB.A95.Realizzo) :
    plusvalenzaRilevanteC v r = ParteB.A95.plusvalenzaRilevante (beneRicavoArt94 v) r := rfl

/-- Shares held as financial fixed assets are not art. 94 c) goods, so their
sale gives a gain; trading shares give revenue. -/
theorem plusvalenzaRilevanteC_partecipazioni :
    plusvalenzaRilevanteC (some (.c_partecipazioni true false false)) .a_cessioneOnerosa = true ∧
    plusvalenzaRilevanteC (some (.c_partecipazioni false false false)) .a_cessioneOnerosa = false := by
  decide

/-! ## Art. 96 c. 4 ← art. 46 c. 2 a) -/

/-- @fonte tu_imposte_redditi 96 4
«strumenti finanziari similari alle azioni ai sensi dell'articolo 46, comma 2,
lettera a)».
@collega tu_imposte_redditi 46 2 a -/
def esenzioneEstesaC (remunerazioneTotalmentePartecipativa emittenteEstero indeducibileEstero : Bool)
    (p : ParteB.A96.Partecipazione) : Bool :=
  ParteB.A96.esenzioneEstesa
    (ParteA.similareAzioni remunerazioneTotalmentePartecipativa emittenteEstero indeducibileEstero)
    (requisitiArt96abcd p)

theorem esenzioneEstesaC_eq (a b c : Bool) (p : ParteB.A96.Partecipazione) :
    esenzioneEstesaC a b c p =
      ParteB.A96.esenzioneEstesa (ParteA.similareAzioni a b c) (requisitiArt96abcd p) := rfl

/-- Art. 94 c. 1 c) has its own rendering of the art. 46 c. 2 test for foreign
issuers (`A94.similareArt46`); for an instrument whose remuneration is all
participating, the two agree. -/
theorem similare_94_46_coerenti (estero indeducibile : Bool) :
    ParteB.A94.similareArt46 estero indeducibile = ParteA.similareAzioni true estero indeducibile := by
  cases estero <;> cases indeducibile <;> rfl

/-! ## Art. 97 c. 3 a) ← artt. 94 c. 1 f), 95 c. 1 b) -/

/-- The damaged good, for art. 97 c. 3 a). -/
inductive BeneDanneggiato
  /-- a good of the business, with its art. 94 classification if any -/
  | beneImpresa (v : Option ParteB.A94.Voce)
  /-- any other damage (not to a good of the business) -/
  | altro

/-- @fonte tu_imposte_redditi 97 3 a
«danni diversi da quelli considerati all'articolo 94, comma 1, lettera f) e
all'articolo 95, comma 1, lettera b)»: damage to an art. 94 good is a revenue
(94 f)), damage to another business good a realised gain (95 c. 1 b)).
@collega tu_imposte_redditi 94 1 f
@collega tu_imposte_redditi 95 1 b -/
def risarcimentoAltriDanniC (b : BeneDanneggiato) (importo : Euro) : Euro :=
  match b with
  | .beneImpresa v =>
      ParteB.A97.risarcimentoAltriDanni (ParteB.A94.ricavo (.f_indennita (beneRicavoArt94 v)))
        (plusvalenzaRilevanteC v .b_risarcimento) importo
  | .altro => ParteB.A97.risarcimentoAltriDanni false false importo

/-- Every damage to a good of the business falls under 94 f) or 95 c. 1 b),
so c. 3 a) only ever reaches damages that are not to business goods. -/
theorem risarcimento_beni_impresa_mai_sopravvenienza (v : Option ParteB.A94.Voce) (x : Euro) :
    risarcimentoAltriDanniC (.beneImpresa v) x = 0 := by
  simp only [risarcimentoAltriDanniC, ParteB.A97.risarcimentoAltriDanni, ParteB.A94.ricavo,
    plusvalenzaRilevanteC, ParteB.A95.plusvalenzaRilevante]
  have h : (ParteB.A95.Realizzo.b_risarcimento != ParteB.A95.Realizzo.nessuno) = true := by decide
  simp only [h]
  cases beneRicavoArt94 v <;> rfl

/-! ## Art. 102 c. 4 ← art. 102 cc. 1–3 -/

/-- @fonte tu_imposte_redditi 102 4
Completed-contract firms value at cost; the others by cc. 1–3.
@collega tu_imposte_redditi 102 1
@collega tu_imposte_redditi 102 2 -/
def valoreCommessaCompletataC (commessaCompletataInBilancio : Bool) (costo corrispettivoParteEseguita
    maggiorazioniRichieste corrispettiviSAL liquidatiDefinitivamente : Euro) (maggiorazioneDefinitiva : Option Euro) :
    Euro :=
  ParteB.A102.valoreCommessaCompletata commessaCompletataInBilancio costo
    (ParteB.A102.rimanenzaFinale corrispettivoParteEseguita maggiorazioniRichieste corrispettiviSAL
      liquidatiDefinitivamente maggiorazioneDefinitiva)

/-! ## Art. 104 c. 1 ← art. 109 c. 1 -/

/-- @fonte tu_imposte_redditi 104 1
Employment costs with the welfare gifts «salvo il disposto dell'articolo 109,
comma 1»: their cap is 5 per mille of the employment costs «risultante dalla
dichiarazione», taken here as the pay (the costs other than those gifts).
@collega tu_imposte_redditi 109 1 -/
def speseLavoroC (retribuzioni liberalita : Euro) (liberalitaUtilitaSociale : Bool) : Euro :=
  ParteB.A104.speseLavoro retribuzioni liberalita liberalitaUtilitaSociale
    (ParteB.A109.utilitaSociale liberalita retribuzioni)

theorem speseLavoroC_eq (r l : Euro) (u : Bool) :
    speseLavoroC r l u =
      ParteB.A104.speseLavoro r l u (ParteB.A109.utilitaSociale l r) := rfl

/-- Art. 104 c. 1: the employment costs «comprendono anche quelle sostenute …
a titolo di liberalita' a favore dei lavoratori, salvo il disposto
dell'articolo 109, comma 1». Art. 109 c. 1: those gifts are deductible «per un
ammontare complessivo non superiore al 5 per mille dell'ammontare delle spese
per prestazioni di lavoro dipendente risultante dalla dichiarazione».

The base of the art. 109 cap is the result of art. 104 c. 1, which contains
the capped gifts: the two provisions define each other. Taking the base with
or without the gifts gives different deductions: with pay of 1,000,000 euro
and 10,000 of gifts, the cap is 5,000 euro on the pay alone and 5,025 on pay
plus the deducted gifts (a fixed point the text does not select). -/
theorem anomalia_104_109_base_circolare :
    ParteB.A109.utilitaSociale 1000000 100000000 = 500000 ∧
    ParteB.A109.utilitaSociale 1000000 (speseLavoroC 100000000 1000000 true) = 502500 ∧
    speseLavoroC 100000000 1000000 true = 100500000 := by decide

/-! ## Art. 104 c. 2 ← art. 53 c. 6 c) -/

/-- @fonte tu_imposte_redditi 104 2
Rent and upkeep of buildings let to employees «per un importo non superiore a
quello che costituisce reddito per i dipendenti stessi a norma dell'articolo
53, comma 6, lettera c)».
@collega tu_imposte_redditi 53 6 c -/
def deducibileStrutturaC (s : ParteB.A104.Struttura) (spesa renditaPiuSpese corrisposto : Euro)
    (obbligoDimora : Bool) (anniDalTrasferimento : Option Nat) : Euro :=
  ParteB.A104.deducibileStruttura s spesa (ParteA.valoreFabbricatoConcesso renditaPiuSpese corrisposto obbligoDimora)
    anniDalTrasferimento

theorem deducibileStrutturaC_eq (s : ParteB.A104.Struttura) (sp r c : Euro) (o : Bool) (a : Option Nat) :
    deducibileStrutturaC s sp r c o a =
      ParteB.A104.deducibileStruttura s sp (ParteA.valoreFabbricatoConcesso r c o) a := rfl

/-- A flat whose rent and costs are 12,000 euro, let free to an employee who
must live there: the employee is taxed on 30 % (3,600) and the employer
deducts the same 3,600. -/
theorem deducibileStrutturaC_esempio :
    deducibileStrutturaC .fabbricatoDipendenti 1200000 1200000 0 true none = 360000 := by decide

/-! ## Art. 110 c. 1 ← artt. 94, 96 -/

/-- @fonte tu_imposte_redditi 110 1
Losses on goods «diversi da quelli indicati negli articoli 94 e 96»: the art.
94 test by its classification, the art. 96 test by its requirements a)–d)
for a holding of an admitted entity.
@collega tu_imposte_redditi 94 1
@collega tu_imposte_redditi 96 1 -/
def minusvalenzaDeducibileC (v : Option ParteB.A94.Voce) (pex : Option ParteB.A96.Partecipazione)
    (r : ParteB.A95.Realizzo) (minus : Euro) : Euro :=
  ParteB.A110.minusvalenzaDeducibile (beneRicavoArt94 v)
    ((pex.map fun p => p.soggettoAmmesso && requisitiArt96abcd p).getD false) r minus

/-! ## Art. 119 cc. 1–2 ← art. 94 -/

/-- @fonte tu_imposte_redditi 119 1 c
«diversi da quelli di cui all'articolo 94, comma 1, lettere a), b) ed e)».
Letter e) covers only bonds and mass securities «che non costituiscono
immobilizzazioni finanziarie»: bonds held as financial fixed assets are not
art. 94 c. 1 e) goods.
@collega tu_imposte_redditi 94 1 -/
def beneArt94abe (v : Option ParteB.A94.Voce) : Bool :=
  match v with
  | some .a_beniMerce | some .b_materiePrime => true
  | some (.e_obbligazioni imm) => !imm
  | _ => false

example : beneArt94abe (some (.e_obbligazioni true)) = false := rfl
example : beneArt94abe (some (.e_obbligazioni false)) = true := rfl

/-- @fonte tu_imposte_redditi 119 1 c
@collega tu_imposte_redditi 94 1 -/
def costoFiscaleC (b : ParteB.A119.Bene) (c : ParteB.A119.Costo) (v : Option ParteB.A94.Voce)
    (includeCostiIndiretti : Bool) : Euro :=
  ParteB.A119.costoFiscale b c (beneArt94abe v) includeCostiIndiretti

/-- @fonte tu_imposte_redditi 119 2 a
IAS adopters: shares that are fixed assets «ai sensi dell'articolo 94, comma
4» (instruments not held for trading).
@collega tu_imposte_redditi 94 4 -/
def valutazioneAzioniIrrilevanteC (ias detenutoPerNegoziazione : Bool) : Bool :=
  ParteB.A119.valutazioneAzioniIrrilevante ias
    (ParteB.A94.immobilizzazioneFinanziaria true false detenutoPerNegoziazione)

theorem valutazioneAzioniIrrilevanteC_eq (i n : Bool) :
    valutazioneAzioniIrrilevanteC i n =
      ParteB.A119.valutazioneAzioniIrrilevante i (ParteB.A94.immobilizzazioneFinanziaria true false n) := rfl

/-! ## Art. 125 c. 2 ← artt. 69 c. 2, 70 c. 1 -/

/-- @fonte tu_imposte_redditi 125 2
The IRPEF shares of art. 69 c. 2 (gains exempt for 41.86 %, so 58.14 %
taxable) and art. 70 c. 1 (dividends count for 58.14 %).
@collega tu_imposte_redditi 69 2
@collega tu_imposte_redditi 70 1 -/
def quotaArt69c2 : ParteB.Quota := (10000 - 4186, 10000)
def quotaArt70 : ParteB.Quota := (5814, 10000)

/-- @fonte tu_imposte_redditi 125 2
@collega tu_imposte_redditi 69 2
@collega tu_imposte_redditi 70 1 -/
def quotaImponibileSocioPFC (plusvalenzaArt96 dividendo : Euro) : Euro :=
  ParteB.A125.quotaImponibileSocioPF plusvalenzaArt96 dividendo quotaArt69c2 quotaArt70

theorem quotaImponibileSocioPFC_eq (p d : Euro) :
    quotaImponibileSocioPFC p d = ParteB.A125.quotaImponibileSocioPF p d quotaArt69c2 quotaArt70 := rfl

/-- The dividend share is exactly art. 70; the gain share differs from art. 69
c. 2 (which subtracts the truncated 41.86 %) by at most one cent. -/
theorem quotaImponibileSocioPFC_coerente (d : Euro) :
    quotaImponibileSocioPFC 0 d = ParteA.dividendoImpresa d ∧
    quotaImponibileSocioPFC 1 0 + 1 = ParteA.plusvalenzaPexImponibile 1 := by
  constructor
  · simp [quotaImponibileSocioPFC, ParteB.A125.quotaImponibileSocioPF, ParteB.applicaQuota, quotaArt69c2,
      quotaArt70, ParteA.dividendoImpresa, pct]
  · decide

/-! ## Art. 141 c. 1 b) 4) ← art. 101 c. 5 -/

/-- @fonte tu_imposte_redditi 141 1 b
Inventories «non superiore al valore normale … dell'articolo 101, comma 5»:
the whole quantity at the average normal value of the last month.
@collega tu_imposte_redditi 101 5 -/
def rimanenzeRiconosciuteC (valoreBilancio : Euro) (quantita : Int) (valoreNormaleMedioUltimoMese : Euro) : Euro :=
  ParteB.A141.rimanenzeRiconosciute valoreBilancio (quantita * valoreNormaleMedioUltimoMese)

/-! ## Art. 149 c. 2 ← art. 25 -/

/-- @fonte tu_imposte_redditi 149 2
«si considerano prodotti nel territorio dello Stato i redditi indicati
nell'articolo 25».
@collega tu_imposte_redditi 25 1 -/
def concorreC (importo : Euro) (k : ParteA.RedditoNR) (esente ritenuta impresaSO : Bool) : Bool :=
  ParteB.A149.concorre ⟨importo, ParteA.prodottoInItalia k, esente, ritenuta, impresaSO⟩

/-! ## Art. 152 c. 3 ← art. 74 cc. 1, 4 -/

/-- @fonte tu_imposte_redditi 152 3
The non-commercial entity's business assets, identified by art. 74 c. 1
(art. 94 a)–b) goods, instrumental goods, business receivables, goods in the
inventory; art. 45 c. 2 property only if in the inventory). Art. 74 c. 4,
also named by art. 152 c. 3, only sets the recognised cost of instrumental
goods moved from the personal estate; this Boolean test does not compute it,
so that link stays open.
@collega tu_imposte_redditi 74 1 -/
def beniRelativiImpresaC (v : Option ParteB.A94.Voce) (strumentale credito inInventario : Bool)
    (immobile : Option (Bool × Bool × ParteB.A104.Struttura × Option Nat)) : Bool :=
  ParteB.A152.beniRelativiImpresa (beneRelativoImpresaIndividualeC v strumentale credito inInventario immobile)

/-! ## Art. 184 c. 10 ← art. 150 -/

/-- @fonte tu_imposte_redditi 184 10
The exempt PE's income «valgono i criteri di cui all'articolo 150»: art. 150
c. 1 (separate statement with certain date) and cc. 2–3 (arm's length).
`none` when the statement lacks a certain date.
@collega tu_imposte_redditi 150 1
@collega tu_imposte_redditi 150 3 -/
def redditoPESeparatoC (utiliAttribuibili variazioniFiscali redditoArmLength : Euro)
    (rendicontoConDataCerta diminuzioneAmmessa : Bool) : Option Euro :=
  (ParteB.A150.redditoPE utiliAttribuibili variazioniFiscali rendicontoConDataCerta).map fun r =>
    ParteB.A184.redditoPESeparato (ParteB.A150.redditoConDealing r redditoArmLength diminuzioneAmmessa)

/-! ## Art. 191 c. 1 ← art. 172 c. 7 -/

/-- @fonte tu_imposte_redditi 191 1
«alle condizioni e nei limiti di cui all'articolo 172, comma 7».
@collega tu_imposte_redditi 172 7 -/
def perditeAmmesseC (operazioneArt188ab : Bool) (p : ParteB.A172.Perdite) (attivoSO passivoSO pnComplessivo : Euro) :
    Euro :=
  ParteC.A191.perditeAmmesse operazioneArt188ab (ParteB.A172.perditeRiportabili p) attivoSO passivoSO pnComplessivo

theorem perditeAmmesseC_eq (o : Bool) (p : ParteB.A172.Perdite) (a b c : Euro) :
    perditeAmmesseC o p a b c = ParteC.A191.perditeAmmesse o (ParteB.A172.perditeRiportabili p) a b c := rfl

/-! ## Art. 193 c. 6 ← art. 93 cc. 1–2 -/

/-- @fonte tu_imposte_redditi 193 6
«con applicazione del limite di cui all'articolo 93, comma 1»: the share of a
period's income that carried-forward losses may offset (80 %; all of it in
the first three periods of a new activity, art. 93 c. 2).
@collega tu_imposte_redditi 93 1
@collega tu_imposte_redditi 93 2 -/
def limiteArt93 (periodo : Nat) (nuovaAttivita : Bool) (reddito : Euro) : Euro :=
  (ParteB.A93.utilizzoStartUp periodo nuovaAttivita reddito reddito).1

/-- Outside the start-up periods the capacity is the art. 93 c. 1 use of a
loss as large as the income (80 % of it). -/
theorem limiteArt93_ordinario (reddito : Euro) :
    limiteArt93 10 false reddito = (ParteB.A93.utilizzo reddito reddito).1 := by
  simp [limiteArt93, ParteB.A93.utilizzoStartUp]

theorem limiteArt93_esempio : limiteArt93 10 false 1000 = 800 ∧ limiteArt93 2 true 1000 = 1000 := by decide

/-- @fonte tu_imposte_redditi 193 6
@collega tu_imposte_redditi 93 1 -/
def FattiPerdite193 (ipotesi : ParteC.A193.Ipotesi) (rimaneSO operazioneArt188 : Bool)
    (perdite redditoPeriodo plusvalenza quotaSO : Euro) : ParteC.A193.FattiPerdite :=
  { ipotesi, rimaneSO, operazioneArt188, perdite, redditoPeriodo, plusvalenza, quotaSO,
    limiteArt93 := limiteArt93 10 false }

/-- Transfer of residence keeping a PE: 1,000 of losses, 1,000 of income: 800
against income (art. 93 limit), the excess 200 net of the PE share 50 against
the exit gain. -/
theorem compensaPerdite193_esempio :
    ParteC.A193.compensaPerdite (FattiPerdite193 .a_trasferimentoResidenza true true 1000 1000 5000 50) =
      (800, 150, 50) := by decide

/-! ## Equations of the wired variants above -/

theorem collegamentoPeriodiC_eq (ce r a i : Euro) (sc : ParteB.A89.Scelta) (pp rd : Euro) :
    collegamentoPeriodiC ce r a i sc pp rd =
      ⟨(ParteB.A89.destinazione (ParteB.A89.eccedenza ce r a i) sc).1,
       (ParteB.A93.utilizzo pp rd).2⟩ := rfl

theorem valoreCommessaCompletataC_eq (b : Bool) (c p m s l : Euro) (md : Option Euro) :
    valoreCommessaCompletataC b c p m s l md =
      ParteB.A102.valoreCommessaCompletata b c (ParteB.A102.rimanenzaFinale p m s l md) := rfl

theorem minusvalenzaDeducibileC_eq (v : Option ParteB.A94.Voce) (pex : Option ParteB.A96.Partecipazione)
    (r : ParteB.A95.Realizzo) (m : Euro) :
    minusvalenzaDeducibileC v pex r m =
      ParteB.A110.minusvalenzaDeducibile ((v.map ParteB.A94.ricavo).getD false)
        ((pex.map fun p => p.soggettoAmmesso && requisitiArt96abcd p).getD false) r m := rfl

theorem costoFiscaleC_eq (b : ParteB.A119.Bene) (c : ParteB.A119.Costo) (v : Option ParteB.A94.Voce)
    (i : Bool) :
    costoFiscaleC b c v i = ParteB.A119.costoFiscale b c (beneArt94abe v) i := rfl

theorem rimanenzeRiconosciuteC_eq (vb : Euro) (q : Int) (vn : Euro) :
    rimanenzeRiconosciuteC vb q vn = ParteB.A141.rimanenzeRiconosciute vb (q * vn) := rfl

theorem concorreC_eq (x : Euro) (k : ParteA.RedditoNR) (e r i : Bool) :
    concorreC x k e r i = ParteB.A149.concorre ⟨x, ParteA.prodottoInItalia k, e, r, i⟩ := rfl

theorem beniRelativiImpresaC_eq (v : Option ParteB.A94.Voce) (s c i : Bool)
    (im : Option (Bool × Bool × ParteB.A104.Struttura × Option Nat)) :
    beniRelativiImpresaC v s c i im =
      ParteB.A152.beniRelativiImpresa (beneRelativoImpresaIndividualeC v s c i im) := rfl

theorem redditoPESeparatoC_eq (u vf ra : Euro) (dc da : Bool) :
    redditoPESeparatoC u vf ra dc da =
      (ParteB.A150.redditoPE u vf dc).map fun r =>
        ParteB.A184.redditoPESeparato (ParteB.A150.redditoConDealing r ra da) := rfl

end LeanLeggi.Codice.ImposteRedditi.Collegamenti
