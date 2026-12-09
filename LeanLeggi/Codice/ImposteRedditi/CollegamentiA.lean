import LeanLeggi.Codice.ImposteRedditi.Art076_080
import LeanLeggi.Codice.ImposteRedditi.Art094_100
import LeanLeggi.Codice.ImposteRedditi.Art101_104
import LeanLeggi.Codice.ImposteRedditi.Art183_186
import LeanLeggi.Codice.ImposteRedditi.Art201_215
import LeanLeggi.Codice.ImposteRedditi.Art232_243
/-!
# TU imposte sui redditi: links inside the act, artt. 1–80

The encodings of artt. 1–80 (`ParteA`) were written article by article, so
some of them take the result of another provision as a parameter. This file
adds, next to each of them, a *wired* variant that computes that parameter
from the other provision's own encoding over a common facts record, and
proves that the wired variant is the original applied to the target's result.
The originals are unchanged.

Each wired declaration repeats the `@fonte` of the declaration it wires and
adds `@collega <atto> <articolo> <comma>` for the provision it now calls.

Where two linked provisions disagree, the disagreement is proved here
(section «Anomalie»).
-/
namespace LeanLeggi.Codice.ImposteRedditi.Collegamenti
set_option linter.constructorNameAsVariable false
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.ParteA

/-! ## Art. 10 c. 1 i) ↔ art. 53 c. 2 a): the shared 3,615.20 euro cap -/

/-- Health-fund contributions of one person in the year, by the rule under
which they were paid: through the employer under art. 53 c. 2 a), or
directly under art. 10 c. 1 i). -/
structure FattiSanitari where
  /-- «contributi di assistenza sanitaria versati … ai sensi dell'articolo 53,
  comma 2, lettera a)» -/
  versatiArt53 : Euro
  /-- «contributi di assistenza sanitaria versati ai sensi dell'articolo 10,
  comma 1, lettera i)» -/
  versatiArt10i : Euro
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 10 1
Art. 10 c. 1 i) deduction of the contributions paid directly, with the cap
counting «anche … i contributi di assistenza sanitaria versati ai sensi
dell'articolo 53, comma 2, lettera a)».
@collega tu_imposte_redditi 53 2 a -/
def deduzioneSanitariaC (complessivo : Euro) (f : FattiSanitari) : Euro :=
  deducibile complessivo f.versatiArt53 { tipo := .i_fondiSanitari, importo := f.versatiArt10i }

/-- @fonte tu_imposte_redditi 53 2 a
Art. 53 c. 2 a) exclusion of the health contributions paid through the
employer, with the cap counting «anche … i contributi di assistenza sanitaria
versati ai sensi dell'articolo 10, comma 1, lettera i)».
@collega tu_imposte_redditi 10 1 i -/
def esclusioneSanitariaC (previdenziali : Euro) (f : FattiSanitari) : Euro :=
  importoEscluso true (.a_contributi previdenziali f.versatiArt53 f.versatiArt10i)

theorem deduzioneSanitariaC_eq (c : Euro) (f : FattiSanitari) :
    deduzioneSanitariaC c f =
      deducibile c f.versatiArt53 { tipo := .i_fondiSanitari, importo := f.versatiArt10i } := rfl

theorem esclusioneSanitariaC_eq (p : Euro) (f : FattiSanitari) :
    esclusioneSanitariaC p f = importoEscluso true (.a_contributi p f.versatiArt53 f.versatiArt10i) := rfl

/-- One person who pays 3,000 euro through the employer and 3,000 euro
directly. -/
def sanitariEsempio : FattiSanitari := ⟨300000, 300000⟩

/-- Art. 10 c. 1 i): «i contributi versati, fino a un massimo di euro
3.615,20, ai fondi integrativi … Ai fini del calcolo del predetto limite si
tiene conto anche dei contributi di assistenza sanitaria versati ai sensi
dell'articolo 53, comma 2, lettera a)». Art. 53 c. 2 a): «… per un importo
non superiore complessivamente a euro 3.615,20. Ai fini del calcolo del
predetto limite si tiene conto anche dei contributi di assistenza sanitaria
versati ai sensi dell'articolo 10, comma 1, lettera i)».

Each cap counts what was *paid* under the other rule, not what the other rule
let through. When both payments are large, each rule subtracts the whole of
the other's payment, and the person gets 615.20 + 615.20 = 1,230.40 euro of
relief in all, not the 3,615.20 of the common cap; whichever rule is applied
first with the other then taking the remainder, the person gets 3,615.20.
The two cross-references, read literally, apply the common cap twice. -/
theorem anomalia_10i_53_2a_tetto_doppio :
    deduzioneSanitariaC 0 sanitariEsempio = 61520 ∧
    esclusioneSanitariaC 0 sanitariEsempio = 61520 ∧
    deduzioneSanitariaC 0 sanitariEsempio + esclusioneSanitariaC 0 sanitariEsempio = 123040 ∧
    -- art. 53 first, art. 10 on the remainder:
    importoEscluso true (.a_contributi 0 300000 0) +
      deducibile 0 (importoEscluso true (.a_contributi 0 300000 0))
        { tipo := .i_fondiSanitari, importo := 300000 } = 361520 := by decide

/-! ## Art. 8 c. 1 ← art. 71: fees not deductible by the family business -/

/-- A fee received by the taxpayer from a business. -/
structure CompensoRicevuto where
  importo : Euro
  /-- the payer is the taxpayer's own business, or that of the spouse,
  parent or ascendant, or a family business of which the taxpayer is a
  member (art. 71 c. 1) -/
  familiareOImprenditore : Bool
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 8 1
The fees «non ammessi in deduzione ai sensi dell'articolo 71»: what art. 71
does not let the payer deduct.
@collega tu_imposte_redditi 71 1 -/
def compensiNonDeducibiliArt71 (cs : List CompensoRicevuto) : Euro :=
  somma (cs.map fun c => c.importo - compensoDeducibileImpresa c.familiareOImprenditore c.importo)

/-- @fonte tu_imposte_redditi 8 1
Reddito complessivo with the art. 71 fees computed by art. 71.
@collega tu_imposte_redditi 71 1 -/
def redditoComplessivoC (redditiPerCategoria : List Euro) (perditeProfessionali : Euro)
    (cs : List CompensoRicevuto) : Euro :=
  redditoComplessivo redditiPerCategoria perditeProfessionali (compensiNonDeducibiliArt71 cs)

theorem redditoComplessivoC_eq (rs : List Euro) (p : Euro) (cs : List CompensoRicevuto) :
    redditoComplessivoC rs p cs = redditoComplessivo rs p (compensiNonDeducibiliArt71 cs) := rfl

theorem redditoComplessivoC_esempio :
    redditoComplessivoC [3000000, 500000] 0 [⟨500000, true⟩, ⟨200000, false⟩] = 3000000 := by decide

/-! ## Art. 11 cc. 1, 4, 5 ← artt. 8, 10, 12, 13, 14, 185: the IRPEF chain -/

/-- Facts for one natural person's IRPEF, whole year, no separate taxation. -/
structure FattiIrpef where
  /-- income of each category (art. 8 c. 1), including the main home -/
  redditiPerCategoria : List Euro
  perditeProfessionali : Euro := 0
  /-- fees received from businesses, for art. 71 -/
  compensi : List CompensoRicevuto := []
  /-- income of the main home and its appurtenances (artt. 12 c. 6, 13 c. 9,
  14 c. 9) -/
  abitazionePrincipale : Euro := 0
  /-- its cadastral rent, for the art. 10 c. 5 deduction -/
  renditaAbitazione : Euro := 0
  /-- charges of art. 10 c. 1 -/
  oneri : List OnereSostenuto := []
  /-- health contributions paid through the employer (art. 53 c. 2 a)) -/
  sanitariArt53 : Euro := 0
  /-- art. 12 c. 1 a): dependent spouse -/
  coniugeACarico : Bool := false
  /-- art. 12 c. 1 c): children giving the right, and the parents' situation -/
  figliACarico : Nat := 0
  regimeGenitori : RegimeGenitori := .nonSeparati false false
  /-- art. 12 c. 1 d): one entry per dependent ascendant, the number of
  persons sharing its detrazione -/
  ascendenti : List Nat := []
  /-- art. 13: the non-cumulable detrazione, if any -/
  detrazione13 : Option Detrazione13 := none
  giorniLavoro : Int := 365
  tempoDeterminato : Bool := false
  /-- art. 14 c. 1: the eligible amount of each charge, as its letter computes
  it (`onereA` … `onereGG`) -/
  oneri14 : List (Lettera14 × Euro) := []
  /-- income taxed under the cedolare secca of art. 203 (outside the reddito
  complessivo, but counted for income-based requirements by art. 206 c. 1) -/
  redditoCedolare : Euro := 0
  /-- income taxed under the regime forfetario of artt. 232 ff. (likewise,
  art. 240 c. 2) -/
  redditoForfetario : Euro := 0

/-- @fonte tu_imposte_redditi 8 1
@collega tu_imposte_redditi 71 1 -/
def FattiIrpef.complessivo (f : FattiIrpef) : Euro :=
  redditoComplessivoC f.redditiPerCategoria f.perditeProfessionali f.compensi

/-- @fonte tu_imposte_redditi 11 1
«al netto degli oneri deducibili indicati nell'articolo 10»: the art. 10
c. 1 charges, each by `deducibile` (with the art. 53 health contributions for
the i) cap), plus the main-home deduction of art. 10 c. 5.
@collega tu_imposte_redditi 10 1
@collega tu_imposte_redditi 10 5 -/
def oneriDeducibiliArt10 (f : FattiIrpef) : Euro :=
  somma (f.oneri.map (deducibile f.complessivo f.sanitariArt53))
    + deduzioneAbitazionePrincipale f.abitazionePrincipale f.renditaAbitazione 365 365 (1, 1)

/-- @fonte tu_imposte_redditi 11 1
Imposta lorda on the reddito complessivo of art. 8 net of the art. 10
charges.
@collega tu_imposte_redditi 8 1
@collega tu_imposte_redditi 10 1 -/
def impostaLordaC (f : FattiIrpef) : Euro := impostaLorda f.complessivo (oneriDeducibiliArt10 f)

theorem impostaLordaC_eq (f : FattiIrpef) :
    impostaLordaC f = impostaLorda f.complessivo (oneriDeducibiliArt10 f) := rfl

/-- Reddito complessivo for the detrazioni: net of the main home (artt. 12
c. 6, 13 c. 9, 14 c. 9, which say the same), and counting the income under
the cedolare secca (art. 206 c. 1: «per … la determinazione di deduzioni,
detrazioni … si tiene comunque conto anche del reddito assoggettato alla
cedolare secca») and under the regime forfetario (art. 240 c. 2, same words).

Fixed (scenario `PersonePensionato`): the two substitute-tax incomes were not
counted, so a pensioner who opts for the cedolare got the art. 13 c. 3 credit
on the pension alone.
@collega tu_imposte_redditi 206 1
@collega tu_imposte_redditi 240 2 -/
def FattiIrpef.redditoDetrazioni (f : FattiIrpef) : Euro :=
  redditoPerDetrazioni
    (ParteC.Forfetario.redditoRilevante (ParteC.A206.redditoRilevante f.complessivo f.redditoCedolare)
      f.redditoForfetario)
    f.abitazionePrincipale

/-- @fonte tu_imposte_redditi 11 4
The family detrazioni of art. 12 c. 1 a), b), c), d).
@collega tu_imposte_redditi 12 1 -/
def detrazioniArt12 (f : FattiIrpef) : Euro :=
  let r := f.redditoDetrazioni
  (if f.coniugeACarico then detrazioneConiuge r + maggiorazioneConiuge r else 0)
    + applicaQuota (detrazioneFigli r f.figliACarico) (quotaGenitore f.regimeGenitori)
    + somma (f.ascendenti.map (detrazioneAscendente r))

/-- @fonte tu_imposte_redditi 11 4
The detrazione of art. 13 chosen, with its increase, and for employees the
further detrazione of art. 13 c. 10.
@collega tu_imposte_redditi 13 1
@collega tu_imposte_redditi 13 10 -/
def detrazioniArt13 (f : FattiIrpef) : Euro :=
  let r := f.redditoDetrazioni
  match f.detrazione13 with
  | none => 0
  | some .lavoro =>
      detrazioneArt13 .lavoro r f.giorniLavoro 365 f.tempoDeterminato
        + ulterioreDetrazioneLavoro r f.giorniLavoro 365
  | some k => detrazioneArt13 k r f.giorniLavoro 365 f.tempoDeterminato

/-- @fonte tu_imposte_redditi 11 4
The 19 % detrazioni of art. 14 c. 1, letter by letter, reduced by c. 8 above
120,000 euro except for the letters of c. 10.
@collega tu_imposte_redditi 14 1
@collega tu_imposte_redditi 14 8 -/
def detrazioniArt14 (f : FattiIrpef) : Euro :=
  somma (f.oneri14.map fun (l, ammesso) =>
    detrazioneArt14Lettera l (detrazione19 [ammesso] 0) f.redditoDetrazioni)

/-- @fonte tu_imposte_redditi 11 4
Imposta netta: the lorda of c. 1 less the detrazioni of artt. 12, 13 and 14,
each computed by its own encoding.
@collega tu_imposte_redditi 11 1
@collega tu_imposte_redditi 12 1
@collega tu_imposte_redditi 13 1
@collega tu_imposte_redditi 14 1 -/
def impostaNettaC (f : FattiIrpef) : Euro :=
  impostaNetta (impostaLordaC f) [detrazioniArt12 f, detrazioniArt13 f, detrazioniArt14 f]

theorem impostaNettaC_eq (f : FattiIrpef) :
    impostaNettaC f =
      impostaNetta (impostaLorda f.complessivo (oneriDeducibiliArt10 f))
        [detrazioniArt12 f, detrazioniArt13 f, detrazioniArt14 f] := rfl

/-- An employee earning 30,000 euro, with 1,000 euro of social contributions
(art. 10 c. 1 f)) and 1,000 euro of medical expenses (art. 14 c. 1 d), already
net of the 129.11 franchise). -/
def dipendente30000 : FattiIrpef :=
  { redditiPerCategoria := [3000000]
    oneri := [{ tipo := .f_contributiPrevidenziali, importo := 100000 }]
    detrazione13 := some .lavoro
    oneri14 := [(.d, 100000)] }

/-- Lorda on 29,000 euro: 23 % of 28,000 + 33 % of 1,000 = 6,770 euro.
Art. 13 c. 1 c): 1,910 × 0.9090 (20,000/22,000 to four decimals, c. 8) =
1,736.19, plus 65 euro of c. 2 and 1,000 euro of c. 10. Art. 14: 190 euro.
Netta: 3,778.81 euro. -/
theorem dipendente30000_netta :
    impostaLordaC dipendente30000 = 677000 ∧
    detrazioniArt13 dipendente30000 = 173619 + 6500 + 100000 ∧
    detrazioniArt14 dipendente30000 = 19000 ∧
    impostaNettaC dipendente30000 = 377881 := by decide

/-- A foreign-source income, for the art. 185 credit of one State. -/
structure RedditoEstero where
  impostaEstera : Euro
  reddito : Euro
  /-- share of the foreign income that enters the Italian base (art. 185 c. 10) -/
  quotaImponibile : Quota := (1, 1)
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 11 5
«l'ammontare dei crediti d'imposta spettanti … a norma dell'articolo 185»:
the sum, State by State (art. 185 c. 3), of the art. 185 c. 1 credit computed
on the imposta netta of c. 4 and the reddito complessivo net of losses.
@collega tu_imposte_redditi 185 1
@collega tu_imposte_redditi 185 3 -/
def creditiArt185 (f : FattiIrpef) (esteri : List RedditoEstero) : Euro :=
  somma (esteri.map fun e =>
    ParteB.A185.credito e.impostaEstera (impostaNettaC f) e.reddito f.complessivo e.quotaImponibile)

/-- @fonte tu_imposte_redditi 11 5
(tax still due, carried forward, refund) after the art. 185 credits.
@collega tu_imposte_redditi 185 1 -/
def applicaCreditiC (f : FattiIrpef) (esteri : List RedditoEstero) (s : SceltaEccedenza) :
    Euro × Euro × Euro :=
  applicaCrediti (impostaNettaC f) (creditiArt185 f esteri) s

theorem applicaCreditiC_eq (f : FattiIrpef) (es : List RedditoEstero) (s : SceltaEccedenza) :
    applicaCreditiC f es s = applicaCrediti (impostaNettaC f) (creditiArt185 f es) s := rfl

/-- 6,000 euro of the 30,000 are foreign, taxed 2,000 euro abroad: the credit
is the Italian share 3,778.81 × 6,000 / 30,000 = 755.76 euro (art. 185 c. 1),
leaving 3,023.05 euro due. -/
theorem applicaCreditiC_esempio :
    applicaCreditiC dipendente30000 [⟨200000, 600000, (1, 1)⟩] .rimborso =
      (302305, 0, 0) := by decide

/-! ## Art. 21 c. 2 ← art. 11 c. 1: the fallback rate -/

/-- The rate of the first bracket of art. 11 c. 1 a), in 1/10,000, computed
from the bracket function. -/
def aliquotaPrimoScaglioneArt11 : Int := rapporto4 (scaglioniIrpef 2800000) 2800000

theorem aliquotaPrimoScaglioneArt11_eq : aliquotaPrimoScaglioneArt11 = 2300 := by decide

/-- @fonte tu_imposte_redditi 21 2
With no taxable year in the five, «l'aliquota stabilita per il primo
scaglione di reddito», taken from art. 11.
@collega tu_imposte_redditi 11 1 -/
def aliquotaMediaQuinquennioC (anni : List (Euro × Euro)) : Int :=
  let utili := anni.filter (fun p => p.2 > 0)
  if utili.isEmpty then aliquotaPrimoScaglioneArt11
  else rapporto4 (somma (utili.map Prod.fst)) (somma (utili.map Prod.snd))

theorem aliquotaMediaQuinquennioC_eq (anni : List (Euro × Euro)) :
    aliquotaMediaQuinquennioC anni = aliquotaMediaQuinquennio anni := by
  simp only [aliquotaMediaQuinquennioC, aliquotaMediaQuinquennio, aliquotaPrimoScaglioneArt11_eq]

/-! ## Art. 26 c. 1 ← art. 25: income produced in Italy -/

/-- @fonte tu_imposte_redditi 26 1
Reddito complessivo of a non-resident, with «prodotti nel territorio dello
Stato» decided by art. 25 c. 1 for each item.
@collega tu_imposte_redditi 25 1 -/
def complessivoNonResidenteC (redditi : List (Euro × RedditoNR)) : Euro :=
  complessivoNonResidente (redditi.map fun (x, k) => (x, prodottoInItalia k))

theorem complessivoNonResidenteC_eq (rs : List (Euro × RedditoNR)) :
    complessivoNonResidenteC rs = complessivoNonResidente (rs.map fun (x, k) => (x, prodottoInItalia k)) :=
  rfl

theorem complessivoNonResidenteC_esempio :
    complessivoNonResidenteC [(100000, .fondiario), (50000, .capitale true true),
      (70000, .lavoroDipendente false)] = 100000 := by decide

/-! ## Art. 29 c. 2 ← art. 64 c. 2 c) -/

/-- @fonte tu_imposte_redditi 29 2
Land whose income is business income under art. 64 c. 2 c) (held by an snc,
sas or the permanent establishment of a non-resident individual, used for
agricultural activities) produces no dominical income.
@collega tu_imposte_redditi 64 2 -/
def produceDominicaleC (pertinenza affittoNonAgricolo : Bool) (t : TipoSoggetto) (stabileOrgNR : Bool) : Bool :=
  produceDominicale ⟨pertinenza, affittoNonAgricolo, impresaComma2 false false t stabileOrgNR true⟩

theorem produceDominicaleC_eq (p a : Bool) (t : TipoSoggetto) (so : Bool) :
    produceDominicaleC p a t so = produceDominicale ⟨p, a, impresaComma2 false false t so true⟩ := rfl

theorem produceDominicaleC_snc : produceDominicaleC false false .snc false = false ∧
    produceDominicaleC false false .personaFisica false = true := by decide

/-! ## Art. 38 c. 4 ← art. 34 c. 2 c) -/

/-- @fonte tu_imposte_redditi 38 3
@fonte tu_imposte_redditi 38 4
A building is used for the plant production «di cui all'articolo 34, comma
2, lettera c)» when the activity carried on in it is a c) activity within the
limits of art. 34 c. 2.
@collega tu_imposte_redditi 34 2 c -/
def vegetaliArt34c (a : Option AttivitaAgricola) : Bool :=
  match a with
  | some (.vegetaliFabbricati cat sp sr) => entroLimitiAgrari (.vegetaliFabbricati cat sp sr)
  | _ => false

/-- @fonte tu_imposte_redditi 38 3
@fonte tu_imposte_redditi 38 4
@collega tu_imposte_redditi 34 2 c -/
def produttivoFabbricatoC (locato culto lavori : Bool) (a : Option AttivitaAgricola) : Bool :=
  produttivoFabbricato ⟨locato, culto, lavori, vegetaliArt34c a⟩

theorem produttivoFabbricatoC_eq (l c w : Bool) (a : Option AttivitaAgricola) :
    produttivoFabbricatoC l c w a = produttivoFabbricato ⟨l, c, w, vegetaliArt34c a⟩ := rfl

/-- Plant production on 300 m² in a C/2 unit of 100 m² of reference is
beyond c) (surface more than twice), so the building is productive. -/
theorem produttivoFabbricatoC_oltre_limite :
    produttivoFabbricatoC false false false (some (.vegetaliFabbricati true 300 100)) = true ∧
    produttivoFabbricatoC false false false (some (.vegetaliFabbricati true 200 100)) = false := by
  decide

/-! ## Art. 45 c. 2 ← art. 104 c. 2 -/

/-- @fonte tu_imposte_redditi 45 2
«gli immobili di cui all'articolo 104, comma 2, ultimo periodo per il medesimo
periodo temporale ivi indicato»: buildings let to employees who moved their
residence for work, in the year of the move and the two following.
@collega tu_imposte_redditi 104 2 -/
def casoArt104 (s : ParteB.A104.Struttura) (anniDalTrasferimento : Option Nat) : Bool :=
  s == .fabbricatoDipendenti && (match anniDalTrasferimento with | some n => decide (n ≤ 2) | none => false)

/-- @fonte tu_imposte_redditi 45 2
@collega tu_imposte_redditi 104 2 -/
def immobileStrumentaleC (usoEsclusivo nonConvertibile : Bool) (s : ParteB.A104.Struttura)
    (anniDalTrasferimento : Option Nat) : Bool :=
  immobileStrumentale usoEsclusivo nonConvertibile (casoArt104 s anniDalTrasferimento)

theorem immobileStrumentaleC_eq (u n : Bool) (s : ParteB.A104.Struttura) (a : Option Nat) :
    immobileStrumentaleC u n s a = immobileStrumentale u n (casoArt104 s a) := rfl

/-- The art. 45 c. 2 period and the art. 104 c. 2 full-deduction period are
the same three years: strumentale exactly when the rent is deductible in full
rather than up to the fringe benefit. -/
theorem art45_art104_stesso_periodo (n : Nat) (spesa : Euro) (h : 0 < spesa) :
    immobileStrumentaleC false false .fabbricatoDipendenti (some n) = true ↔
      ParteB.A104.deducibileStruttura .fabbricatoDipendenti spesa 0 (some n) = spesa := by
  by_cases hn : n ≤ 2
  · simp [immobileStrumentaleC, immobileStrumentale, casoArt104, ParteB.A104.deducibileStruttura, hn]
  · simp [immobileStrumentaleC, immobileStrumentale, casoArt104, ParteB.A104.deducibileStruttura, hn]
    have h' : (0 : Int) < spesa := h
    rw [Int.min_def]
    split
    · exact absurd ‹spesa ≤ 0› (Int.not_le.mpr h')
    · intro he
      apply ‹¬spesa ≤ 0›
      rw [← he]
      exact Int.le_refl 0

/-! ## Art. 50 c. 1 ← art. 82 c. 1 -/

/-- @fonte tu_imposte_redditi 50 1
«soggetti di cui all'articolo 82, comma 1, lettere a) e b)»: resident
companies and commercial entities.
@collega tu_imposte_redditi 82 1 -/
def enteArt82ab (s : ParteB.SoggettoIres) : Bool :=
  s == .societaResidente || s == .enteCommerciale

/-- @fonte tu_imposte_redditi 50 1
@collega tu_imposte_redditi 82 1 -/
def esclusoCapitaleC (s : Option ParteB.SoggettoIres) (stabileOrgD inImpresa : Bool) : Bool :=
  esclusoCapitale ((s.map enteArt82ab).getD false) stabileOrgD inImpresa

theorem esclusoCapitaleC_eq (s : Option ParteB.SoggettoIres) (d i : Bool) :
    esclusoCapitaleC s d i = esclusoCapitale ((s.map enteArt82ab).getD false) d i := rfl

/-! ## Art. 62 c. 5 ← art. 104 c. 3 -/

/-- @fonte tu_imposte_redditi 62 5
Board and lodging of employees on trips outside the municipality «nelle
misure previste dall'articolo 104, comma 3»: per day, the spending capped at
180.76 euro (258.23 abroad). `giorni` = (spending of the day, abroad?).
@collega tu_imposte_redditi 104 3 -/
def vittoAlloggioEntroArt104 (giorni : List (Euro × Bool)) : Euro :=
  somma (giorni.map fun (s, e) => ParteB.A104.vittoAlloggioGiornaliero s e)

/-- @fonte tu_imposte_redditi 62 5
@collega tu_imposte_redditi 104 3 -/
def speseLavoroProfessionistaC (retribuzioni quoteTFR : Euro) (giorni : List (Euro × Bool)) : Euro :=
  speseLavoro retribuzioni quoteTFR (vittoAlloggioEntroArt104 giorni)

theorem speseLavoroProfessionistaC_eq (r t : Euro) (g : List (Euro × Bool)) :
    speseLavoroProfessionistaC r t g = speseLavoro r t (vittoAlloggioEntroArt104 g) := rfl

theorem speseLavoroProfessionistaC_esempio :
    speseLavoroProfessionistaC 0 0 [(20000, false), (20000, true)] = 18076 + 20000 := by decide

/-! ## Art. 64 c. 3 ← art. 64 cc. 1–2 -/

/-- @fonte tu_imposte_redditi 64 3
«attivita' indicate nel presente articolo»: those of c. 1 and c. 2.
@collega tu_imposte_redditi 64 1
@collega tu_imposte_redditi 64 2 -/
def attivitaCommercialeAiFiniFiscaliC (abituale attivita2195 agricolaOltreLimiti serviziOrganizzati
    miniere : Bool) (t : TipoSoggetto) (agricolaSO terreniAgricoli : Bool) : Bool :=
  attivitaCommercialeAiFiniFiscali
    (impresaCommerciale abituale attivita2195 agricolaOltreLimiti
      || impresaComma2 serviziOrganizzati miniere t agricolaSO terreniAgricoli)

theorem attivitaCommercialeAiFiniFiscaliC_eq (a b c d e : Bool) (t : TipoSoggetto) (f g : Bool) :
    attivitaCommercialeAiFiniFiscaliC a b c d e t f g =
      attivitaCommercialeAiFiniFiscali (impresaCommerciale a b c || impresaComma2 d e t f g) := rfl

/-! ## Art. 65 c. 4 ← art. 69 c. 2 -/

/-- @fonte tu_imposte_redditi 65 4
«la quota esente dei proventi di cui all'articolo 96, determinata secondo
quanto previsto nel presente capo»: for sole traders and partnerships the
exempt share is that of art. 69 c. 2 (41.86 %).
@collega tu_imposte_redditi 69 2 -/
def quotaEsenteArt96 (plusvalenzaPex : Euro) : Euro :=
  plusvalenzaPex - plusvalenzaPexImponibile plusvalenzaPex

/-- @fonte tu_imposte_redditi 65 4
@collega tu_imposte_redditi 69 2 -/
def proventiEsentiPerC2C (proventiEsenti plusvalenzaPex : Euro) : Euro :=
  proventiEsentiPerC2 proventiEsenti (quotaEsenteArt96 plusvalenzaPex)

theorem proventiEsentiPerC2C_eq (p x : Euro) :
    proventiEsentiPerC2C p x = proventiEsentiPerC2 p (quotaEsenteArt96 x) := rfl

theorem quotaEsenteArt96_esempio : quotaEsenteArt96 1000000 = 418600 := by decide

/-! ## Art. 69 c. 4 ← art. 5 -/

/-- @fonte tu_imposte_redditi 69 4
«soggetti di cui all'articolo 5»: società semplici, snc, sas (c. 1) and those
assimilated by c. 3 a)–c) (società di armamento, società di fatto,
associazioni professionali).
@collega tu_imposte_redditi 5 1
@collega tu_imposte_redditi 5 3 -/
def soggettoArt5 : TipoSoggetto → Bool
  | .societaSemplice | .snc | .sas | .societaArmamento | .societaDiFatto | .associazioneProfessionale => true
  | _ => false

/-- The art. 5 c. 3 assimilations map art. 5 subjects to art. 5 subjects. -/
theorem soggettoArt5_equiparazione (t : TipoSoggetto) (u o : Bool) (h : soggettoArt5 t = true) :
    soggettoArt5 (equiparazione t u o) = true := by
  cases t <;> cases u <;> cases o <;> simp_all [soggettoArt5, equiparazione]

/-- @fonte tu_imposte_redditi 69 4
@collega tu_imposte_redditi 5 1 -/
def percentualeEsenzioneC (t : TipoSoggetto) (rideterminata : Option Int) : Int :=
  percentualeEsenzione (soggettoArt5 t) rideterminata

theorem percentualeEsenzioneC_eq (t : TipoSoggetto) (r : Option Int) :
    percentualeEsenzioneC t r = percentualeEsenzione (soggettoArt5 t) r := rfl

/-! ## Art. 74 c. 1 ← artt. 94 c. 1 a)–b), 45 c. 2 -/

/-- @fonte tu_imposte_redditi 74 1
«i beni indicati all'articolo 94, comma 1, lettere a) e b)».
@collega tu_imposte_redditi 94 1 a
@collega tu_imposte_redditi 94 1 b -/
def merceArt94 (v : Option ParteB.A94.Voce) : Bool :=
  match v with
  | some .a_beniMerce | some .b_materiePrime => true
  | _ => false

/-- @fonte tu_imposte_redditi 74 1
A sole trader's asset, with the art. 94 a)–b) test and the art. 45 c. 2 test
(instrumental property) computed by those articles.
@collega tu_imposte_redditi 94 1
@collega tu_imposte_redditi 45 2 -/
def beneRelativoImpresaIndividualeC (v : Option ParteB.A94.Voce) (strumentale credito inInventario : Bool)
    (immobile : Option (Bool × Bool × ParteB.A104.Struttura × Option Nat)) : Bool :=
  beneRelativoImpresaIndividuale (merceArt94 v) strumentale credito inInventario
    (match immobile with
     | some (u, n, s, a) => immobileStrumentaleC u n s a
     | none => false)

theorem beneRelativoImpresaIndividualeC_eq (v : Option ParteB.A94.Voce) (s c i : Bool)
    (im : Option (Bool × Bool × ParteB.A104.Struttura × Option Nat)) :
    beneRelativoImpresaIndividualeC v s c i im =
      beneRelativoImpresaIndividuale (merceArt94 v) s c i
        (match im with
         | some (u, n, st, a) => immobileStrumentaleC u n st a
         | none => false) := rfl

/-! ## Art. 77 c. 3 ← art. 96 c. 1 a)–d) -/

/-- @fonte tu_imposte_redditi 77 3
«requisiti di cui all'articolo 96, comma 1, lettere a), b), c) e d)».
@collega tu_imposte_redditi 96 1 -/
def requisitiArt96abcd (p : ParteB.A96.Partecipazione) : Bool :=
  ParteB.A96.requisitoA p && ParteB.A96.requisitoB p && ParteB.A96.requisitoC p && ParteB.A96.requisitoD p

/-- @fonte tu_imposte_redditi 77 3
Only the art. 96 c. 1 a)–d) requirements are computed; whether the holder is
an art. 82 c. 1 d) entity stays the input `enteArt82d`.
@collega tu_imposte_redditi 96 1 -/
def soggettoUEConPlusQualificate5C (enteArt82d senzaSO residenteUEoSEEConScambio soggettoImpostaSocieta : Bool)
    (p : ParteB.A96.Partecipazione) : Bool :=
  soggettoUEConPlusQualificate5 enteArt82d senzaSO residenteUEoSEEConScambio soggettoImpostaSocieta
    (requisitiArt96abcd p)

theorem soggettoUEConPlusQualificate5C_eq (a b c d : Bool) (p : ParteB.A96.Partecipazione) :
    soggettoUEConPlusQualificate5C a b c d p =
      soggettoUEConPlusQualificate5 a b c d (requisitiArt96abcd p) := rfl

/-- Whenever art. 77 c. 3 applies the 5 % rule because the art. 96 a)–d)
requirements hold, the same holding would be exempt for 95 % under art. 96
c. 1 if held by an IRES company (`soggettoAmmesso`): the two rules tax the
same 5 %. -/
theorem art77c3_stesso_cinque_per_cento (p : ParteB.A96.Partecipazione) (plus : Euro)
    (h : requisitiArt96abcd p = true) (hs : p.soggettoAmmesso = true) :
    ParteB.A96.plusvalenzaImponibile p plus = plus - pct plus 95 100 := by
  simp only [requisitiArt96abcd, Bool.and_eq_true] at h
  simp [ParteB.A96.plusvalenzaImponibile, hs, h.1.1.1, h.1.1.2, h.1.2, h.2]

end LeanLeggi.Codice.ImposteRedditi.Collegamenti
