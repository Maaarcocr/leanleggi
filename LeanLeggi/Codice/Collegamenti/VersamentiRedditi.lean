import LeanLeggi.Codice.Versamenti.Art072_088
import LeanLeggi.Codice.ImposteRedditi.Art011_018
import LeanLeggi.Codice.ImposteRedditi.Art019_026
import LeanLeggi.Codice.ImposteRedditi.Art256_268
import LeanLeggi.Codice.ImposteRedditi.Art301_307
import LeanLeggi.Codice.ImposteRedditi.CollegamentiB
/-!
# Collegamenti: TU versamenti → TU imposte sui redditi

The withholding rules of TU versamenti (artt. 33–51, 72–74) were encoded with
the IRPEF schedule, the first-bracket rate, the TFR criteria, the
supplementary-pension rates and the managed-savings rate of TU imposte sui
redditi taken as parameters. This file computes those inputs from the TU
redditi encodings and proves that each wired variant is the original
declaration applied to the target's result.
-/
namespace LeanLeggi.Codice.Collegamenti.VersamentiRedditi
open LeanLeggi.Codice

/-! ## The IRPEF schedule and the first-bracket rate (TU redditi art. 11 c. 1) -/

/-- @fonte tu_versamenti 33 3 a
@collega tu_imposte_redditi 11 1
The IRPEF schedule that art. 33 c. 3 takes as `irpef`: gross tax of TU redditi
art. 11 c. 1 on a taxable amount (no deductible charges: the withholding base
is already the taxable part). -/
def irpefArt11 (imponibile : Euro) : Euro := ImposteRedditi.ParteA.impostaLorda imponibile 0

theorem irpefArt11_scaglioni (b : Euro) : irpefArt11 b = ImposteRedditi.ParteA.scaglioniIrpef b := by
  simp [irpefArt11, ImposteRedditi.ParteA.impostaLorda]

/-- @fonte tu_versamenti 33 3 e
@collega tu_imposte_redditi 11 1 a
«l'aliquota stabilita per il primo scaglione di reddito», read off the art. 11
encoding: the tax on one euro (100 cents) is the first-bracket rate in
percent. -/
def aliquotaPrimoScaglioneArt11 : Int := ImposteRedditi.ParteA.scaglioniIrpef 100

theorem aliquotaPrimoScaglioneArt11_eq : aliquotaPrimoScaglioneArt11 = 23 := by decide

/-- The rate so read is the rate of the whole first bracket: on every amount
up to 28,000 euro the art. 11 schedule is `aliquotaPrimoScaglioneArt11` percent. -/
theorem primoScaglione_coerente (b : Euro) (h0 : 0 ≤ b) (h1 : b ≤ 2800000) :
    ImposteRedditi.ParteA.scaglioniIrpef b = pct b aliquotaPrimoScaglioneArt11 100 := by
  rw [aliquotaPrimoScaglioneArt11_eq]
  simp [ImposteRedditi.ParteA.scaglioniIrpef, Int.max_eq_right h0, h1]

/-- Agreement across the two TU: the first-bracket rate used as fallback by
TU redditi art. 21 c. 2 («in mancanza … l'aliquota del primo scaglione», 23 %
in 1/10,000), by art. 23 c. 3 when neither year of the biennium has income,
by art. 259 c. 2 (redemptions, 23 %) and by art. 258 c. 7 b)–c) (advances,
23 %), all equal the rate read from art. 11. -/
theorem primoScaglione_coerente_redditi :
    ImposteRedditi.ParteA.aliquotaMediaQuinquennio [] = 100 * aliquotaPrimoScaglioneArt11 ∧
    ImposteRedditi.ParteA.aliquotaBiennio 0 0 = 100 * aliquotaPrimoScaglioneArt11 ∧
    ImposteRedditi.ParteC.A259.ritenutaRiscattoAltro 10000 = pct 10000 aliquotaPrimoScaglioneArt11 100 ∧
    ((ImposteRedditi.ParteC.A258.condizioni 10 .b_primaCasa).2.2 : Int) = 100 * aliquotaPrimoScaglioneArt11 := by
  decide

/-! ## Art. 33 — employment income -/

/-- @fonte tu_versamenti 33 3 a
@collega tu_imposte_redditi 13 1
@collega tu_imposte_redditi 13 2
The employee's art. 13 credit that art. 33 c. 3 a) lets the employer apply:
«effettuando le detrazioni previste negli articoli 12 e 13, commi 1, 2, …» —
the c. 1 work credit *and* its c. 2 increase of 65 euro (25,000 < r ≤
35,000). The c. 10 further credit is not in the list (see
`Scenari.PersoneAnomalie.ritenuta_senza_ulteriore_detrazione`). -/
def detrazioneLavoroRitenuta (redditoAnnuo : Euro) (giorni giorniAnno : Int) (tempoDeterminato : Bool) : Euro :=
  ImposteRedditi.ParteA.detrazioneLavoro redditoAnnuo giorni giorniAnno tempoDeterminato
    + ImposteRedditi.ParteA.maggiorazioneLavoro redditoAnnuo

/-- @fonte tu_versamenti 33 3 a
@collega tu_imposte_redditi 11 1
@collega tu_imposte_redditi 13 1
@collega tu_imposte_redditi 13 2
Withholding per pay period with the art. 11 schedule and the art. 13 cc. 1–2
work credit computed on the annualised pay (`giorni` of work in a year of
`giorniAnno`); the art. 12 family credits are a parameter (they need the
family facts and the employee's declaration; `detrazioniFamiliariC` computes
them from art. 12).

Fixed (scenario `PersoneDipendente`): the wired variant used to pass only
the c. 1 credit and dropped the c. 2 increase of 65 euro, although art. 33
c. 3 a) lists «articoli 12 e 13, commi 1, 2, …». -/
def ritenutaPeriodoPagaC (imponibilePeriodo : Euro) (periodiAnno : Nat) (giorni giorniAnno : Int)
    (tempoDeterminato : Bool) (detrazioniFamiliariAnnue : Euro) (dichiarazioneFamiliari : Bool) : Euro :=
  Versamenti.ritenutaPeriodoPaga irpefArt11 imponibilePeriodo periodiAnno
    (detrazioneLavoroRitenuta (imponibilePeriodo * (periodiAnno : Int)) giorni giorniAnno tempoDeterminato)
    detrazioniFamiliariAnnue dichiarazioneFamiliari

theorem ritenutaPeriodoPagaC_eq (i : Euro) (p : Nat) (g ga : Int) (t : Bool) (df : Euro) (d : Bool) :
    ritenutaPeriodoPagaC i p g ga t df d =
      Versamenti.ritenutaPeriodoPaga irpefArt11 i p (detrazioneLavoroRitenuta (i * (p : Int)) g ga t) df d := rfl

/-- @fonte tu_versamenti 33 3 a
@collega tu_imposte_redditi 11 1
@collega tu_imposte_redditi 13 3
@collega tu_imposte_redditi 13 4
Pensions are employment income (TU redditi art. 51 c. 2 a)) paid under art. 53,
so the pension payer withholds by the same c. 3 a); among «le detrazioni
previste negli articoli 12 e 13, commi 1, 2, 3, 4, …» the ones that apply are
the pension credit of art. 13 c. 3 and its c. 4 increase (not cumulable with
c. 1), on the annualised pension. -/
def ritenutaPensioneC (imponibilePeriodo : Euro) (periodiAnno : Nat) (giorni giorniAnno : Int)
    (detrazioniFamiliariAnnue : Euro) (dichiarazioneFamiliari : Bool) : Euro :=
  let r := imponibilePeriodo * (periodiAnno : Int)
  Versamenti.ritenutaPeriodoPaga irpefArt11 imponibilePeriodo periodiAnno
    (ImposteRedditi.ParteA.detrazionePensione r giorni giorniAnno + ImposteRedditi.ParteA.maggiorazionePensione r)
    detrazioniFamiliariAnnue dichiarazioneFamiliari

/-- 1,500 euro a month: gross 4,140 / 12 = 345.00; art. 13 c. 3 b) credit
700 + 1,255 × 0.5128 = 1,343.56 / 12 = 111.96; withholding 233.04. -/
theorem ritenutaPensioneC_esempio : ritenutaPensioneC 150000 12 365 365 0 false = 23304 := by decide

/-- @fonte tu_versamenti 33 3 a
@collega tu_imposte_redditi 12 1 a
@collega tu_imposte_redditi 12 1 b
@collega tu_imposte_redditi 12 1 c
@collega tu_imposte_redditi 12 1 d
The art. 12 family credits the employer applies once the employee has made
the declaration of art. 33 c. 3 a), computed from the art. 12 encodings on
the annualised pay: dependent spouse (letters a)–b)), `figli` children
giving the right under letter c), at the parent's `quota`, and the cohabiting
ascendants of letter d) (`ascendenti` lists, for each, how many share it).

Deepened (review): letter d) was missing. -/
def detrazioniFamiliariC (redditoAnnuo : Euro) (coniugeACarico : Bool) (figli : Nat)
    (quota : ImposteRedditi.ParteA.Quota) (ascendenti : List Nat := []) : Euro :=
  (if coniugeACarico then
      ImposteRedditi.ParteA.detrazioneConiuge redditoAnnuo + ImposteRedditi.ParteA.maggiorazioneConiuge redditoAnnuo
    else 0)
    + ImposteRedditi.ParteA.applicaQuota (ImposteRedditi.ParteA.detrazioneFigli redditoAnnuo figli) quota
    + (ascendenti.map (ImposteRedditi.ParteA.detrazioneAscendente redditoAnnuo)).foldl (· + ·) 0

/-- 2,500 euro a month, twelve periods, full year, no family credits: annual
income 30,000 euro, tax 7,100 euro, art. 13 c. 1 c) credit 1,910 ×
20,000/22,000 = 1,736.19 euro plus the c. 2 increase of 65 euro; monthly
withholding 591.66 − 150.09 = 441.57 euro (446.98 before the c. 2 fix). -/
theorem ritenutaPeriodoPagaC_esempio : ritenutaPeriodoPagaC 250000 12 365 365 false 0 false = 44157 := by
  decide

/-- @fonte tu_versamenti 33 3 b
@collega tu_imposte_redditi 11 1
Additional monthly payments with the art. 11 brackets scaled to the month. -/
def ritenutaMensilitaAggiuntivaC (importo : Euro) : Euro :=
  Versamenti.ritenutaMensilitaAggiuntiva irpefArt11 importo

theorem ritenutaMensilitaAggiuntivaC_eq (x : Euro) :
    ritenutaMensilitaAggiuntivaC x = Versamenti.ritenutaMensilitaAggiuntiva irpefArt11 x := rfl

theorem ritenutaMensilitaAggiuntivaC_esempio : ritenutaMensilitaAggiuntivaC 200000 = 46000 := by decide

/-- @fonte tu_versamenti 33 3 c
@collega tu_imposte_redditi 11 1
@collega tu_imposte_redditi 23 1
Arrears with the art. 11 schedule (the art. 23 average-rate rendering of the
original is kept, see its `@parziale`). -/
def ritenutaArretratiC (arretrati redditoBiennio detrazioni : Euro) : Euro :=
  Versamenti.ritenutaArretrati irpefArt11 arretrati redditoBiennio detrazioni

theorem ritenutaArretratiC_eq (a b d : Euro) :
    ritenutaArretratiC a b d = Versamenti.ritenutaArretrati irpefArt11 a b d := rfl

/-- Facts for the TFR of TU redditi art. 21 c. 1. -/
structure FattiTFR where
  ammontare : Euro
  /-- sums sent to supplementary pension funds -/
  sommeFondi : Euro := 0
  /-- revaluations already taxed by the art. 36 substitute tax -/
  rivalutazioniTassate : Euro := 0
  /-- years of service, in months -/
  mesi : Int

/-- @fonte tu_versamenti 33 3 d
@collega tu_imposte_redditi 21 1
The art. 21 criteria as the function `impostaArt21` of art. 33 c. 3 d): the
average rate of the art. 11 brackets on the reference income of art. 21 c. 1
second period, applied to the taxable amount. -/
def impostaArt21 (f : FattiTFR) (imponibile : Euro) : Euro :=
  ImposteRedditi.ParteA.impostaTFR imponibile
    (ImposteRedditi.ParteA.aliquotaTFR ImposteRedditi.ParteA.scaglioniIrpef f.ammontare f.sommeFondi
      f.rivalutazioniTassate f.mesi)

/-- @fonte tu_versamenti 33 3 d
@collega tu_imposte_redditi 21 1
TFR withholding on the taxable part of art. 21 c. 1 first period (amount
less revaluations already taxed). -/
def ritenutaTFRC (f : FattiTFR) : Euro :=
  Versamenti.ritenutaTFR (impostaArt21 f) (ImposteRedditi.ParteA.redditoTFR f.ammontare f.rivalutazioniTassate)

theorem ritenutaTFRC_eq (f : FattiTFR) :
    ritenutaTFRC f = Versamenti.ritenutaTFR (impostaArt21 f)
      (ImposteRedditi.ParteA.redditoTFR f.ammontare f.rivalutazioniTassate) := rfl

/-- 30,000 euro after ten years: reference income 36,000 euro, average rate
25.22 %, withholding 7,566 euro. -/
theorem ritenutaTFRC_esempio : ritenutaTFRC { ammontare := 3000000, mesi := 120 } = 756600 := by decide

/-- @fonte tu_versamenti 33 3 e
@collega tu_imposte_redditi 11 1 a -/
def ritenutaErediC (parteImponibile : Euro) : Euro :=
  Versamenti.ritenutaEredi aliquotaPrimoScaglioneArt11 parteImponibile

theorem ritenutaErediC_eq (x : Euro) : ritenutaErediC x = Versamenti.ritenutaEredi aliquotaPrimoScaglioneArt11 x := rfl

/-- @fonte tu_versamenti 33 4
@collega tu_imposte_redditi 11 1
@collega tu_imposte_redditi 11 4
Year-end adjustment with the tax due computed as the art. 11 c. 4 net tax:
gross tax of c. 1 on the year's employment income less the detrazioni of
artt. 12, 13 cc. 1–9 and 14 (their amounts are inputs: they need the family
and expense facts). -/
def conguaglioFineAnnoC (redditoAnno : Euro) (detrazioni : List Euro) (ritenuteOperate retribuzioniDisponibili : Euro)
    (impostePerStato : List (Euro × Euro)) : Euro × Euro × Euro :=
  Versamenti.conguaglioFineAnno
    { ritenuteOperate, retribuzioniDisponibili, impostePerStato,
      impostaDovuta := ImposteRedditi.ParteA.impostaNetta (ImposteRedditi.ParteA.impostaLorda redditoAnno 0) detrazioni }

theorem conguaglioFineAnnoC_eq (r : Euro) (d : List Euro) (ro rd : Euro) (s : List (Euro × Euro)) :
    conguaglioFineAnnoC r d ro rd s =
      Versamenti.conguaglioFineAnno ⟨ro, ImposteRedditi.ParteA.impostaNetta
        (ImposteRedditi.ParteA.impostaLorda r 0) d, rd, s⟩ := rfl

/-- 30,000 euro of income (gross tax 7,100), 2,000 euro of credits, 4,000
euro withheld: 1,100 euro to withhold at year end. -/
theorem conguaglioFineAnnoC_esempio :
    conguaglioFineAnnoC 3000000 [200000] 400000 1000000 [] = (110000, 110000, 0) := by decide

/-! ## Art. 34 — income assimilated to employment -/

/-- @fonte tu_versamenti 34 1
@collega tu_versamenti 33 3 a
@collega tu_imposte_redditi 11 1
@collega tu_imposte_redditi 13 1
@collega tu_imposte_redditi 13 5
Assimilated income: the art. 33 c. 3 a) withholding with the art. 11
schedule («Si applicano, in quanto compatibili, tutte le disposizioni
dell'articolo 33 e, in particolare, i commi 3, 4 e 5»), with the art. 13
credit that fits the income's letter of art. 52 c. 1: the c. 1 credit (and
its c. 2 increase) for letters a), b), c), d), e), m), o); the c. 5 credit
(and its c. 7 increase) for letters f), g), i), l), n); none for h), p).
The art. 12 family credits apply on the employee's declaration as in art. 33
c. 3 a). 20 % on art. 19 c. 1 c) indemnities.

Fixed (review): the wired variant used to apply the art. 13 c. 1 work credit
to every letter of art. 52 and to drop the art. 12 family credits. -/
def ritenutaAssimilatiC (lettera : ImposteRedditi.ParteA.Lettera52) (indennitaArt19c : Bool)
    (imponibilePeriodo : Euro) (periodiAnno : Nat) (giorni giorniAnno : Int) (tempoDeterminato : Bool)
    (detrazioniFamiliariAnnue : Euro := 0) (dichiarazioneFamiliari : Bool := false) : Euro :=
  let r := imponibilePeriodo * (periodiAnno : Int)
  let detr : Euro := match lettera with
    | .a | .b | .c | .d | .e | .m | .o => detrazioneLavoroRitenuta r giorni giorniAnno tempoDeterminato
    | .f | .g | .i | .l | .n =>
        ImposteRedditi.ParteA.detrazioneAltriRedditi r + ImposteRedditi.ParteA.maggiorazioneAltri r
    | .h | .p => 0
  Versamenti.ritenutaAssimilati
    (Versamenti.ritenutaPeriodoPaga irpefArt11 imponibilePeriodo periodiAnno detr
      detrazioniFamiliariAnnue dichiarazioneFamiliari)
    indennitaArt19c imponibilePeriodo

/-- Letter c) (collaboration) gets the same withholding as employment. -/
theorem ritenutaAssimilatiC_c (i : Euro) (p : Nat) (g ga : Int) (t : Bool) (df : Euro) (d : Bool) :
    ritenutaAssimilatiC .c false i p g ga t df d = ritenutaPeriodoPagaC i p g ga t df d := rfl

/-- 2,500 euro a month of a letter h) annuity: no art. 13 credit, so the full
monthly gross 591.66 euro is withheld (441.57 with the c. 1 credit). -/
theorem ritenutaAssimilatiC_h : ritenutaAssimilatiC .h false 250000 12 365 365 false = 59166 := by decide

/-- @fonte tu_versamenti 34 2
@collega tu_imposte_redditi 11 1 a
First-bracket rate from art. 11; the regional and municipal surcharges stay
an input (set by regional and municipal acts outside the testi unici). -/
def ritenutaCompensi54eC (addizionali : Int) (parteImponibile : Euro) : Euro :=
  Versamenti.ritenutaCompensi54e aliquotaPrimoScaglioneArt11 addizionali parteImponibile

/-- Supplementary-pension benefit kinds of TU redditi artt. 258–259. -/
inductive PrestazioneComplementare
  /-- art. 258 c. 4: lump sum or annuity, `anni` of participation -/
  | prestazione (anni : Nat)
  /-- art. 259 c. 1: redemption under art. 14 cc. 2–3 D.Lgs. 252/2005 -/
  | riscattoAgevolato (anni : Nat)
  /-- art. 259 c. 2: redemption for other causes -/
  | riscattoAltro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 34 4
@collega tu_imposte_redditi 258 4
@collega tu_imposte_redditi 259 1
@collega tu_imposte_redditi 259 2
«con l'aliquota stabilita dagli articoli 258 e 259, commi 1 e 2»: the 15 %
less 0.30 points per year beyond the fifteenth, or 23 % for other
redemptions. -/
def ritenutaPensioniComplementariC (p : PrestazioneComplementare) (parteImponibile : Euro) : Euro :=
  match p with
  | .prestazione anni => ImposteRedditi.ParteC.A258.ritenuta anni parteImponibile
  | .riscattoAgevolato anni => ImposteRedditi.ParteC.A259.ritenutaRiscattoAgevolato anni parteImponibile
  | .riscattoAltro => ImposteRedditi.ParteC.A259.ritenutaRiscattoAltro parteImponibile

/-- Where the TU redditi rate is a whole percent, the wired variant is the
original applied to it: 15 % up to fifteen years, 9 % from thirty-five, 23 %
for other redemptions. -/
theorem ritenutaPensioniComplementariC_eq :
    ritenutaPensioniComplementariC (.prestazione 15) 1000000 = Versamenti.ritenutaPensioniComplementari 15 1000000 ∧
    ritenutaPensioniComplementariC (.riscattoAgevolato 35) 1000000 = Versamenti.ritenutaPensioniComplementari 9 1000000 ∧
    ∀ b, ritenutaPensioniComplementariC .riscattoAltro b = Versamenti.ritenutaPensioniComplementari 23 b := by
  refine ⟨by decide, by decide, fun b => rfl⟩

/-- The original takes the rate in whole percent (`aliquotaArt258_259 : Int`);
after twenty years art. 258 gives 13.50 %, which no whole-percent rate
reproduces: the wired variant is the only faithful one. -/
theorem pensioniComplementari_non_intero :
    ¬ ∃ n : Int, ∀ b, Versamenti.ritenutaPensioniComplementari n b = ritenutaPensioniComplementariC (.prestazione 20) b := by
  rintro ⟨n, h⟩
  have h1 : pct 100 n 100 = 13 := by rw [show pct 100 n 100 = _ from h 100]; decide
  have h2 : pct 10000 n 100 = 1350 := by rw [show pct 10000 n 100 = _ from h 10000]; decide
  have h1' : (100 : Int) * n / 100 = 13 := h1
  have h2' : (10000 : Int) * n / 100 = 1350 := h2
  omega

/-! ## Artt. 39, 42, 44, 46 — other first-bracket withholdings -/

/-- @fonte tu_versamenti 39 2
@collega tu_imposte_redditi 11 1 a -/
def ritenutaProvvigioniC (provvigioni : Euro) (dipendentiOTerzi : Bool) : Euro :=
  Versamenti.ritenutaProvvigioni aliquotaPrimoScaglioneArt11 provvigioni dipendentiOTerzi

/-- The example of art. 39 (rate 23 written by hand) is the wired one. -/
theorem ritenutaProvvigioniC_esempio :
    ritenutaProvvigioniC (Versamenti.euro 1000) false = Versamenti.ritenutaProvvigioni 23 (Versamenti.euro 1000) false := by
  decide

/-- @fonte tu_versamenti 39 6
@collega tu_imposte_redditi 11 1 a -/
def ritenutaVenditeDomicilioC (provvigioni : Euro) (mandatoAgenzia dipendentiOTerzi : Bool) : Euro :=
  Versamenti.ritenutaVenditeDomicilio aliquotaPrimoScaglioneArt11 provvigioni mandatoAgenzia dipendentiOTerzi

/-- @fonte tu_versamenti 42 1
@collega tu_imposte_redditi 11 1 a -/
def ritenutaTartufiC (corrispettivi : Euro) (identificatoIva : Bool) : Euro :=
  Versamenti.ritenutaTartufi aliquotaPrimoScaglioneArt11 corrispettivi identificatoIva

theorem ritenutaTartufiC_esempio : ritenutaTartufiC (Versamenti.euro 1000) false = 17940 := by decide

/-- @fonte tu_versamenti 44 1 a
@collega tu_imposte_redditi 11 1
@collega tu_imposte_redditi 13 1
@collega tu_imposte_redditi 13 2
«con i criteri e le modalita' di cui all'articolo 33, comma 3»: the same
art. 13 cc. 1–2 credit as `ritenutaPeriodoPagaC`. -/
def ritenutaStatoFissaC (imponibilePeriodo : Euro) (periodiAnno : Nat) (giorni giorniAnno : Int)
    (tempoDeterminato : Bool) (detrFam : Euro) (dich : Bool) : Euro :=
  Versamenti.ritenutaStatoFissa irpefArt11 imponibilePeriodo periodiAnno
    (detrazioneLavoroRitenuta (imponibilePeriodo * (periodiAnno : Int)) giorni giorniAnno tempoDeterminato)
    detrFam dich

/-- The State applies the same computation as any other employer. -/
theorem ritenutaStatoFissaC_eq_art33 (i : Euro) (p : Nat) (g ga : Int) (t : Bool) (df : Euro) (d : Bool) :
    ritenutaStatoFissaC i p g ga t df d = ritenutaPeriodoPagaC i p g ga t df d := rfl

/-- @fonte tu_versamenti 44 1 b
@collega tu_imposte_redditi 11 1 a
The fallback «aliquota del primo scaglione» read from art. 11; the rate of the
pay class's top bracket stays an input (it depends on the pay scale). -/
def ritenutaStatoVariabileC (aliquotaScaglioneClasse : Option Int) (importo : Euro) : Euro :=
  Versamenti.ritenutaStatoVariabile aliquotaScaglioneClasse aliquotaPrimoScaglioneArt11 importo

/-- @fonte tu_versamenti 44 1 c
@collega tu_imposte_redditi 11 1
Only the schedule is wired; the deductions «di cui agli articoli 11 e 12»
stay an input (see `Versamenti.AnomalieA.art44_arretrati_rinvio_errato`). -/
def ritenutaStatoArretratiC (arretrati redditoBiennio deduzioni : Euro) : Euro :=
  Versamenti.ritenutaStatoArretrati irpefArt11 arretrati redditoBiennio deduzioni

/-- @fonte tu_versamenti 44 1 e
@collega tu_imposte_redditi 11 1 a -/
def ritenutaStatoErediC (parteImponibile : Euro) : Euro :=
  Versamenti.ritenutaStatoEredi aliquotaPrimoScaglioneArt11 parteImponibile

/-- @fonte tu_versamenti 44 3
@collega tu_versamenti 44 1 a
@collega tu_imposte_redditi 11 1
Constitutional bodies withhold with the c. 1 criteria; this covers the
fixed and continuing pay of c. 1 a) (for the c. 1 b) items use
`ritenutaStatoVariabileC`; the art. 52 c. 1 i) allowances of the second
sentence are not wired here). -/
def ritenutaOrganiCostituzionaliC (imponibilePeriodo : Euro) (periodiAnno : Nat) (giorni giorniAnno : Int)
    (tempoDeterminato : Bool) (detrFam : Euro) (dich : Bool) : Euro :=
  Versamenti.ritenutaOrganiCostituzionali
    (ritenutaStatoFissaC imponibilePeriodo periodiAnno giorni giorniAnno tempoDeterminato detrFam dich)

/-- @fonte tu_versamenti 46 1
@collega tu_imposte_redditi 11 1 a
First-bracket rate from art. 11; surcharges stay an input. -/
def ritenutaRedditiDiversiUC (addizionali : Int) (parteImponibile : Euro) : Euro × Euro :=
  Versamenti.ritenutaRedditiDiversiU aliquotaPrimoScaglioneArt11 addizionali parteImponibile

/-! ## Art. 51 — life insurance -/

/-- @fonte tu_versamenti 51 1
@collega tu_imposte_redditi 307 4
«nella misura prevista dall'articolo 307»: the rate of the managed-savings
substitute tax, read off the art. 307 c. 4 encoding (the tax on a result of
one euro, in cents). -/
def aliquotaArt307 : Int :=
  (ImposteRedditi.ParteD.risultatoGestione ⟨100, 0, 0, 0, 0, 0, 0, 0, 0⟩ 0).2

theorem aliquotaArt307_eq : aliquotaArt307 = 26 := by decide

/-- @fonte tu_versamenti 51 1
@collega tu_imposte_redditi 307 4 -/
def sostitutivaVitaC (reddito : Euro) : Euro := Versamenti.sostitutivaVita reddito aliquotaArt307

/-- @fonte tu_versamenti 51 2
@collega tu_imposte_redditi 307 4 -/
def sostitutivaCapitalizzazioneC (reddito : Euro) : Euro :=
  Versamenti.sostitutivaCapitalizzazione reddito aliquotaArt307

/-- Agreement: art. 51 c. 3 («con aliquota del 26 per cento») taxes the same
income from foreign insurers at the art. 307 rate that cc. 1–2 apply to
Italian ones. -/
theorem art51_c1_c3_coerenti (r : Euro) : sostitutivaVitaC r = Versamenti.sostitutivaEstera r := by
  simp [sostitutivaVitaC, Versamenti.sostitutivaVita, Versamenti.sostitutivaEstera, aliquotaArt307_eq]

/-- @fonte tu_versamenti 51 3
@collega tu_imposte_redditi 20 1
«Nel caso in cui i redditi siano percepiti direttamente all'estero si
applicano le disposizioni di cui all'articolo 20»: the art. 20 substitute tax
at the rate the income would bear in Italy (26 %, c. 3 first period), or
ordinary taxation on option. -/
def sostitutivaVitaPercepitaEstero (reddito : Euro) (opzioneOrdinaria : Bool) : Option Euro :=
  ImposteRedditi.ParteA.sostitutivaEstera reddito 26 opzioneOrdinaria false

theorem sostitutivaVitaPercepitaEstero_eq (r : Euro) :
    sostitutivaVitaPercepitaEstero r false = some (Versamenti.sostitutivaEstera r) := rfl

/-! ## Artt. 72, 74 — acconti -/

/-- Facts of a year's IRPEF return, for the acconto. -/
structure FattiIrpef where
  complessivo : Euro
  oneriDeducibili : Euro := 0
  /-- detrazioni of artt. 12–17 -/
  detrazioni : List Euro := []
  /-- credits of art. 185 -/
  crediti : Euro := 0
  /-- withholdings on account -/
  ritenute : Euro := 0

/-- @fonte tu_versamenti 72 1
@collega tu_imposte_redditi 11 1
@collega tu_imposte_redditi 11 4
@collega tu_imposte_redditi 11 5
«l'imposta … al netto delle detrazioni e dei crediti d'imposta e delle
ritenute d'acconto»: art. 11 c. 1 gross tax, c. 4 net of detrazioni, c. 5 net
of credits, less withholdings. -/
def impostaNettaPerAcconto (f : FattiIrpef) : Euro :=
  let netta := ImposteRedditi.ParteA.impostaNetta
    (ImposteRedditi.ParteA.impostaLorda f.complessivo f.oneriDeducibili) f.detrazioni
  (ImposteRedditi.ParteA.applicaCrediti netta f.crediti .riporto).1 - f.ritenute

/-- @fonte tu_versamenti 72 1
@collega tu_imposte_redditi 11 1
Acconto from the declared year (if any) or from the income that should have
been declared. -/
def accontoStoricoC (dichiarata : Option FattiIrpef) (dovutaSeOmessa : FattiIrpef) : Euro :=
  Versamenti.accontoStorico (dichiarata.map impostaNettaPerAcconto) (impostaNettaPerAcconto dovutaSeOmessa)

theorem accontoStoricoC_eq (d : Option FattiIrpef) (o : FattiIrpef) :
    accontoStoricoC d o = Versamenti.accontoStorico (d.map impostaNettaPerAcconto) (impostaNettaPerAcconto o) := rfl

/-- 40,000 euro, 1,000 euro of detrazioni, 7,000 euro withheld: gross 10,400,
net 9,400, acconto 2,400 euro. -/
theorem accontoStoricoC_esempio :
    accontoStoricoC (some { complessivo := 4000000, detrazioni := [100000], ritenute := 700000 })
      { complessivo := 0 } = 240000 := by decide

/-- @fonte tu_versamenti 74 1
@collega tu_imposte_redditi 11 4
Excess acconto over the year's net tax (as computed for art. 72). -/
def eccedenzaAccontoC (accontoVersato : Euro) (anno : FattiIrpef) : Euro :=
  Versamenti.eccedenzaAcconto accontoVersato (max 0 (impostaNettaPerAcconto anno))

theorem eccedenzaAccontoC_eq (a : Euro) (f : FattiIrpef) :
    eccedenzaAccontoC a f = Versamenti.eccedenzaAcconto a (max 0 (impostaNettaPerAcconto f)) := rfl

/-- What art. 74 c. 1 refunds is the acconto paid in excess, never more than
the acconto itself, even when withholdings exceed the tax (that further credit
is the return's, not the acconto's). -/
theorem eccedenzaAccontoC_le (a : Euro) (f : FattiIrpef) (h : 0 ≤ a) : eccedenzaAccontoC a f ≤ a := by
  simp only [eccedenzaAccontoC, Versamenti.eccedenzaAcconto]
  generalize impostaNettaPerAcconto f = x
  have := Int.le_max_left 0 x
  exact Int.max_le.mpr ⟨h, by omega⟩

/-! ## Art. 72 c. 1 for IRES taxpayers ← TU redditi artt. 86, 87 -/

/-- Facts of a year's IRES return, for the acconto. -/
structure FattiIres where
  /-- reddito complessivo netto (TU redditi art. 84 c. 1), after losses -/
  imponibile : Euro
  /-- charges of TU redditi art. 14 c. 1 u) and dd), for the art. 87
  detrazione -/
  erogazioniSportive : Euro := 0
  erogazioniFondoTitoli : Euro := 0
  /-- tax credits -/
  crediti : Euro := 0
  /-- withholdings on account -/
  ritenute : Euro := 0

/-- @fonte tu_versamenti 72 1
@collega tu_imposte_redditi 86 1
@collega tu_imposte_redditi 87 1
«i contribuenti soggetti all'imposta sul reddito delle societa' … un importo
pari al 100 per cento dell'imposta relativa al periodo precedente … al netto
delle detrazioni e dei crediti d'imposta e delle ritenute d'acconto»: the
art. 86 c. 1 tax (24 %), less the art. 87 detrazione, credits and
withholdings. -/
def impostaNettaIresPerAcconto (f : FattiIres) : Euro :=
  ImposteRedditi.Collegamenti.detrazioneIresC (ImposteRedditi.ParteB.A86.imposta f.imponibile)
    f.erogazioniSportive f.erogazioniFondoTitoli - f.crediti - f.ritenute

/-- @fonte tu_versamenti 72 1
@collega tu_imposte_redditi 86 1
IRES acconto from the declared year (if any) or from the income that should
have been declared. -/
def accontoIresC (dichiarata : Option FattiIres) (dovutaSeOmessa : FattiIres) : Euro :=
  Versamenti.accontoStorico (dichiarata.map impostaNettaIresPerAcconto) (impostaNettaIresPerAcconto dovutaSeOmessa)

theorem accontoIresC_eq (d : Option FattiIres) (o : FattiIres) :
    accontoIresC d o = Versamenti.accontoStorico (d.map impostaNettaIresPerAcconto)
      (impostaNettaIresPerAcconto o) := rfl

/-- 100,000 euro of IRES income, 1,000 euro withheld: 24,000 − 1,000. -/
theorem accontoIresC_esempio :
    accontoIresC (some { imponibile := 10000000, ritenute := 100000 }) { imponibile := 0 } = 2300000 := by
  decide

/-- @fonte tu_versamenti 74 1
@collega tu_imposte_redditi 86 1
Excess IRES acconto over the year's net tax. -/
def eccedenzaAccontoIresC (accontoVersato : Euro) (anno : FattiIres) : Euro :=
  Versamenti.eccedenzaAcconto accontoVersato (max 0 (impostaNettaIresPerAcconto anno))

theorem eccedenzaAccontoIresC_eq (a : Euro) (f : FattiIres) :
    eccedenzaAccontoIresC a f = Versamenti.eccedenzaAcconto a (max 0 (impostaNettaIresPerAcconto f)) := rfl

end LeanLeggi.Codice.Collegamenti.VersamentiRedditi
