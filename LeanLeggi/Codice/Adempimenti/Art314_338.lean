import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 314–338
Stamp duty, insurance tax, gaming and entertainment, other minor taxes,
building land, large taxpayers, summer/December suspension of mailings.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 314 — Bollo: organi -/

/-- Who may ascertain stamp duty violations. -/
inductive Accertatore
  | soggettiArt153_154_156 | funzionarioConTessera | impiegatoUfficio | altro
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 314 1
Stamp duty violations (also crimes) are ascertained by the subjects of artt.
153, 154, 156, by designated Agenzia officials with a special card, and by
any office employee for checks made at the office. -/
def accertatoreBolloAmmesso (a : Accertatore) (pressoUfficio : Bool) : Bool :=
  match a with
  | .soggettiArt153_154_156 | .funzionarioConTessera => true
  | .impiegatoUfficio => pressoUfficio
  | .altro => false

/-- @fonte tu_adempimenti 314 2
@fonte tu_adempimenti 314 3
@fonte tu_adempimenti 314 4
Those bound to keep books or documents subject to stamp duty must show them;
not documents held by persons with the right to abstain from testifying
(artt. 351–352 c.p.p., on those matters); notaries always show deeds
deposited with them, except secret will deeds and holograph will deposit
records. -/
def obbligoEsibizione (segretoProfessionaleCPP materiaCoperta notaio testamentoSegretoOOlografo : Bool) : Bool :=
  if notaio then !testamentoSegretoOOlografo else !(segretoProfessionaleCPP && materiaCoperta)

/-! ## Art. 315 — Verbale e sequestro -/

/-- @fonte tu_adempimenti 315 1
Violations are recorded in a report listing inspections, requests and
answers, signed by the taxpayer (or reason for not signing), with a copy
delivered. -/
def verbaleRegolare (ispezioniERisposte firmaOMotivo copiaConsegnata : Bool) : Bool :=
  ispezioniERisposte && firmaOMotivo && copiaConsegnata

/-- @fonte tu_adempimenti 315 2
Documents may be seized only if their content cannot be reproduced in the
report, or if the report is unsigned or contested; books and registers never
(copies, signatures and precautions instead); regularisation may be made on
the copy. -/
def sequestroAmmesso (libroORegistro nonRiproducibile nonSottoscritto contestato : Bool) : Bool :=
  !libroORegistro && (nonRiproducibile || nonSottoscritto || contestato)

/-! ## Art. 316 — Bollo: decadenza e rimborsi -/

/-- @fonte tu_adempimenti 316 1
@fonte tu_adempimenti 316 2
Stamp duty violations may be assessed within three years from the
violation; lapse does not allow use of the documents without paying the
duty due at the time of use. -/
def termineAccertamentoBollo (violazione : Data) : Data := violazione.addAnni 3

/-- How stamp duty was paid. -/
inductive ModoPagamentoBollo | virtuale | contoCorrentePostale | ordinario
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 316 3
@fonte tu_adempimenti 316 4
Refund of duty paid virtually within three years of payment; none for
postal current account payments or ordinary payment. Returns the deadline
if a refund is possible. -/
def termineRimborsoBollo (m : ModoPagamentoBollo) (pagamento : Data) : Option Data :=
  match m with
  | .virtuale => some (pagamento.addAnni 3)
  | _ => none

/-! ## Artt. 317–321 — Assicurazioni -/

/-- @fonte tu_adempimenti 317 1
Disputes and coercive collection on insurance tax (titolo I TU tributi
minori) follow the registration tax rules.
@parziale renvoi -/
def regoleContenziosoAssicurazioni : String := "imposta di registro"

/-- @fonte tu_adempimenti 318 1
@fonte tu_adempimenti 318 2
Insurance tax violations are also ascertained by designated officials with
cards, and by any office official for checks at the office; they and tax
police are bound to secrecy on the documents examined. -/
def accertatoreAssicurazioni (a : Accertatore) (pressoUfficio : Bool) : Bool := accertatoreBolloAmmesso a pressoUfficio

/-- @fonte tu_adempimenti 319 1
@fonte tu_adempimenti 319 2
@fonte tu_adempimenti 319 3
Exchange of information on insurance tax with EU authorities (foreign
officials may be authorised); collected within the limits of registration
tax assessment; otherwise the TU's mutual assistance rules apply.
@parziale only the collection limit is encoded -/
def limitiRaccoltaAssicurazioni : String := "limiti dell'accertamento dell'imposta di registro"

/-- @fonte tu_adempimenti 320 1
@fonte tu_adempimenti 320 2
@fonte tu_adempimenti 320 3
@fonte tu_adempimenti 320 4
State action lapses on 31 Dec of the fifth year after an untruthful
declaration, the seventh after an omitted one, the third after filing for
tax liquidated but unpaid (declarations from period 2024); supplement claims
are time-barred three years after final liquidation. -/
inductive CasoAssicurazioni | infedele | omessa | liquidataNonVersata | supplemento
  deriving DecidableEq, Repr

def termineAssicurazioni (c : CasoAssicurazioni) (anno : Int) (liquidazioneDefinitiva : Data) : Option Data :=
  match c with
  | .infedele => some (Data.fineAnno (anno + 5))
  | .omessa => some (Data.fineAnno (anno + 7))
  | .liquidataNonVersata => if anno ≥ 2025 then some (Data.fineAnno (anno + 3)) else none
  | .supplemento => some (liquidazioneDefinitiva.addAnni 3)

/-- @fonte tu_adempimenti 321 1
Refund action time-barred three years after payment. -/
def prescrizioneRimborsoAssicurazioni (pagamento : Data) : Data := pagamento.addAnni 3

/-! ## Artt. 322–330 — Giochi e intrattenimenti -/

/-- @fonte tu_adempimenti 322 1
@fonte tu_adempimenti 322 2
ADM checks payments for gaming machines (art. 110 c. 7 TULPS and
mechanical devices) by 31 Dec of the second year after the payment
deadline; shortfalls are communicated and the taxpayer may clarify within
thirty days. -/
def termineControlloGiochi (annoScadenza : Int) : Data := Data.fineAnno (annoScadenza + 2)
def termineChiarimentiGiochi (ricevimento : Data) : Data := ricevimento.addGiorni 30

/-- @fonte tu_adempimenti 323 1
@fonte tu_adempimenti 323 2
@fonte tu_adempimenti 323 3
Sums due are entered on rolls made enforceable by 31 Dec of the third year
after the payment deadline (DM 321/1999); payment notices by 31 Dec of the
fourth year; no roll entry if paid within sixty days of the communication
(penalty of art. 69-viciesquinquies, interest to the end of the month before
the communication). Returns (roll deadline, notice deadline). -/
def terminiRuoloGiochi (annoScadenza : Int) : Data × Data :=
  (Data.fineAnno (annoScadenza + 3), Data.fineAnno (annoScadenza + 4))

def evitaRuoloGiochi (ricevimento pagamento : Data) : Bool := Data.le pagamento (ricevimento.addGiorni 60)

/-- @fonte tu_adempimenti 324 1
Artt. 322–323 may also be used by the Agenzia to recover VAT linked to the
entertainment tax, on ADM's report of violations; otherwise VAT rules. -/
def recuperoIvaIntrattenimenti (violazioneComunicataDaADM : Bool) : Bool := violazioneComunicataDaADM

/-- @fonte tu_adempimenti 325 1
Accounting and payment terms for subjects of art. 25 TU tributi minori and
for tax liquidated under artt. 322–324 follow DPR 544/1999.
@parziale renvoi -/
def regolaAdempimentiIntrattenimenti : String := "d.P.R. 30 dicembre 1999, n. 544"

/-- @fonte tu_adempimenti 326 1
@fonte tu_adempimenti 326 2
Except flat-rate liquidation and casinos, organisers must recharge the tax
to spectators, participants or bettors; prices are displayed separately
from the tax. -/
def obbligoRivalsaIntrattenimenti (forfetaria casaDaGioco : Bool) : Bool := !forfetaria && !casaDaGioco

/-- @fonte tu_adempimenti 327 1
@fonte tu_adempimenti 327 2
The Agenzia may entrust assessment to SIAE by convention, with an annual fee. -/
def affidamentoSIAE (convenzione : Bool) : Bool := convenzione

/-- Supervising staff (art. 328 c. 1). -/
inductive Vigilante
  | funzionarioConTessera | ufficialeGdF | sottufficialeOMilitareGdF | personaleSIAEInElenco | altro
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 328 1 a
@fonte tu_adempimenti 328 1 b
@fonte tu_adempimenti 328 1 c
@fonte tu_adempimenti 328 2 a
@fonte tu_adempimenti 328 2 b
@fonte tu_adempimenti 328 2 c
Free access to venues for supervising staff on showing: a), c) the special
card (art. 330 c. 1); b) GdF officers their personal card; c) NCOs and
troops the tax-police card or a written service order. -/
def accessoLocali (v : Vigilante) (tessera tesserinoOOrdine : Bool) : Bool :=
  match v with
  | .funzionarioConTessera | .personaleSIAEInElenco | .ufficialeGdF => tessera
  | .sottufficialeOMilitareGdF => tesserinoOOrdine
  | .altro => false

/-- @fonte tu_adempimenti 328 3
The Minister may set special precautionary or control rules for particular
kinds of shows.
@parziale power to regulate -/
def normeCautelariMinistro (tipoSpettacolo : String) (regole : String → List String) : List String :=
  regole tipoSpettacolo

/-- @fonte tu_adempimenti 328 4
@fonte tu_adempimenti 328 5
@fonte tu_adempimenti 328 6
Organisers give two free passes per venue to the Agenzia office and, in
provincial capitals, a first-class seat to the Ministry and the fiscal
agencies; passes and entries are tax-exempt. Returns (passes, seats). -/
def ingressiGratuiti (capoluogo : Bool) : Nat × Nat := (2, if capoluogo then 1 else 0)

/-- @fonte tu_adempimenti 329 1
Where a public-security licence (artt. 68–69 TULPS) is required, organisers
file a prior declaration of holding it and, on request, give a guarantee
for the tax presumably due. -/
def dichiarazionePreventivaDovuta (licenzaObbligatoria : Bool) : Bool := licenzaObbligatoria

/-- @fonte tu_adempimenti 330 1
@fonte tu_adempimenti 330 2
Non-criminal violations are also ascertained by officials with special
cards and agents of the assessing office within their district; penalty
proceeds are shared under l. 168/1951.
@parziale competence of c. 1 not encoded beyond art. 314 analogues -/
def ripartizioneSanzioni : String := "legge 7 febbraio 1951, n. 168"

/-- @fonte tu_adempimenti 330 3
@fonte tu_adempimenti 330 4
Assessment and penalties within five years of the violation; refunds
claimed within five years of payment. -/
def termineIntrattenimenti (violazione : Data) : Data := violazione.addAnni 5
def termineRimborsoIntrattenimenti (pagamento : Data) : Data := pagamento.addAnni 5

/-! ## Artt. 331–335 — Altri tributi -/

/-- Rules applied to minor taxes. -/
inductive RegimeAccertamento | iva | registro | testiUnici
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 331 1
@fonte tu_adempimenti 333 1
Assessment, penalties, collection and disputes for the taxes of artt. 42,
43, 46 TU tributi minori and for the digital services tax: VAT rules, as
far as compatible. -/
def regimeTributoMinore (artTUTributiMinori : Option Nat) (servizioDigitale : Bool) : Option RegimeAccertamento :=
  if servizioDigitale then some .iva else
  match artTUTributiMinori with
  | some 42 | some 43 | some 46 => some .iva
  | _ => none

/-- @fonte tu_adempimenti 332 1
@fonte tu_adempimenti 332 2
TV licence violations (RDL 246/1938, titolo VI TU tributi minori):
art. 153 organs, Agenzia officials and up to fifty employees of the public
broadcaster qualified by decree; procedure under this TU, TU sanzioni and TU
giustizia. -/
def accertatoriCanone (dipendentiConcessionarioAbilitati : Nat) : Bool := dipendentiConcessionarioAbilitati ≤ 50

/-- @fonte tu_adempimenti 334 1
@fonte tu_adempimenti 334 2
Government licence fee violations: also designated officials with cards
and, at the office, any official or employee; penalty proceeds shared
under l. 168/1951. -/
def accertatoreConcessioni (a : Accertatore) (pressoUfficio : Bool) : Bool := accertatoreBolloAmmesso a pressoUfficio

/-- @fonte tu_adempimenti 335 1
@fonte tu_adempimenti 335 2
@fonte tu_adempimenti 335 3
@fonte tu_adempimenti 335 4
Licence fee violations: three years from the violation; refunds within
three years of payment or of the refusal of the act; no refund of fees paid
in the extraordinary way; an unpaid act has no effect until the fee is paid
(then without penalties). -/
def termineConcessioni (violazione : Data) : Data := violazione.addAnni 3

def termineRimborsoConcessioni (pagamento : Data) (rifiuto : Option Data) (straordinario : Bool) : Option Data :=
  if straordinario then none else some ((rifiuto.getD pagamento).addAnni 3)

def attoEfficace (tassaPagata : Bool) : Bool := tassaPagata

/-! ## Art. 336 — Area fabbricabile -/

/-- @fonte tu_adempimenti 336 1
For VAT, registration, income taxes and IMU, an area is building land if
usable for building under the general town plan adopted by the
municipality, regardless of regional approval or implementing plans. -/
def areaFabbricabile (edificabilePianoGeneraleAdottato : Bool) (_approvazioneRegione _attuativi : Bool) : Bool :=
  edificabilePianoGeneraleAdottato

/-! ## Art. 337 — Grandi contribuenti -/

/-- @fonte tu_adempimenti 337 2
Larger businesses: turnover or revenue not below 100 million euro. -/
def impresaRilevante (volumeAffari : Euro) : Bool := volumeAffari ≥ 100000000 * 100

/-- @fonte tu_adempimenti 337 1
@fonte tu_adempimenti 337 3
For larger businesses substantive control «di norma» within the year after
filing, selective on sector or individual risk profiles. -/
def termineControlloSostanziale (annoPresentazione : Int) : Data := Data.fineAnno (annoPresentazione + 1)

/-- @fonte tu_adempimenti 337 4
Their rulings (art. 11 c. 1 Statuto) follow a Director's measure and
compliance with the answer is checked in the c. 1 control. -/
def verificaRispostaInterpello (impresa : Bool) : Bool := impresa

/-- Activities assigned to the large-taxpayer structures (c. 6). -/
inductive AttivitaGrandi
  | liquidazione | controlloFormale | controlloSostanziale | recuperoCreditiInesistenti
  | contenzioso | rimborsi
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 337 5
@fonte tu_adempimenti 337 6 a
@fonte tu_adempimenti 337 6 b
@fonte tu_adempimenti 337 6 c
@fonte tu_adempimenti 337 6 d
@fonte tu_adempimenti 337 6 e
@fonte tu_adempimenti 337 6 f
From 1 Jan 2009 for taxpayers with turnover, revenue or fees not below 100
million euro, powers go to the structures of the Agenzia's regulation,
which handle liquidation, formal control, substantive control within art.
293 terms, recovery of non-existent credits, litigation and refunds. -/
def strutturaGrandiContribuenti (volume : Euro) (oggi : Data) (_ : AttivitaGrandi) : Bool :=
  impresaRilevante volume && Data.le ⟨2009, 1, 1⟩ oggi

/-! ## Art. 338 — Sospensione invii -/

/-- Mailings suspended (c. 1 a)–d)). -/
inductive InvioSospeso
  | esitiAutomatizzati | esitiFormali | esitiTassazioneSeparata | invitiArt112_114 | altro
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 338 1 a
@fonte tu_adempimenti 338 1 b
@fonte tu_adempimenti 338 1 c
@fonte tu_adempimenti 338 1 d
@fonte tu_adempimenti 338 2
Save urgency, from 1 to 31 August and 1 to 31 December the Agenzia does not
send a)–d); artt. 339 and 340 remain. -/
def invioSospeso (i : InvioSospeso) (oggi : Data) (urgente : Bool) : Bool :=
  i != .altro && !urgente && (oggi.mese == 8 || oggi.mese == 12)

/-!
@nonnormativo tu_adempimenti 322 3 Director's measure on how automated controls are run
-/

end LeanLeggi.Codice.Adempimenti.ParteB
