import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 259–263
Partial assessment, notification by registered mail, buildings, the
assessment notice, participation of municipalities.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 259 — Accertamento parziale -/

/-- What the evidence shows (art. 259). -/
structure ElementiParziale where
  redditoNonDichiarato : Bool
  maggiorRedditoParziale : Bool
  agevolazioniNonSpettanti : Bool
  imposteNonVersate : Bool
  /-- cases covered by artt. 243 and 245 (automated / formal control) -/
  casoArt243o245 : Bool
  /-- source: art. 159 c. 2 a), b), c), e) inquiries, reports from Agenzia units,
  other agencies, GdF, public bodies, or anagrafe data -/
  fonteQualificata : Bool

/-- @fonte tu_adempimenti 259 1
Partial assessment, without prejudice to further assessment within art.
293 terms, when qualified sources show undeclared or higher income
(including art. 5 participation income), undue deductions/exemptions/
benefits or unpaid taxes, except the cases of artt. 243 and 245; art. 263
does not apply. -/
def accertamentoParzialeAmmesso (e : ElementiParziale) : Bool :=
  e.fonteQualificata && !e.casoArt243o245 &&
  (e.redditoNonDichiarato || e.maggiorRedditoParziale || e.agevolazioniNonSpettanti || e.imposteNonVersate)

/-- art. 263 (municipal participation) does not apply to partial assessment. -/
def partecipazioneComuneParziale : Bool := false

/-! ## Art. 260 -/

/-- Who signed the return receipt. -/
inductive Firmatario | destinatario | familiare | addettoCasa | altro
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 260 1
@fonte tu_adempimenti 260 2
Partial assessments (and requests for data, and acts on car tax and
government licence fees) may be notified by registered mail with return
receipt; notification is made on the date in the receipt signed by the
addressee, a family member or a house employee. -/
def dataNotificaRaccomandata (f : Firmatario) (dataAvviso : Data) : Option Data :=
  match f with
  | .destinatario | .familiare | .addettoCasa => some dataAvviso
  | .altro => none

/-- @fonte tu_adempimenti 260 3
Partial assessments are annulled by the issuing office if the taxpayer's
documents show them unfounded in whole or part. Returns the residual
amount. -/
def residuoDopoAutotutela (accertato infondato : Euro) : Euro := max 0 (accertato - infondato)

/-! ## Art. 261 — Fabbricati -/

/-- @fonte tu_adempimenti 261 1
@fonte tu_adempimenti 261 3
Artt. 159 c. 2 l), 253, 256 and 259 do not apply to rental income declared
at not less than the greater of the contract rent less 15% and 10% of the
property value (value under art. 299 c. 5). -/
def sogliaFabbricati (canone valoreImmobile : Euro) : Euro :=
  max (canone - pct canone 15 100) (pct valoreImmobile 10 100)

def fabbricatoProtetto (dichiarato canone valoreImmobile : Euro) : Bool :=
  dichiarato ≥ sogliaFabbricati canone valoreImmobile

theorem fabbricato_esempio : sogliaFabbricati 1000000 8000000 = 850000 := by decide

/-- @fonte tu_adempimenti 261 2
@fonte tu_adempimenti 261 3
Unregistered lease: rental presumed, save documented proof, also for the
four previous periods; rent presumed at 10% of the property value.
Returns the periods covered and the presumed rent. -/
def locazioneNonRegistrata (annoAccertamento : Int) (valoreImmobile : Euro) (provaContraria : Bool) :
    List Int × Euro :=
  if provaContraria then ([], 0)
  else ((List.range 5).map (fun (i : Nat) => annoAccertamento - (i : Int)), pct valoreImmobile 10 100)

/-! ## Art. 262 — Avviso di accertamento -/

/-- Contents of an assessment notice. -/
structure Avviso where
  sottoscrittoCapoODelegato : Bool
  imponibili : Bool
  aliquote : Bool
  imposteLordoNetto : Bool
  motivazioneFattoDiritto : Bool
  riferimentoCategorie : Bool
  /-- facts justifying inductive/synthetic methods, if used -/
  metodiInduttiviGiustificati : Bool
  ragioniDiniegoDeduzioni : Bool
  /-- referenced act unknown to the taxpayer is attached or its content reproduced -/
  attoRichiamatoAllegato : Bool

/-- @fonte tu_adempimenti 262 1
@fonte tu_adempimenti 262 2
@fonte tu_adempimenti 262 3
Notices are signed by the head of office or a delegated officer; they
state taxable amounts, rates, taxes gross and net, reasons in fact and law
per category, the facts justifying inductive or synthetic methods and why
deductions were denied; referenced acts unknown to the taxpayer are attached
unless their essential content is reproduced. Without these the
assessment «e' annullabile». -/
def avvisoAnnullabile (a : Avviso) : Bool :=
  !(a.sottoscrittoCapoODelegato && a.imponibili && a.aliquote && a.imposteLordoNetto &&
    a.motivazioneFattoDiritto && a.riferimentoCategorie && a.metodiInduttiviGiustificati &&
    a.ragioniDiniegoDeduzioni && a.attoRichiamatoAllegato)

/-- @fonte tu_adempimenti 262 4
Losses of the assessed period are offset against higher income; on the
taxpayer's application within the appeal term, earlier unused losses usable
at the end of that period (artt. 8 and 93 TU redditi) are offset too; the
appeal term is suspended for sixty days and the office recalculates within
sixty days. Returns (residual higher income, period losses used, earlier
losses used, suspension days). -/
def computoPerdite (maggiore perditePeriodo perditePregresse : Euro) (istanza : Bool) :
    Euro × Euro × Euro × Nat :=
  let p1 := min maggiore perditePeriodo
  let r1 := maggiore - p1
  if istanza then
    let p2 := min r1 perditePregresse
    (r1 - p2, p1, p2, 60)
  else (r1, p1, 0, 0)

theorem perdite_esempio : computoPerdite 100 30 50 true = (20, 30, 50, 60) := by decide

/-! ## Art. 263 — Comuni -/

/-- @fonte tu_adempimenti 263 1
@fonte tu_adempimenti 263 2
Municipalities take part in assessing natural persons' income; the Agenzia
makes art. 53 returns available, and before synthetic assessments (art.
253 c. 4 ff.) sends a notice to the municipality of fiscal domicile, if it
has a convention. -/
def segnalazioneAlComune (sintetico comuneConvenzionato : Bool) : Bool := sintetico && comuneConvenzionato

/-- @fonte tu_adempimenti 263 3
The municipality may report any supplement to the returns, with proof;
documented elements may be reported also for omitted returns. -/
def segnalazioneComuneAmmessa (documentata : Bool) (_dichiarazioneOmessa : Bool) : Bool := documentata

/-- @fonte tu_adempimenti 263 4
The municipality replies within thirty days of receipt of the notice. -/
def termineRispostaComune (ricevimento : Data) : Data := ricevimento.addGiorni 30

/-- @fonte tu_adempimenti 263 5
For cc. 3–4 the municipality may request data from public bodies, which
must answer free of charge. -/
def costoRispostaEntePubblico : Euro := 0

/-- @fonte tu_adempimenti 263 7
@fonte tu_adempimenti 263 8 b
@fonte tu_adempimenti 263 16
@fonte tu_adempimenti 263 20
Municipalities that contributed get 50% of the higher State taxes
collected definitively and of civil sanctions on higher contributions; the
50% is also given provisionally on non-definitive collections (c. 8 b));
the same applies to AIRE residence checks (c. 16) and building-bonus
reports (c. 20). -/
def quotaComune (riscossoDefinitivo riscossoProvvisorio : Euro) : Euro × Euro :=
  (pct riscossoDefinitivo 50 100, pct riscossoProvvisorio 50 100)

/-- @fonte tu_adempimenti 263 8 a
The municipality keeps the higher revenue from cadastral registration of
undeclared buildings. -/
def gettitoAccatastamento (maggiorGettito : Euro) : Euro := maggiorGettito

/-- Data sets available to municipalities (c. 8 c)–d)). -/
inductive BancaDatiComune
  | locazioniEPossesso | utenze | domiciliati | lavoratoriAutonomiImprese | altraPubblicaRilevante
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 263 8 c
@fonte tu_adempimenti 263 8 d
@fonte tu_adempimenti 263 9
Access to anagrafe data on leases and possession, utilities, domiciled
persons and businesses located there, and to any public database, limited
to properties in the municipality or persons domiciled there.
@parziale access modalities are delegated -/
def accessoComune (immobileNelComune domiciliatoNelComune : Bool) (_ : BancaDatiComune) : Bool :=
  immobileNelComune || domiciliatoNelComune

/-- @fonte tu_adempimenti 263 8 e
The fiscal information system is integrated with local tax data (agreed
with ANCI) for the taxes of art. 7 D.Lgs. 23/2011.
@parziale organisational -/
def integrazioneFiscalitaLocale : List String := ["tributi art. 7 D.Lgs. 23/2011", "previsioni di entrata"]

/-- @fonte tu_adempimenti 263 10
For support activities municipalities may use their companies or
concessionaires, who must give them access to the databases used. -/
def supportoAmmesso (partecipataOAffidatario garantisceAccesso : Bool) : Bool :=
  partecipataOAffidatario && garantisceAccesso

/-- @fonte tu_adempimenti 263 11
In Trento and Bolzano the special statute and art. 13 D.Lgs. 268/1992
prevail. -/
def regimeSpeciale (provinciaAutonoma : Bool) : Bool := provinciaAutonoma

/-- @fonte tu_adempimenti 263 14
Amounts are net of sums due to other bodies and the EU; on shares
transferred to Regions and autonomous provinces, those bodies pay the
municipalities. -/
def quotaNetta (maggioriSomme quoteAltriEntiUE : Euro) : Euro := pct (maggioriSomme - quoteAltriEntiUE) 50 100

/-- @fonte tu_adempimenti 263 15
@fonte tu_adempimenti 263 16
Within six months of an AIRE registration request the municipality confirms
to the Agenzia that residence actually ceased; for three years the
cessation is monitored (also for requests from 1 Jan 2006). -/
def termineConfermaAIRE (richiesta : Data) : Data := richiesta.addMesi 6
def vigilanzaAIRE (richiesta oggi : Data) : Bool :=
  Data.le ⟨2006, 1, 1⟩ richiesta && Data.le oggi (richiesta.addAnni 3)

/-- @fonte tu_adempimenti 263 17
@fonte tu_adempimenti 263 18
Within six months of the AIRE request the municipality sends the data to
the Agenzia for selective lists on undeclared foreign assets (also for
requests from 1 Jan 2010, taking account of failure to use voluntary
disclosure). -/
def invioDatiAIRE (richiesta : Data) : Option Data :=
  if Data.le ⟨2010, 1, 1⟩ richiesta then some (richiesta.addMesi 6) else none

/-- @fonte tu_adempimenti 263 19
A municipal office that, in building controls, finds Superbonus / art. 121
c. 2 works wholly or partly non-existent sends a qualified report to the GdF
and the Agenzia where the property is. -/
def segnalazioneQualificata (interventiInesistenti : Bool) : Bool := interventiInesistenti

/-!
@nonnormativo tu_adempimenti 263 6 delegation to a DPCM of publication criteria and further data
@nonnormativo tu_adempimenti 263 12 delegation to a MEF decree of the taxes on which the 50% share is computed
@nonnormativo tu_adempimenti 263 13 confirms the Director's measure of c. 10
-/

end LeanLeggi.Codice.Adempimenti.ParteB
