import LeanLeggi.Codice.Registro.Art021_043
/-!
# TU imposta di registro, Parte I: artt. 44–70 (IVA, liquidazione, base
imponibile, riscossione, obbligati, registrazione a debito, obblighi dei
pubblici ufficiali, rimborso)
-/
namespace LeanLeggi.Codice.Registro
open LeanLeggi.Codice

/-! ## Art. 44 — Operazioni soggette a IVA -/

/-- An operation, for art. 44 c. 1. -/
structure OperazioneIva where
  soggettaIva : Bool
  infragruppoIva : Bool := false
  /-- IVA not due under TU IVA artt. 2, 15, 17, 18, 19, 20, 22 or 72 c. 6 -/
  nonDovutaArtt2_22_72 : Bool := false
  /-- exempt under TU IVA art. 37 c. 1 h), i), gg) or exempt lease under art. 37
  c. 2 (or, intra-group, would be if made to a non-member) -/
  esenteArt37 : Bool := false

/-- @fonte tu_registro 44 1
For acts on supplies subject to IVA, «l'imposta si applica in misura fissa»;
intra-group supplies and those not subject under the listed TU IVA articles
count as subject, except the art. 37 exempt cases. -/
def soggettaIvaArt44 (o : OperazioneIva) : Bool :=
  o.soggettaIva || ((o.infragruppoIva || o.nonDovutaArtt2_22_72) && !o.esenteArt37)

/-- @fonte tu_registro 44 2
Leases of business immovables (TU IVA art. 37 c. 1 h)) bear the proportional
registration tax «ancorche' siano imponibili» to IVA or intra-group. -/
def misuraArt44 (o : OperazioneIva) (locazioneStrumentale : Bool) (fissa : Euro) (aliquota : Aliquota) : Misura :=
  if locazioneStrumentale then .proporzionale aliquota
  else if soggettaIvaArt44 o then .fissa fissa
  else .proporzionale aliquota

/-- @fonte tu_registro 44 3
For the exchanges of TU IVA art. 30, the tax «si applica sulla cessione o
prestazione non soggetta all'imposta sul valore aggiunto». Each side: (value,
subject to IVA). -/
def basePermutaArt30 (lato1 lato2 : Euro × Bool) : Euro :=
  (if lato1.2 then 0 else lato1.1) + (if lato2.2 then 0 else lato2.1)

/-! ## Art. 45 — Liquidazione dell'imposta -/

/-- Rounding to the euro: down if the fraction is below 50 cents, else up. -/
def arrotondaEuro (x : Euro) : Euro :=
  let r := x % 100
  if r < 50 then x - r else x - r + 100

/-- @fonte tu_registro 45 1
Except art. 41 judicial acts and art. 60 registration on credit, the obliged
persons compute the tax as tariff rate × base (Titolo, capo IV) «con
arrotondamento all'unita' di euro per difetto se la frazione e' inferiore a
50 centesimi e per eccesso se non inferiore». -/
def liquidazione (base : Euro) (aliquota : Aliquota) : Euro := arrotondaEuro (applica base aliquota)

/-- @fonte tu_registro 45 2
The principal tax «non puo' essere in nessun caso inferiore alla misura
fissa» of tariff parte I art. 12, save tariff artt. 5 and 7. -/
def impostaPrincipale (base : Euro) (aliquota : Aliquota) (misuraFissaArt12 : Euro)
    (attoArt5o7Tariffa : Bool) : Euro :=
  let i := liquidazione base aliquota
  if attoArt5o7Tariffa then i else max i misuraFissaArt12

theorem arrotonda : arrotondaEuro 12349 = 12300 ∧ arrotondaEuro 12350 = 12400 := by decide

/-- @fonte tu_registro 45 3
For acts outside art. 13, the office checks self-assessment and payments; if
more tax is due it notifies an avviso inviting payment «entro il termine di
sessanta giorni» of the tax, the TU sanzioni art. 41-bis sanction and
interest from the original due date. -/
def termineAvvisoArt45 : Nat := 60

def dovutoAvvisoArt45 (maggioreImposta sanzione interessi : Euro) : Euro :=
  maggioreImposta + sanzione + interessi

/-! ## Art. 46 — Imposta principale, suppletiva, complementare -/

/-- Kinds of tax. -/
inductive TipoImposta | principale | suppletiva | complementare
  deriving DecidableEq, Repr

/-- When and why a tax is applied. -/
inductive Occasione
  | allaRegistrazione
  | correzioneAutoliquidazione
  | correzioneErroreUfficio
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_registro 46 1
Principal: applied at registration, or to correct self-assessment errors;
supplementary: later, to correct the office's errors; complementary: every
other case. -/
def tipoImposta : Occasione → TipoImposta
  | .allaRegistrazione | .correzioneAutoliquidazione => .principale
  | .correzioneErroreUfficio => .suppletiva
  | .altro => .complementare

/-- @fonte tu_registro 46 2
Tax on unpresented acts or added to that paid at registration is collected by
the office as in capo V (artt. 55–59).
@parziale pure reference to capo V -/
def riscossaDallUfficio (nonPresentato oInAggiunta : Bool) : Bool := nonPresentato || oInAggiunta

/-! ## Art. 47 — Base imponibile -/

/-- Kinds of contract for art. 47 c. 1. -/
inductive ContrattoBase
  /-- a) onerous transfer or creation of real rights: value at the act date
  (or when effects arise, for conditional/approval acts) -/
  | a_traslativo (valore : Euro)
  /-- b) exchange: value of the good giving the higher tax -/
  | b_permuta (valoriEImposte : List (Euro × Euro))
  /-- c) obligation to do against a good or another obligation to do -/
  | c_obbligazioneFare (valoriEImposte : List (Euro × Euro))
  /-- d) assignment of contract: price + value of performances still due -/
  | d_cessioneContratto (corrispettivo prestazioniResidue : Euro)
  /-- e) obligation not a counter-performance, or extinction: amount (or value of the non-money good) -/
  | e_obbligazione (ammontare : Euro)
  /-- f) guarantee: sum secured, or money/securities given if lower -/
  | f_garanzia (sommaGarantita : Euro) (denaroOTitoli : Option Euro)
  /-- g) other patrimonial contracts: money consideration for the whole duration -/
  | g_altro (corrispettiviIntes : List Euro)
  /-- h) mixed IVA / non-IVA: value of the non-IVA supplies -/
  | h_misto (valoreNonIva : Euro)

/-- Value of the element with the higher tax (pairs: value, tax). -/
def valoreMaggioreImposta (xs : List (Euro × Euro)) : Euro :=
  (xs.foldl (fun (acc : Euro × Euro) x => if x.2 > acc.2 then x else acc) (0, -1)).1

/-- @fonte tu_registro 47 1
The base is a) the value of the good or right; b) for exchanges the value of
the good giving the higher tax; c) the value of the good or performance
giving the higher tax; d) price plus performances still due; e) the amount of
the obligation; f) the sum secured, or the money/securities if lower; g) the
money consideration for the whole duration; h) the value of non-IVA
supplies. -/
def baseImponibile : ContrattoBase → Euro
  | .a_traslativo v => v
  | .b_permuta xs => valoreMaggioreImposta xs
  | .c_obbligazioneFare xs => valoreMaggioreImposta xs
  | .d_cessioneContratto c r => c + r
  | .e_obbligazione a => a
  | .f_garanzia s none => s
  | .f_garanzia s (some d) => min s d
  | .g_altro cs => cs.foldl (· + ·) 0
  | .h_misto v => v

/-- @fonte tu_registro 47 2
«I debiti o gli altri oneri accollati e le obbligazioni estinte per effetto
dell'atto concorrono a formare la base imponibile.» -/
def baseConAccolli (base accolli estinte : Euro) : Euro := base + accolli + estinte

/-- @fonte tu_registro 47 3
Foreign-currency or gold prices are converted «al cambio del giorno della
stipulazione dell'atto», unless the parties fixed another date. Rate in
cents per unit ×10,000. -/
def ragguaglio (importo : Int) (cambio : Giorno → Int) (stipulazione : Giorno) (dataPattuita : Option Giorno) : Euro :=
  importo * cambio (dataPattuita.getD stipulazione) / 10000

/-- @fonte tu_registro 47 4
C. 1 also applies to judicial acts of art. 41 concerning the same acts and
producing the same effects. -/
def baseAttoGiudiziario (c : ContrattoBase) : Euro := baseImponibile c

/-- @fonte tu_registro 47 5
C. 1 does not apply to sales of homes and appurtenances, whose base is
determined under TU adempimenti art. 299 c. 10 (the «prezzo-valore»).
@parziale the art. 299 c. 10 value is an input -/
def baseCessione (abitativo : Bool) (c : ContrattoBase) (valoreArt299c10 : Euro) : Euro :=
  if abitativo then valoreArt299c10 else baseImponibile c

/-! ## Art. 48 — Espropriazione forzata e trasferimenti coattivi -/

/-- @fonte tu_registro 48 1
Forced sales and public auctions: «prezzo di aggiudicazione», less (in the
c.p.c. art. 587 case) the part already taxed. -/
def baseAsta (prezzo giaTassatoArt587 : Euro) : Euro := prezzo - giaTassatoArt587

/-- @fonte tu_registro 48 2
Expropriation and other public-authority transfers: the final indemnity; on a
voluntary transfer to the expropriating party within the procedure, the
price. -/
def baseEsproprio (cessioneVolontaria : Bool) (indennizzoDefinitivo prezzo : Euro) : Euro :=
  if cessioneVolontaria then prezzo else indennizzoDefinitivo

/-! ## Art. 49 — Concessioni e atti con lo Stato -/

/-- @fonte tu_registro 49 1
Concessions (tariff parte I art. 5): the fee; transfers of immovables to/from
State administrations with value set by the Agenzia under law: the agreed
price. -/
def baseConcessioneOStato (concessione : Bool) (canone corrispettivo : Euro) : Euro :=
  if concessione then canone else corrispettivo

/-! ## Art. 50 — Rendite e pensioni -/

/-- Legal interest rate, as a fraction; art. 50 c. 7: never below 2.5 %. -/
def saggioMinimo (saggioLegale : Aliquota) : Aliquota :=
  if saggioLegale.1 * 1000 < 25 * saggioLegale.2 then (25, 1000) else saggioLegale

/-- Present value of `n` annual payments of `a` at rate `r` (end of year). -/
def valoreAttuale (a : Euro) (r : Aliquota) : Nat → Euro
  | 0 => 0
  | n + 1 => a * r.2 ^ (n + 1) / (r.1 + r.2) ^ (n + 1) + valoreAttuale a r n

/-- Kinds of annuity. -/
inductive Rendita
  | perpetua
  | aTempoDeterminato (anni : Nat)
  /-- `eta` = age of the person whose death ends it -/
  | vitalizia (eta : Nat)
  /-- fixed term ending earlier on death (c. 4) -/
  | determinataConCessazione (anni eta : Nat)

/-- @fonte tu_registro 50 2
Value: a) forty times the annual amount if perpetual or indefinite; b) present
value at the legal rate if for a fixed term; c) annual amount × the allegato 4
coefficient for the age of the person on whose death it ends. The multiple
(a) and coefficients are inputs varied by decree (c. 6). -/
def valoreRendita (annualita : Euro) (saggioLegale : Aliquota) (multiplo : Int)
    (coefficiente : Nat → Int) : Rendita → Euro
  | .perpetua => annualita * multiplo
  | .aTempoDeterminato n => valoreAttuale annualita (saggioMinimo saggioLegale) n
  | .vitalizia eta => annualita * coefficiente eta
  | .determinataConCessazione n eta =>
      min (valoreAttuale annualita (saggioMinimo saggioLegale) n) (annualita * coefficiente eta)

/-- @fonte tu_registro 50 2 a
The multiple for perpetual annuities: «quaranta volte l'annualita'». -/
def multiploRenditaPerpetua : Int := 40

/-- @fonte tu_registro 50 1
Annuity: the sum paid or value of goods ceded by the beneficiary, or the
annuity's value if higher; pension: the pension's value. -/
def baseRendita (pensione : Bool) (pagatoOCeduto valore : Euro) : Euro :=
  if pensione then valore else max pagatoOCeduto valore

/-- @fonte tu_registro 50 3
Joint annuity ending on the death of any beneficiary: age of «del meno
giovane»; with accrual among them: age of «del piu' giovane». -/
def etaRiferimento (eta : List Nat) (accrescimento : Bool) : Nat :=
  if accrescimento then eta.foldl min (eta.headD 0) else eta.foldl max 0

/-- @fonte tu_registro 50 4
Fixed-term annuity ending on earlier death: valued under c. 2 b) but «non
puo' superare» the c. 2 c) value (case `determinataConCessazione`). -/
theorem cessazioneLimitata (a : Euro) (s : Aliquota) (m : Int) (k : Nat → Int) (n e : Nat) :
    valoreRendita a s m k (.determinataConCessazione n e) ≤ a * k e := by
  simp [valoreRendita]; exact Int.min_le_right _ _

/-- @fonte tu_registro 50 5
Cc. 3 and 4 apply with reference to the person on whose death payment ends,
if different from the beneficiary. -/
def etaPersonaRilevante (etaBeneficiario : Nat) (etaAltraPersona : Option Nat) : Nat :=
  etaAltraPersona.getD etaBeneficiario

/-- @fonte tu_registro 50 6
Coefficients and multiple are varied by MEF decree after a change of the
legal rate, published by 31 December of that year, and apply to acts from 1
January of the year after the decree's publication. Returns the year from
which a variation applies. -/
def annoApplicazioneVariazione (annoPubblicazioneDecreto : Nat) : Nat := annoPubblicazioneDecreto + 1

/-- @fonte tu_registro 50 7
«non puo' essere assunto un saggio legale d'interesse inferiore al 2,5 per
cento» (see `saggioMinimo`). -/
theorem saggioMai (r : Aliquota) (h : r.1 * 1000 < 25 * r.2) : saggioMinimo r = (25, 1000) := by
  simp [saggioMinimo, h]

/-! ## Art. 51 — Enfiteusi -/

/-- @fonte tu_registro 51 3
Grantor's right = the redemption sum; emphyteuta's right = full ownership
value minus the redemption sum. -/
def valoreDirittoEnfiteuta (pienaProprieta sommaAffrancazione : Euro) : Euro :=
  pienaProprieta - sommaAffrancazione

def valoreDirittoConcedente (sommaAffrancazione : Euro) : Euro := sommaAffrancazione

/-- @fonte tu_registro 51 1
Creation, devolution or assignment: «ventuplo del canone annuo ovvero, se
maggiore, dal valore del diritto dell'enfiteuta». -/
def baseEnfiteusi (canoneAnnuo pienaProprieta sommaAffrancazione : Euro) : Euro :=
  max (20 * canoneAnnuo) (valoreDirittoEnfiteuta pienaProprieta sommaAffrancazione)

/-- @fonte tu_registro 51 2
Redemption: «la somma dovuta dall'enfiteuta». -/
def baseAffrancazione (sommaAffrancazione : Euro) : Euro := sommaAffrancazione

/-! ## Art. 52 — Nuda proprietà, usufrutto, uso, abitazione -/

/-- @fonte tu_registro 52 1
Bare ownership = full value − usufruct value; the usufruct (use, habitation)
is valued under art. 50 taking as annuity full value × legal rate. -/
def valoreUsufrutto (pienaProprieta : Euro) (saggioLegale : Aliquota) (multiplo : Int)
    (coefficiente : Nat → Int) (r : Rendita) : Euro :=
  valoreRendita (applica pienaProprieta (saggioMinimo saggioLegale)) saggioLegale multiplo coefficiente r

def baseNudaProprieta (pienaProprieta : Euro) (saggioLegale : Aliquota) (multiplo : Int)
    (coefficiente : Nat → Int) (r : Rendita) : Euro :=
  pienaProprieta - valoreUsufrutto pienaProprieta saggioLegale multiplo coefficiente r

/-! ## Art. 53 — Crediti -/

/-- @fonte tu_registro 53 1
Credits: the amount, without interest not yet accrued; non-interest-bearing
credits due at least one year after the act: present value at the legal
rate. `anni` = years to maturity. -/
def baseCredito (importo : Euro) (infruttifero : Bool) (anni : Nat) (saggioLegale : Aliquota) : Euro :=
  if infruttifero && anni ≥ 1 then
    let r := saggioLegale
    importo * r.2 ^ anni / (r.1 + r.2) ^ anni
  else importo

/-! ## Art. 54 — Conferimenti di immobili in società -/

/-- Flat-rate costs: 2 % up to 103,291.38 euro, 1 % on the excess, at most
516,546.90 euro. -/
def speseForfetarie (valoreDichiarato : Euro) : Euro :=
  let s := pct (min valoreDichiarato 10329138) 2 100 + pct (max 0 (valoreDichiarato - 10329138)) 1 100
  min s 51654690

/-- @fonte tu_registro 54 1
Incorporation and capital increases of companies or commercial/agricultural
entities with contribution of immovables: value of the goods net of
liabilities and charges assumed and of flat-rate costs (2 % up to
103,291.38 euro, 1 % beyond, max 516,546.90 euro). -/
def baseConferimento (valore passivita : Euro) : Euro :=
  valore - passivita - speseForfetarie valore

theorem forfait : speseForfetarie 20329138 = 206582 + 100000 := by decide

/-! ## Art. 55 — Riscossione in sede di registrazione -/

/-- @fonte tu_registro 55 1
On requesting registration the applicant pays the self-assessed tax. -/
def pagamentoAllaRichiesta (impostaAutoliquidata : Euro) : Euro := impostaAutoliquidata

/-- @fonte tu_registro 55 2
Court clerks pay the tax only for transfer decrees in enforcement proceedings
and the acts they receive. -/
def cancelliereTenuto (decretoTrasferimentoEsecutivo : Bool) : Bool := decretoTrasferimentoEsecutivo

/-- @fonte tu_registro 55 3
For other judicial acts the parties or those in whose interest registration is
asked pay within the c. 5 term. -/
def pagatoreAttoGiudiziario (decretoTrasferimentoEsecutivo : Bool) : Obbligato :=
  if decretoTrasferimentoEsecutivo then .c_cancellieri else .a_parti

/-- @fonte tu_registro 55 4
Without payment or deposit the office registers d'ufficio under art. 19 c. 1
a) and b). -/
def dUfficioPerMancatoPagamento (pagato : Bool) : List CasoUfficio :=
  if pagato then [] else [.a_attiConservati, .b_scrittureAcquisite]

/-- @fonte tu_registro 55 5
For registration d'ufficio the office notifies an avviso to one of the
obliged persons inviting payment «entro il termine di sessanta giorni» of tax
and, if due from them, the sanction for omitted request; the avviso states the
act or fact and the sum. -/
def avvisoArt55 (imposta sanzione : Euro) (sanzioneACaricoDelDestinatario : Bool) : Euro × Nat :=
  (imposta + (if sanzioneACaricoDelDestinatario then sanzione else 0), 60)

/-! ## Art. 56 — Riscossione dopo la registrazione -/

/-- @fonte tu_registro 56 1
Complementary tax on assessed value: payment «entro sessanta giorni» from
notification. -/
def scadenzaComplementare (notifica : Giorno) : Giorno := notifica + 60

/-- @fonte tu_registro 56 2
Supplementary taxes: also within sixty days from notification. -/
def scadenzaSuppletiva (notifica : Giorno) : Giorno := notifica + 60

/-- @fonte tu_registro 56 3
Later payments must appear from a receipt stating the registration details and
the payer's identity. -/
def quietanzaRegolare (estremiRegistrazione generalitaPagatore : Bool) : Bool :=
  estremiRegistrazione && generalitaPagatore

/-- @fonte tu_registro 56 4
Late-payment interest follows TU versamenti parte I, titolo I, capo IV.
@parziale external reference: the interest rule is an input -/
def interessiMora (calcoloTUVersamenti : Euro → Giorno → Euro) (dovuto : Euro) (giorni : Giorno) : Euro :=
  calcoloTUVersamenti dovuto giorni

/-! ## Art. 57 — Pendenza di giudizio, riscossione coattiva, privilegio -/

/-- @fonte tu_registro 57 1
An appeal does not suspend collection except: a) complementary tax on higher
assessed value — one third within the art. 56 c. 1 term, the rest under TU
giustizia tributaria art. 126 c. 1 (the office may suspend for grave reasons;
refund of excess under art. 126 c. 2); b) supplementary taxes, collected in
full after the second-instance (or last unappealed) decision.
Returns the amount collectable pending the first-instance decision. -/
def riscuotibileInPendenza (t : TipoImposta) (imposta : Euro) (sospesaPerGraviMotivi : Bool) : Euro :=
  match t with
  | .principale => imposta
  | .complementare => if sospesaPerGraviMotivi then 0 else imposta / 3
  | .suppletiva => 0

/-- @fonte tu_registro 57 1 a
Refund of the difference if the tax collectable after the court decision is
lower than that already collected. -/
def rimborsoDopoDecisione (giaRiscossa riscuotibile : Euro) : Euro := max 0 (giaRiscossa - riscuotibile)

/-- @fonte tu_registro 57 2
Taxes due after court decisions are paid, with interest, «entro sessanta
giorni dalla notifica dell'avviso di liquidazione». -/
def scadenzaDopoDecisione (notificaAvviso : Giorno) : Giorno := notificaAvviso + 60

/-- @fonte tu_registro 57 3
Coercive collection as for State taxes; the State has a privilege under the
civil code which «si estingue con il decorso di cinque anni dalla data di
registrazione». -/
def privilegioVigente (registrazione oggi : Giorno) (giorniCinqueAnni : Int) : Bool :=
  decide (oggi < registrazione + giorniCinqueAnni)

/-! ## Art. 58 — Soggetti obbligati al pagamento -/

/-- Roles of persons possibly liable. -/
inductive Ruolo
  | pubblicoUfficialeRogante
  | interessatoRegistrazione
  | parteContraente
  | parteInCausa
  | firmatarioDenuncia
  | richiedenteArt825
  | agenteImmobiliare
  | utilizzatoreLeasing
  /-- c. 11: the expropriating body or forced buyer -/
  | espropianteOAcquirente
  deriving DecidableEq, Repr

/-- Facts for art. 58. -/
structure FattiObbligo where
  tipo : TipoImposta
  /-- art. 58 c. 8: case-of-use act or voluntary registration -/
  casoDUsoOVolontaria : Bool := false
  /-- c. 7: complementary tax due to a fact of one party only -/
  imputabileSoloA : Option Ruolo := none
  /-- c. 10: the State is a party (and did not voluntarily register) -/
  parteStato : Bool := false
  /-- c. 11: expropriation or forced transfer -/
  espropriazione : Bool := false
  /-- c. 11: the expropriating body or buyer is the State -/
  espropianteStato : Bool := false
  /-- c. 3: negotial deed concluded via the agent -/
  tramiteAgente : Bool := false
  /-- c. 4: immovable bought by the lessor for a finance lease -/
  leasing : Bool := false

/-- @fonte tu_registro 58 1
Jointly liable with the drafting public officials and those in whose interest
registration was asked: the contracting parties, the parties to the case,
the signers (or due signers) of the art. 16 and 23 denunce, and those
requesting the c.p.c. art. 825 measures; save c. 2. -/
def solidaliBase : List Ruolo :=
  [.pubblicoUfficialeRogante, .interessatoRegistrazione, .parteContraente, .parteInCausa,
   .firmatarioDenuncia, .richiedenteArt825]

/-- @fonte tu_registro 58 3
Estate agents of art. 10 c. 1 e) are jointly liable for negotial private deeds
concluded through their activity. -/
def conAgente (f : FattiObbligo) (l : List Ruolo) : List Ruolo :=
  if f.tramiteAgente then l ++ [.agenteImmobiliare] else l

/-- @fonte tu_registro 58 4
The lessee in a finance lease is jointly liable for the immovable (even to be
built) acquired by the lessor. -/
def conUtilizzatore (f : FattiObbligo) (l : List Ruolo) : List Ruolo :=
  if f.leasing then l ++ [.utilizzatoreLeasing] else l

/-- @fonte tu_registro 58 5
Public officials are not liable for complementary and supplementary taxes. -/
def senzaUfficiali (f : FattiObbligo) (l : List Ruolo) : List Ruolo :=
  if f.tipo == .principale then l else l.filter (· != .pubblicoUfficialeRogante)

/-- @fonte tu_registro 58 7
Complementary tax due to a fact attributable to one party only is borne
«esclusivamente» by that party. -/
def soloImputabile (f : FattiObbligo) (l : List Ruolo) : List Ruolo :=
  match f.tipo, f.imputabileSoloA with
  | .complementare, some r => [r]
  | _, _ => l

/-- @fonte tu_registro 58 8
Case-of-use and voluntary registrations: «obbligato al pagamento
dell'imposta e' esclusivamente chi ha richiesto la registrazione». -/
def obbligatiPagamento (f : FattiObbligo) : List Ruolo :=
  if f.casoDUsoOVolontaria then [.interessatoRegistrazione]
  -- c. 11: only the expropriating body or buyer, nobody if it is the State
  else if f.espropriazione then (if f.espropianteStato then [] else [.espropianteOAcquirente])
  -- c. 10: in contracts with the State, only the other contracting party
  else if f.parteStato then [.parteContraente]
  else soloImputabile f (senzaUfficiali f (conUtilizzatore f (conAgente f solidaliBase)))

/-- @fonte tu_registro 58 2
Judicial orders to pay or deliver (incl. c.p.c. art. 633 injunctions) are
registered «a prescindere dal pagamento dell'imposta»; tax is claimed from the
party ordered to pay costs or the debtor; the other parties or creditor are
liable jointly only if collection from the principal debtor fails, terms
against them being suspended until then. Returns who must pay now. -/
def obbligatiCondanna (riscossioneInfruttuosa : Bool) : List String :=
  if riscossioneInfruttuosa then ["condannato/debitore", "altre parti/creditore"]
  else ["condannato/debitore"]

/-- @fonte tu_registro 58 6
Parties interested in a suspensive condition are jointly liable for the tax
due when it occurs or the act takes effect earlier. -/
def obbligatiCondizione (interessati : List String) (avverata oEffettiAnticipati : Bool) : List String :=
  if avverata || oEffettiAnticipati then interessati else []

/-- @fonte tu_registro 58 9
In an act with several unconnected dispositions, each party is liable for
complementary and supplementary taxes only for the conventions it took part
in. Each convention: (participants, tax). -/
def quotaComplementareParte (parte : String) (convenzioni : List (List String × Euro)) : Euro :=
  ((convenzioni.filter fun c => c.1.contains parte).map (·.2)).foldl (· + ·) 0

/-- @fonte tu_registro 58 10
In contracts with the State only the other party pays (also notwithstanding
L. 392/1978 art. 8), unless the State voluntarily presented the act. -/
def obbligatoContrattoStato (presentatoVolontariamenteDalloStato : Bool) : String :=
  if presentatoVolontariamenteDalloStato then "Stato" else "altra parte"

/-- @fonte tu_registro 58 11
Expropriation or forced transfers: tax due only from the expropriating body or
buyer «senza diritto di rivalsa»; not due if that is the State. -/
def impostaEsproprio (imposta : Euro) (espropianteStato : Bool) : Euro :=
  if espropianteStato then 0 else imposta

/-! ## Art. 59 — Surrogazione -/

/-- @fonte tu_registro 59 1
Art. 10 c. 1 b) and c) officials who paid are subrogated to the Agenzia and
may seek a payment injunction, with an office certificate of the sum, from
the judge of their seat against those in whose interest registration was
asked. -/
def puoChiedereIngiunzione (ufficialeBoC pagato certificato : Bool) : Bool :=
  ufficialeBoC && pagato && certificato

/-- @fonte tu_registro 59 2
The injunction is provisionally enforceable (c.p.c. art. 642); opposition on
the ground that the taxes were not due or due in a lower amount «non e'
ammissibile». -/
def opposizioneAmmissibile (motivoImpostaNonDovuta : Bool) : Bool := !motivoImpostaNonDovuta

/-! ## Art. 60 — Registrazione a debito -/

/-- Cases of registration on credit. -/
inductive CasoDebito
  /-- a) acts in proceedings involving the State or legal-aid parties, made
  ex officio or in their interest; not for judgments transferring goods -/
  | a_contenziosoStatoPatrocinio (sentenzaTraslativa : Bool)
  /-- b) acts made in their interest after the proceedings began and needed for them -/
  | b_attiSuccessivi
  /-- c) acts of the liquidazione giudiziale -/
  | c_liquidazioneGiudiziale
  /-- d) judgments awarding damages for crimes -/
  | d_risarcimentoReato
  deriving DecidableEq, Repr

/-- @fonte tu_registro 60 1
«Si registrano a debito, cioe' senza contemporaneo pagamento» acts a)–d);
not for judgments transferring goods and rights. -/
def aDebito : CasoDebito → Bool
  | .a_contenziosoStatoPatrocinio t => !t
  | _ => true

/-! ## Art. 61 — Modalità della registrazione a debito -/

/-- @fonte tu_registro 61 1
Registration on credit requires the act to state it is made at the request or
in the interest of the State or the legal-aid party, with the date and
authority of the admission decree; ex-officio measures must also say so and
name the admitted party. -/
def menzioniRegolari (indicazioneInteresse : Bool) (patrocinio : Bool) (estremiDecreto : Bool)
    (dUfficio : Bool) (menzioneDUfficio : Bool) : Bool :=
  indicazioneInteresse && (!patrocinio || estremiDecreto) && (!dUfficio || menzioneDUfficio)

/-- @fonte tu_registro 61 2
D) judgments must name the party liable for damages; the office may suspend
liquidation and report to the court, which must answer «nel termine di
trenta giorni dal ricevimento della segnalazione», giving reasons for any
non-admission. -/
def parereTempestivo (ricevimento parere : Giorno) : Bool := entro ricevimento 30 parere

/-! ## Art. 62 — Recupero delle imposte prenotate -/

/-- @fonte tu_registro 62 1
Those who asked registration on credit pay «in proprio» if they did not comply
with art. 61 or used the act otherwise. -/
def pagaInProprio (art61Osservato usoConforme : Bool) : Bool := !art61Osservato || !usoConforme

/-! ## Art. 63 — Patti contrari -/

/-- @fonte tu_registro 63 1
Agreements contrary to parte I, including those placing tax and sanctions on
the defaulting party, «sono nulli anche fra le parti». -/
def pattoValido (contrarioParteI : Bool) : Bool := !contrarioParteI

/-! ## Art. 64 — Comunicazione di atti e notizie -/

/-- @fonte tu_registro 64 1
Art. 10 c. 1 persons and heads of public offices must on request give the
Agenzia the information needed; b) and c) officials must also send extracts
and copies. Testaments excluded (c. 3). -/
def obbligoComunicazione (richiesto testamento : Bool) : Bool := richiesto && !testamento

/-- @fonte tu_registro 64 2
Certified copies and extracts are sent free «entro otto giorni dalla
richiesta» (shorter if urgent). -/
def trasmissioneTempestiva (richiesta invio : Giorno) (termineUrgente : Option Nat) : Bool :=
  entro richiesta (termineUrgente.getD 8) invio

/-- @fonte tu_registro 64 3
«Le disposizioni dei commi 1 e 2 non si applicano ai testamenti.» -/
theorem testamentiEsclusi : obbligoComunicazione true true = false := rfl

/-! ## Art. 65 — Estremi di registrazione -/

/-- @fonte tu_registro 65 1
Public officials must state in their acts the registration details of
fixed-term acts mentioned in them. -/
def estremiDaIndicare (menzionatoAttoTermineFisso : Bool) : Bool := menzionatoAttoTermineFisso

/-! ## Art. 66 — Divieti per atti non registrati -/

/-- Use of an unregistered fixed-term act. -/
inductive Uso | menzione | allegazione | deposito | baseProvvedimento
  deriving DecidableEq, Repr

/-- Context for art. 66 c. 6. -/
structure ContestoUso where
  /-- attached to pleadings, produced before judges or arbitrators, or named
  in judicial measures or awards -/
  giudiziale : Bool := false
  /-- art. 67 c. 2 e) case (copies that must be filed by law) -/
  casoArt67e : Bool := false

/-- @fonte tu_registro 66 1
Public officials may not mention, attach, receive on deposit or base their
measures on unregistered acts subject to fixed-term registration, «negli atti
non soggetti a registrazione in termine fisso da loro formati». The ban covers
every use (mention, attachment, deposit, basis of a measure); `usatoTermineFisso`
says the act used is subject to fixed-term registration, `attoProprioTermineFisso`
that the official's own act is. C. 6 lifts it in court and arbitration. -/
def vietatoUfficiale (attoProprioTermineFisso usatoTermineFisso registrato : Bool)
    (c : ContestoUso) (_u : Uso) : Bool :=
  !attoProprioTermineFisso && usatoTermineFisso && !registrato && !c.giudiziale

/-- @fonte tu_registro 66 2
State and local-government employees may not receive on deposit or base
measures on unregistered fixed-term acts, except the art. 67 c. 2 e) case. -/
def vietatoImpiegato (usatoTermineFisso registrato : Bool) (c : ContestoUso) (u : Uso) : Bool :=
  usatoTermineFisso && !registrato && !c.giudiziale && !c.casoArt67e && (u == .deposito || u == .baseProvvedimento)

/-- @fonte tu_registro 66 3
They may receive case-of-use acts and use them, but must send them (original
or certified copy) to the Agenzia for registration d'ufficio. -/
def trasmettereCasoDUso (attoCasoDUsoRicevuto : Bool) : Bool := attoCasoDUsoRicevuto

/-- @fonte tu_registro 66 4
Chamber-of-commerce and register employees may not register a company «se non
venga prodotto l'atto scritto e registrato» of incorporation. -/
def iscrizioneSocietaAmmessa (attoScrittoRegistrato : Bool) : Bool := attoScrittoRegistrato

/-- @fonte tu_registro 66 5
Civil code artt. 2669 and 2836 remain in force for acts to be transcribed or
inscribed. -/
def fermiArt2669e2836 (daTrascrivereOIscrivere : Bool) : Bool := daTrascrivereOIscrivere

/-- @fonte tu_registro 66 6
Bans of cc. 1–2 do not apply to acts in court or arbitration; when a judgment
or award is based on them, the clerk sends them with the measure to the
Agenzia (and parties deposit them with the award). Returns whether they must
be sent. -/
def invioAttiGiudiziali (c : ContestoUso) (provvedimentoBasatoSuDiEssi : Bool) : Bool :=
  c.giudiziale && provvedimentoBasatoSuDiEssi

/-- @fonte tu_registro 66 7
Acts underlying judicial measures not subject to registration (tabella) are
sent by the clerk «entro trenta giorni dalla data di pubblicazione». -/
def invioTabellaTempestivo (pubblicazione invio : Giorno) : Bool := entro pubblicazione 30 invio

/-! ## Art. 67 — Rilascio di documenti -/

/-- Exceptions of art. 67 c. 2. -/
inductive EccezioneRilascio
  | a_prosecuzioneGiudizio | b_richiestiDUfficio | c_trascrizioneIscrizione
  | d_approvazioneOmologazione | e_depositoObbligatorio | f_esecuzioneForzata
  | g_oppostizioneStatoPassivo | h_ottemperanza
  deriving DecidableEq, Repr

/-- @fonte tu_registro 67 1
Officials b) and c) may release originals, copies and extracts of fixed-term
acts «solo dopo che gli stessi sono stati registrati», certifying the
registration details including the tax. -/
def rilascioAmmesso (registrato : Bool) (eccezione : Option EccezioneRilascio) : Bool :=
  registrato || eccezione.isSome

/-- @fonte tu_registro 67 2
C. 1 does not apply in cases a)–h) (continuation of proceedings, ex-officio
requests save art. 66 c. 7, transcription, approval, mandatory filing,
enforcement, opposition to the stato passivo, ottemperanza). -/
theorem eccezioniAmmesse (e : EccezioneRilascio) : rilascioAmmesso false (some e) = true := rfl

/-- @fonte tu_registro 67 3
In the c. 2 cases the use must be stated on the document released before
registration. -/
def indicazioneUsoRichiesta (registrato : Bool) (eccezione : Option EccezioneRilascio) : Bool :=
  !registrato && eccezione.isSome

/-! ## Art. 68 — Repertorio -/

/-- @fonte tu_registro 68 1
Officials b) and c), heads of administrations and contracting officials must
enter in a repertory all fixed-term acts of their office. -/
def daIscrivereARepertorio (ufficialeAutorizzato termineFisso : Bool) : Bool :=
  ufficialeAutorizzato && termineFisso

/-- @fonte tu_registro 68 2
Entries day by day, without blanks or interlines, in number order, with date
and place, parties' details and domicile, nature, content and price;
registration details in the margin. -/
structure VoceRepertorio where
  numero : Nat
  data : Giorno
  luogo : String
  parti : List String
  natura : String
  corrispettivo : Euro
  estremiRegistrazione : Option String

def repertorioRegolare (vs : List VoceRepertorio) : Bool :=
  (vs.zip (vs.drop 1)).all fun (a, b) => b.numero == a.numero + 1 && decide (a.data ≤ b.data)

/-- @fonte tu_registro 68 3
Administrative offices with several contracting officials keep only one
repertory, unless the Agenzia authorizes otherwise. -/
def repertoriAmmessi (autorizzazione : Bool) (n : Nat) : Bool := n ≤ 1 || autorizzazione

/-- @fonte tu_registro 68 4
Pages numbered and stamped by the competent court (notaries: their own laws). -/
def vidimazioneRichiesta (notaio : Bool) : Bool := !notaio

/-- @fonte tu_registro 68 5
Clerks take the parties' domicile or residence from the case file; on
election of domicile, through the domiciliary or the tax police. -/
inductive FonteDomicilio | attiProcedimento | domiciliatarioOPolizia
  deriving DecidableEq, Repr

def fonteDomicilio (elezioneDomicilio : Bool) : FonteDomicilio :=
  if elezioneDomicilio then .domiciliatarioOPolizia else .attiProcedimento

/-! ## Art. 69 — Controllo del repertorio -/

/-- @fonte tu_registro 69 1
On the Agenzia's initiative, the obliged officials send the repertory «entro
trenta giorni dalla data di notifica della richiesta»; checks also at their
offices. -/
def repertorioTrasmessoInTempo (notifica invio : Giorno) : Bool := entro notifica 30 invio

/-- @fonte tu_registro 69 2
The office checks the keeping of the repertory, registration of entries and
the match of noted registration details with the art. 20 registers, and
reports the outcome. -/
def esitoControllo (tenutaRegolare attiRegistrati estremiCorrispondenti : Bool) : Bool :=
  tenutaRegolare && attiRegistrati && estremiCorrispondenti

/-- @fonte tu_registro 69 3
The office may not keep the repertory beyond the third non-holiday day after
its presentation. -/
def trattenimentoLecito (giorniNonFestiviTrascorsi : Nat) : Bool := giorniNonFestiviTrascorsi ≤ 3

/-! ## Art. 70 — Decadenza dell'azione del contribuente -/

/-- @fonte tu_registro 70 1
Refunds of tax, sanctions and interest must be claimed «entro tre anni dal
giorno del pagamento ovvero, se posteriore, da quello in cui e' sorto il
diritto alla restituzione». `giorniTreAnni` is the length of the three years
from the start day. -/
def decadenzaRimborso (pagamento : Giorno) (sortoDiritto : Option Giorno) (giorniTreAnni : Int) : Giorno :=
  max pagamento (sortoDiritto.getD pagamento) + giorniTreAnni

/-- @fonte tu_registro 70 2
Indeterminate-price contracts: from the day the lower base is finally set; in
art. 57 c. 1 a) cases, from notification of the decision. -/
def decorrenzaSpeciale (prezzoIndeterminato : Option Giorno) (decisioneArt57a : Option Giorno) : Option Giorno :=
  prezzoIndeterminato <|> decisioneArt57a

/-- @fonte tu_registro 70 3
The claim is filed with the registering office (which gives a receipt) or sent
by registered mail without envelope with receipt. -/
def domandaRegolare (pressoUfficioRegistrazione conRicevuta raccomandataAR : Bool) : Bool :=
  (pressoUfficioRegistrazione && conRicevuta) || raccomandataAR

/-- @fonte tu_registro 70 4
Interest due to the taxpayer on refunds: TU versamenti art. 88.
@parziale external reference: the interest computation is an input -/
def interessiSuRimborso (art88 : Euro → Euro) (rimborso : Euro) : Euro := art88 rimborso

end LeanLeggi.Codice.Registro
