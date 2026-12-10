import LeanLeggi.Codice.Registro.Art112_118
/-!
# TU imposta di registro, Parte III: versamento, riscossione, rimborso,
disposizioni testamentarie particolari, obblighi di terzi (artt. 119–131)
-/
namespace LeanLeggi.Codice.Registro
open LeanLeggi.Codice

/-! ## Art. 119 — Obbligati al versamento -/

/-- Position of a person in a succession, for art. 119. -/
inductive Posizione119
  | erede
  /-- accepted with benefit of inventory; value of own quota -/
  | eredeBeneficiato (valoreQuota : Euro)
  /-- before acceptance: called heirs not yet accepting and other declarants
  (not legatees); value of the estate goods each holds -/
  | chiamatoNonAccettante (valoreBeniPosseduti : Euro)
  /-- legatee; tax on own legacy -/
  | legatario (impostaLegato : Euro)
  /-- beneficiary of art. 89 or CTS art. 82 c. 2 untaxed transfers -/
  | beneficiarioEsente

/-- @fonte tu_registro 119 1
Heirs are jointly liable for the total tax due by them and the legatees. -/
def limiteResponsabilita (impostaTotale : Euro) : Posizione119 → Euro
  | .erede => impostaTotale
  | .eredeBeneficiato v => min impostaTotale v
  | .chiamatoNonAccettante v => min impostaTotale v
  | .legatario i => i
  | .beneficiarioEsente => 0

/-- @fonte tu_registro 119 2
A co-heir accepting with benefit of inventory is jointly liable «nel limite del
valore della propria quota ereditaria». -/
theorem beneficiato (t v : Euro) : limiteResponsabilita t (.eredeBeneficiato v) = min t v := rfl

/-- @fonte tu_registro 119 3
Before acceptance by all, called persons and other declarants (not legatees)
are jointly liable within the value of estate goods each holds; art. 59
applies. -/
theorem chiamati (t v : Euro) : limiteResponsabilita t (.chiamatoNonAccettante v) = min t v := rfl

/-- @fonte tu_registro 119 4
The Agenzia may ask the court to fix a term for acceptance (art. 481 c.c.) or
to appoint a curator of the vacant estate (art. 528 c.c.). -/
inductive IstanzaUfficio | terminePerAccettazione481 | curatore528
  deriving DecidableEq, Repr

def istanzeAmmesse (ereditaNonAccettata : Bool) : List IstanzaUfficio :=
  if ereditaNonAccettata then [.terminePerAccettazione481, .curatore528] else []

/-- @fonte tu_registro 119 5
«I legatari sono obbligati al pagamento dell'imposta relativa ai rispettivi
legati.» -/
theorem legatari (t i : Euro) : limiteResponsabilita t (.legatario i) = i := rfl

/-- @fonte tu_registro 119 6
Joint liability does not apply to beneficiaries of transfers untaxed under
art. 89 or art. 82 c. 2 of the Codice del Terzo settore. -/
theorem esentiNonSolidali (t : Euro) : limiteResponsabilita t .beneficiarioEsente = 0 := rfl

/-! ## Art. 120 — Versamento -/

/-- @fonte tu_registro 120 1
Self-assessed tax: «entro novanta giorni dal termine di presentazione della
dichiarazione»; tax liquidated by the office (control or complementary) with
interest: within sixty days of the notice. -/
def scadenzaVersamento (autoliquidata : Bool) (terminePresentazione notificaAvviso : Giorno) : Giorno :=
  if autoliquidata then terminePresentazione + 90 else notificaAvviso + 60

/-- @fonte tu_registro 120 2
Late-payment interest runs from the c. 1 deadlines. -/
def giorniMora (scadenza pagamento : Giorno) : Int := max 0 (pagamento - scadenza)

/-- @fonte tu_registro 120 3
Sums (incl. interest and sanctions) «non superiore a euro 10» are not paid. -/
def daVersare (importo : Euro) : Euro := if importo ≤ 1000 then 0 else importo

/-! @nonnormativo tu_registro 120 4 payment arrangements set by the Agenzia director -/

/-! ## Art. 121 — Dilazione -/

/-- @fonte tu_registro 121 1
At least 20 % within the art. 120 term, the rest in eight quarterly instalments
or, above 20,000 euro, up to twelve; not for amounts below 1,000 euro.
Returns the maximum number of instalments (0 = no deferral). -/
def rateMassime (importo : Euro) : Nat :=
  if importo < 100000 then 0 else if importo > 2000000 then 12 else 8

def accontoSufficiente (importo versato : Euro) : Bool := decide (versato * 100 ≥ importo * 20)

/-- @fonte tu_registro 121 2
Interest on deferred amounts runs from the day after the 20 % payment;
instalments fall due on the last day of each quarter. -/
def inizioInteressiDilazione (pagamentoAcconto : Giorno) : Giorno := pagamentoAcconto + 1

/-- Shortfall tolerated by c. 4 a): ≤ 3 % of the instalment and ≤ 10,000 euro. -/
def lieveCarenza (rata versato : Euro) : Bool :=
  let mancante := rata - versato
  decide (mancante ≤ 0) || (decide (mancante * 100 ≤ rata * 3) && decide (mancante ≤ 1000000))

/-- @fonte tu_registro 121 4
No forfeiture for minor default: a) instalment shortfall ≤ 3 % and ≤ 10,000
euro; b) the 20 % paid no more than seven days late. -/
def lieveInadempimento (rata versato : Euro) (giorniRitardoAcconto : Nat) : Bool :=
  lieveCarenza rata versato && giorniRitardoAcconto ≤ 7

/-- @fonte tu_registro 121 3
Failure to pay the 20 % in time, or an instalment by the next instalment's
due date, causes forfeiture of the deferral; the balance is enrolled with
sanctions and interest. -/
def decadenzaRateazione (giorniRitardoAcconto : Option Nat) (rataDovuta rataVersataEntroSuccessiva : Euro) : Bool :=
  (match giorniRitardoAcconto with | none => true | some g => g > 7)
    || !lieveCarenza rataDovuta rataVersataEntroSuccessiva

/-- @fonte tu_registro 121 5
C. 4 also applies to payment in a single sum. -/
def lieveInadempimentoUnicaSoluzione (dovuto versato : Euro) (giorniRitardo : Nat) : Bool :=
  lieveInadempimento dovuto versato giorniRitardo

/-- @fonte tu_registro 121 6
TU versamenti art. 96 cc. 5–6 applies (wired in `Collegamenti.sanzioneRataC`). -/
def rinvioArt96TUVersamenti (regola : Euro → Euro) (x : Euro) : Euro := regola x

theorem rate : rateMassime 2500000 = 12 ∧ rateMassime 50000 = 0 ∧ rateMassime 500000 = 8 := by decide

/-! ## Art. 122 — Cessione di beni culturali in pagamento -/

/-- @fonte tu_registro 122 1
Heirs and legatees may, with the declaration, offer to the State in payment of
succession, mortgage and cadastral taxes, interest and sanctions, cultural
goods (protected or not) and works of living authors or made within fifty
years. The living-author and fifty-year tests concern works («opere»), not
any good. -/
def beneCedibile (culturale opera autoreVivente : Bool) (anniOpera : Nat) : Bool :=
  culturale || (opera && (autoreVivente || anniOpera ≤ 50))

/-- @fonte tu_registro 122 2
The proposal, detailed and documented, is signed «a pena di nullita'» by all
heirs or by the legatee and filed with the Ministry and the Agenzia within the
art. 120 payment term; filing interrupts the term. -/
def propostaValida (firmataDaTutti entroTermine : Bool) : Bool := firmataDaTutti && entroTermine

/-- @fonte tu_registro 122 3
The Ministry certifies each good's characteristics and declares the State's
interest in acquiring it. -/
def interesseDichiarato (caratteristicheAttestate interesseStato : Bool) : Bool :=
  caratteristicheAttestate && interesseStato

/-- @fonte tu_registro 122 4
Conditions and value set by decree of the Culture minister with the MEF, after
a commission (president, two Culture and three MEF members); the proposer may
be heard. -/
def composizioneCommissione : Nat × Nat := (2, 3)

/-- @fonte tu_registro 122 5
Decree within six months of the proposal; acceptance notified «entro due mesi»
with authenticated signature (else forfeiture); decree + acceptance are the
title for transcription; movables delivered within thirty days of the
acceptance. -/
def accettazioneTempestiva (notificaDecreto accettazione : Giorno) (giorniDueMesi : Int) : Bool :=
  decide (accettazione ≤ notificaDecreto + giorniDueMesi)

def consegnaMobiliTempestiva (accettazione consegna : Giorno) : Bool := entro accettazione 30 consegna

/-- @fonte tu_registro 122 6
To extinguish the debt, certified copies of acceptance and decree are filed
with the Agenzia «entro sessanta giorni dalla dichiarazione di
accettazione». -/
def produzioneTempestiva (accettazione produzione : Giorno) : Bool := entro accettazione 60 produzione

/-- @fonte tu_registro 122 7
If the goods are worth less than tax and accessories the difference is paid
within sixty days of the c. 6 filing; if more, no refund. -/
def conguaglioCessione (valoreBeni dovuto : Euro) : Euro := max 0 (dovuto - valoreBeni)

/-- @fonte tu_registro 122 8
If the State declines by decree, the Ministry informs the Agenzia and the
proposer; from receipt runs a sixty-day term to pay, with legal interest from
the art. 120 c. 1 first-period deadline. -/
def scadenzaDopoRifiuto (ricevimentoComunicazione : Giorno) : Giorno := ricevimentoComunicazione + 60

/-! ## Art. 123 — Riscossione in pendenza di giudizio -/

/-- @fonte tu_registro 123 1
Appeals do not suspend the principal tax; any overpayment is refunded d'ufficio
«entro novanta giorni» from when the decision becomes final. -/
def scadenzaRimborsoDUfficio (definitivita : Giorno) : Giorno := definitivita + 90

/-- Stage of the appeal on a complementary tax. -/
inductive Grado | pendentePrimo | dopoPrimo | dopoSecondo
  deriving DecidableEq, Repr

/-- @fonte tu_registro 123 2
Complementary tax under appeal: one third within the art. 120 term, two thirds
after the first-instance decision, the rest after the second-instance one,
net of what was paid; the office may suspend for grave reasons until the
first-instance decision. Returns the cumulative amount collectable. -/
def complementareRiscuotibile (g : Grado) (imposta : Euro) (sospesa : Bool) : Euro :=
  match g with
  | .pendentePrimo => if sospesa then 0 else imposta / 3
  | .dopoPrimo => imposta * 2 / 3
  | .dopoSecondo => imposta

/-- @fonte tu_registro 123 3
Sums due after the decisions are paid on notice under art. 120; if the tax is
lower than paid, the difference is refunded d'ufficio «entro novanta giorni
dalla notificazione della decisione». -/
def rimborsoDopoDecisione123 (pagato dovuto : Euro) (notificaDecisione : Giorno) : Euro × Giorno :=
  (max 0 (pagato - dovuto), notificaDecisione + 90)

/-! ## Art. 124 — Riscossione coattiva e prescrizione -/

/-- @fonte tu_registro 124 1
Coercive collection as for State taxes; the privilege expires five years from
the opening or, with deferral, from the last instalment's due date or from
the forfeiture «prevista dall'articolo 112» (sic: forfeiture of deferral is
in art. 121). -/
def estinzionePrivilegio (apertura : Giorno) (ultimaRata decadenza : Option Giorno) (giorniCinqueAnni : Int) : Giorno :=
  (decadenza <|> ultimaRata).getD apertura + giorniCinqueAnni

/-- @fonte tu_registro 124 2
The claim for definitively assessed tax «si prescrive in dieci anni». -/
def anniPrescrizione : Nat := 10

/-! ## Art. 125 — Rimborso -/

/-- Grounds for refund (art. 125 c. 1). -/
inductive MotivoRimborso
  | a_indebito | b_beniDiTerzi | c_ritornoAssente | d_mutamentoDevoluzione
  | e_passivitaORiduzioniSuccessive | f_chiusuraLiquidazioneGiudiziale
  deriving DecidableEq, Repr

/-- @fonte tu_registro 125 1
Tax is refunded with interest and sanctions paid in cases a)–f). -/
def rimborsoDovuto (motivo : Option MotivoRimborso) (imposta interessi sanzioni : Euro) : Euro :=
  if motivo.isSome then imposta + interessi + sanzioni else 0

/-- @fonte tu_registro 125 2
Save art. 123 cc. 1 and 3, the refund is claimed within three years of payment
or of the later day the right arose; filing with receipt or registered mail
without envelope. -/
def scadenzaRimborso (pagamento : Giorno) (sortoDiritto : Option Giorno) (giorniTreAnni : Int) : Giorno :=
  decadenzaRimborso pagamento sortoDiritto giorniTreAnni

/-- @fonte tu_registro 125 3
Interest (art. 120 c. 2) runs from the refund claim. -/
def inizioInteressiRimborso (domanda : Giorno) : Giorno := domanda

/-- @fonte tu_registro 125 4
No refund up to 10 euro (incl. interest and sanctions); above, the full
amount. -/
def rimborsoErogato (importo : Euro) : Euro := if importo ≤ 1000 then 0 else importo

/-! ## Art. 126 — Disposizioni impugnate -/

/-- @fonte tu_registro 126 1
Tax follows the will even if challenged, and settlements reinstating the
forced heirs by public act or authenticated deed; if the challenge succeeds
or later agreements arise, art. 113 c. 6 or art. 125 c. 1 d) apply. -/
def devoluzioneTassata {D : Type} (testamento : D) (accordoLegittimari : Option D) : D :=
  accordoLegittimari.getD testamento

/-! ## Art. 127 — Disposizioni condizionali -/

/-- @fonte tu_registro 127 1
Heir under a resolutive condition: rate and allowance of the instituted heir;
on fulfilment, of the substitute heir. -/
def rapportoCondRisolutiva (istituito subentrante : Rapporto) (avverata : Bool) : Rapporto :=
  if avverata then subentrante else istituito

/-- @fonte tu_registro 127 2
Heir under a suspensive condition: rate and allowance of whichever possible
successor (incl. the instituted, excl. the State and art. 89 entities) bears
the lowest tax; higher tax if the estate ends up elsewhere. -/
def impostaCondSospensiva (impostePossibiliSuccessibili : List Euro) : Euro :=
  match impostePossibiliSuccessibili with
  | [] => 0
  | x :: xs => xs.foldl min x

/-- @fonte tu_registro 127 2
Second limb of c. 2: «salva l'applicazione della maggiore imposta se
l'eredita' viene devoluta a persona diversa per effetto dell'avveramento o del
mancato avveramento della condizione». Returns the supplement due once the
actual heir is known. -/
def supplementoCondSospensiva (impostePossibiliSuccessibili : List Euro)
    (devolutaAPersonaDiversa : Bool) (impostaEredeEffettivo : Euro) : Euro :=
  if devolutaAPersonaDiversa then
    max 0 (impostaEredeEffettivo - impostaCondSospensiva impostePossibiliSuccessibili)
  else 0

/-- @fonte tu_registro 127 3
Legacy under suspensive condition: taxed as if not made, then on the legatee
on fulfilment; under resolutive condition: on the legatee, then on the heir on
fulfilment. Returns who bears the tax. -/
def soggettoLegatoCondizionato (sospensiva avverata : Bool) : String :=
  if sospensiva then (if avverata then "legatario" else "erede")
  else (if avverata then "erede" else "legatario")

/-- @fonte tu_registro 127 4
Dispositions in favour of unborn persons are deemed under suspensive
condition. -/
def sottoCondizioneSospensiva (aFavoreNascituro condizioneEspressa : Bool) : Bool :=
  aFavoreNascituro || condizioneEspressa

/-! ## Art. 128 — Sostituzione fedecommissaria -/

/-- @fonte tu_registro 128 1
Art. 692 c.c.: the instituted person is taxed on the value of the usufruct of
the goods. -/
def baseIstituito (valoreUsufrutto : Euro) : Euro := valoreUsufrutto

/-- @fonte tu_registro 128 2
On the instituted person's death the substitute is taxed on the value at that
opening, the earlier tax standing. -/
def baseSostituito (valoreAllaMorteIstituito : Euro) : Euro := valoreAllaMorteIstituito

/-- @fonte tu_registro 128 3
If the substitution does not take place, the instituted person is taxed on full
ownership at the opening, less tax already paid. -/
def impostaSostituzioneMancata (impostaPienaProprieta giaPagata : Euro) : Euro :=
  max 0 (impostaPienaProprieta - giaPagata)

/-! ## Art. 129 — Presunzione di legato -/

/-- @fonte tu_registro 129 1
A testamentary acknowledgment that goods belong to a third party is a legacy to
them, unless they already belonged to them at the opening. -/
def riconoscimentoBeniELegato (provaAppartenenzaAnteriore : Bool) : Bool := !provaAppartenenzaAnteriore

/-- @fonte tu_registro 129 2
A testamentary acknowledgment of debt is a legacy unless the debt is proved as
in art. 108. -/
def riconoscimentoDebitoELegato (provaArt108 : Bool) : Bool := !provaArt108

/-- @fonte tu_registro 129 3
A charge on an heir or legatee for performances to individually identified
third parties is a legacy to the beneficiary. -/
def onereELegato (terziDeterminati : Bool) : Bool := terziDeterminati

/-! ## Art. 130 — Divieti e obblighi di terzi -/

/-- Proof required before acting on a succession (art. 130 cc. 1–3). -/
structure ProvaSuccessione where
  dichiarazionePresentata : Bool
  accertamentoIntervenuto : Bool
  dichiarazioneInesistenzaObbligo : Bool

def provaFornita (p : ProvaSuccessione) : Bool :=
  p.dichiarazionePresentata || p.accertamentoIntervenuto || p.dichiarazioneInesistenzaObbligo

/-- @fonte tu_registro 130 1
State and local employees and public officials (not judges or arbitrators)
may not perform acts on transfers on death without proof of the declaration
(even after five years) or of assessment, or a written statement that none was
due; judges and arbitrators report «entro quindici giorni». -/
def attoConsentitoUfficiale (giudiceOArbitro : Bool) (p : ProvaSuccessione) : Bool :=
  giudiceOArbitro || provaFornita p

/-- @fonte tu_registro 130 2
Debtors and holders may not pay or deliver to heirs without that proof; they
report payment of art. 97 c. 1 d), e) credits by registered letter «entro
dieci giorni». -/
def pagamentoConsentito (p : ProvaSuccessione) : Bool := provaFornita p

def comunicazioneDebitoreTempestiva (pagamento comunicazione : Giorno) : Bool := entro pagamento 10 comunicazione

/-- @fonte tu_registro 130 3
Banks, intermediaries and issuers may not annotate or operate on securities
transferred on death without that proof. -/
def operazioneTitoliConsentita (p : ProvaSuccessione) (svincoloArt130c4 : Bool) : Bool :=
  provaFornita p || svincoloArt130c4

/-- @fonte tu_registro 130 4
Even before the declaration, with immovables in the estate, they release
assets within the sums due for cadastral, mortgage and stamp taxes when the
sole heir aged ≤ 26 asks. Returns the releasable amount. -/
def svincoloGiovaneErede (unicoErede : Bool) (eta : Nat) (immobili : Bool) (impostePerImmobili attivita : Euro) : Euro :=
  if unicoErede && eta ≤ 26 && immobili then min impostePerImmobili attivita else 0

/-- @fonte tu_registro 130 5
Statements of no obligation received must be sent to the Agenzia «entro
quindici giorni». -/
def trasmissioneDichiarazioneInesistenza (ricevimento invio : Giorno) : Bool := entro ricevimento 15 invio

/-- Opening of a safe-deposit box (art. 130 cc. 6–7). -/
structure AperturaCassetta where
  firmaRegistroConDataOra : Bool
  dichiarazioneAltriInVita : Bool
  concessionarioDeceduto : Bool
  presenzaFunzionarioONotaio : Bool
  comunicazionePreventivaUfficio : Bool

/-- @fonte tu_registro 130 6
Boxes may be opened only after the holder signs the register with date and
time and declares the other authorized persons alive; after a holder's death
only before a tax official or notary who inventories the contents, after
notice to the Agenzia. -/
def aperturaLecita (a : AperturaCassetta) : Bool :=
  if a.concessionarioDeceduto then a.presenzaFunzionarioONotaio && a.comunicazionePreventivaUfficio
  else a.firmaRegistroConDataOra && a.dichiarazioneAltriInVita

/-- @fonte tu_registro 130 7
C. 6 also covers closed cabinets, safes, bags, suitcases, envelopes and parcels
deposited with banks or others offering the service. -/
inductive Contenitore | cassetta | armadio | cassaforte | borsa | valigia | plico | pacco
  deriving DecidableEq, Repr

def soggettoAComma6 (_c : Contenitore) (chiusoEDepositato : Bool) : Bool := chiusoEDepositato

/-! ## Art. 131 — Notificazioni -/

/-- @fonte tu_registro 131 1
Notices of parte III are served as for income taxes by bailiffs, authorized
special messengers or municipal or conciliation messengers. -/
inductive Notificatore | ufficialeGiudiziario | messoSpeciale | messoComunale | messoConciliazione
  deriving DecidableEq, Repr

def notificatoreAmmesso (_n : Notificatore) (modiImposteRedditi : Bool) : Bool := modiImposteRedditi

end LeanLeggi.Codice.Registro
