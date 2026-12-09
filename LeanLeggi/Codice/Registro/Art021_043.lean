import LeanLeggi.Codice.Registro.Art001_020
/-!
# TU imposta di registro, Parte I: artt. 21–43 (locazioni, effetti della
registrazione, applicazione dell'imposta)
-/
namespace LeanLeggi.Codice.Registro
open LeanLeggi.Codice

/-! ## Art. 21 — Locazioni e affitti di immobili -/

/-- @fonte tu_registro 21 1
The tax on leases of immovables in Italy and on their assignments,
terminations and extensions «e' liquidata dalle parti contraenti e assolta
entro trenta giorni mediante versamento»; within the same thirty days the
communication of assignments, terminations and extensions is filed with the
office where the lease was registered. -/
def versamentoLocazioneTempestivo (evento versamento : Giorno) : Bool := entro evento 30 versamento

def comunicazioneLocazioneTempestiva (evento comunicazione : Giorno) : Bool := entro evento 30 comunicazione

/-- How the tax on a multi-year urban lease is paid (art. 21 c. 3). -/
inductive ModalitaLocazione | interaDurata | annuale
  deriving DecidableEq, Repr

/-- @fonte tu_registro 21 3
Multi-year leases and subleases of urban immovables: tax «sul corrispettivo
pattuito per l'intera durata del contratto ovvero annualmente sull'ammontare
del canone relativo a ciascun anno»; on early termination after paying for the
whole duration, refund of the tax for the years after the current one; tax
for years after the first (also on extensions) is paid within thirty days.
Returns the taxable base for the payment due in year `k` (0-based). -/
def baseLocazione (m : ModalitaLocazione) (canoni : List Euro) (k : Nat) : Euro :=
  match m with
  | .interaDurata => if k == 0 then canoni.foldl (· + ·) 0 else 0
  | .annuale => canoni.getD k 0

/-- Refund on early termination (c. 3, second period): the tax paid for the
years after the one in progress (`annoInCorso`, 0-based). -/
def rimborsoRisoluzioneAnticipata (m : ModalitaLocazione) (impostaPerAnno : List Euro) (annoInCorso : Nat) : Euro :=
  match m with
  | .interaDurata => (impostaPerAnno.drop (annoInCorso + 1)).foldl (· + ·) 0
  | .annuale => 0

/-- Third period: the payment for each later year is due within thirty days
(of the start of that year). -/
def scadenzaAnnualita (inizioAnnualita : Giorno) : Giorno := inizioAnnualita + 30

/-- @fonte tu_registro 21 4
Leases of rural land not made by public act or authenticated deed: the
registration duty may be met by filing «entro il mese di febbraio» a single
denuncia of the contracts in force in the previous year, signed and filed by a
party, with parties' details and tax codes, place and date, object, price and
duration. `mese` is 1..12 of the year after. -/
def denunciaFondiRusticiTempestiva (formaPubblicaOAutenticata : Bool) (meseDiPresentazione : Nat) : Bool :=
  !formaPubblicaOAutenticata && meseDiPresentazione ≤ 2

def denunciaFondiRusticiCompleta (d : Denuncia) (codiceFiscale : Bool) : Bool :=
  d.sottoscrittaDaParte && d.generalitaEDomicilio && codiceFiscale && d.luogoEData && d.oggetto
    && d.corrispettivo && d.durata

/-- @fonte tu_registro 21 5
C. 3 applies also to concessions of State-domain immovables, art. 58 c. 10
remaining unaffected. -/
def modalitaAmmesse (immobileUrbanoPluriennale concessioneDemanio : Bool) : List ModalitaLocazione :=
  if immobileUrbanoPluriennale || concessioneDemanio then [.interaDurata, .annuale] else [.interaDurata]

/-! ## Art. 22 — Effetti della registrazione -/

/-- @fonte tu_registro 22 1
Registration under art. 20 «attesta l'esistenza degli atti ed attribuisce a
essi data certa di fronte ai terzi» (art. 2704 c.c.). Returns the date
certain, if registered. -/
def dataCerta (registrazione : Option Giorno) : Option Giorno := registrazione

/-- Fate of a document kept by the Agenzia (art. 22 c. 2). -/
inductive Destinazione | conservato | archivioNotarile | distrutto
  deriving DecidableEq, Repr

/-- @fonte tu_registro 22 2
The Agenzia keeps registered acts and art. 21 forms and «trascorsi dieci
anni, li trasmette all'archivio notarile», except verbal-contract denunce and
forms, which are destroyed. -/
def destinazioneDopo (anniTrascorsi : Nat) (denunciaVerbaleOModello : Bool) : Destinazione :=
  if anniTrascorsi < 10 then .conservato
  else if denunciaVerbaleOModello then .distrutto else .archivioNotarile

/-- @fonte tu_registro 22 3
Copies are released to the parties, their successors or those in whose
interest registration was made; to others only with the authorization of the
competent judicial authority; for art. 21 cases, the content of the payment
form is certified instead. -/
def rilascioCopia (parteOAventeCausaOInteressato autorizzazioneGiudiziaria : Bool) : Bool :=
  parteOAventeCausaOInteressato || autorizzazioneGiudiziaria

def attestazioneInLuogoDiCopia (casoArt21 : Bool) : Bool := casoArt21

/-! ## Art. 23 — Eventi successivi alla registrazione -/

/-- @fonte tu_registro 23 1
Fulfilment of a suspensive condition, performance before fulfilment, and
events giving rise to further tax «devono essere denunciati entro trenta
giorni, previa autoliquidazione e pagamento» to the office that registered
the act. -/
def termineDenunciaEvento (nascitaOSopravvivenza : Bool) : Nat :=
  if nascitaOSopravvivenza then 60 else 30

def denunciaEventoTempestiva (evento denuncia : Giorno) (nascitaOSopravvivenza pagato : Bool) : Bool :=
  pagato && entro evento (termineDenunciaEvento nascitaOSopravvivenza) denuncia

/-- @fonte tu_registro 23 2
The period «e' elevato a sessanta giorni se l'evento dedotto in condizione e'
connesso alla nascita o alla sopravvivenza di una persona». -/
theorem termineNascita : termineDenunciaEvento true = 60 := rfl

/-! ## Art. 24 — Interpretazione degli atti -/

/-- @fonte tu_registro 24 1
Tax is applied «secondo la intrinseca natura e gli effetti giuridici
dell'atto … anche se non vi corrisponda il titolo o la forma apparente»,
from the act's own elements, disregarding extratextual elements and linked
acts. The qualification used is the substantive one. -/
def qualificazione {N : Type} (_titoloApparente : N) (naturaIntrinseca : N) : N := naturaIntrinseca

/-! ## Art. 25 — Atti con più disposizioni -/

/-- @fonte tu_registro 25 1
Independent dispositions: «ciascuna di esse e' soggetta a imposta come se
fosse un atto distinto». -/
def impostaDisposizioniAutonome (imposte : List Euro) : Euro := imposte.foldl (· + ·) 0

/-- @fonte tu_registro 25 2
Dispositions deriving necessarily from each other: only the one giving «la
imposizione piu' onerosa» is taxed. -/
def impostaDisposizioniConnesse (imposte : List Euro) : Euro := imposte.foldl max 0

/-- A disposition for art. 25 c. 3. -/
inductive TipoDisposizione | accolloConnesso | quietanzaStessoAtto | altra
  deriving DecidableEq, Repr

/-- @fonte tu_registro 25 3
Not taxed: assumptions of debts linked and contemporaneous to other
dispositions, and receipts in the same act as the dispositions they
concern. -/
def disposizioneTassata : TipoDisposizione → Bool
  | .altra => true
  | _ => false

theorem impostaAtto25 : impostaDisposizioniAutonome [100, 200] = 300 ∧
    impostaDisposizioniConnesse [100, 200] = 200 := by decide

/-! ## Art. 26 — Enunciazione di atti non registrati -/

/-- @fonte tu_registro 26 1
Unregistered dispositions enunciated in an act and made «fra le stesse parti
intervenute nell'atto che contiene la enunciazione» are taxed too. -/
def enunciazioneTassata (nonRegistrato stesseParti : Bool) : Bool := nonRegistrato && stesseParti

/-- @fonte tu_registro 26 2
Enunciation of verbal contracts not subject to fixed-term registration is not
taxed «quando gli effetti delle disposizioni enunciate sono gia' cessati o
cessano in virtu' dell'atto». -/
def enunciazioneVerbaleTassata (nonRegistrato stesseParti verbaleNonTermineFisso effettiCessati : Bool) : Bool :=
  enunciazioneTassata nonRegistrato stesseParti && !(verbaleNonTermineFisso && effettiCessati)

/-- @fonte tu_registro 26 3
If enunciated in a judicial act of art. 41, an act not subject to fixed-term
registration is taxed only «sulla parte dell'atto enunciato non ancora
eseguita». Returns the taxable base. -/
def baseEnunciatoInAttoGiudiziario (valoreAtto parteEseguita : Euro) : Euro :=
  max 0 (valoreAtto - parteEseguita)

/-! ## Art. 27 — Beni con aliquote diverse -/

/-- @fonte tu_registro 27 1
A disposition on several goods with different rates: the highest rate applies
«salvo che per i singoli beni o diritti siano stati pattuiti corrispettivi
distinti». Each good: (price, rate). -/
def impostaBeniDiversi (beni : List (Euro × Aliquota)) (corrispettiviDistinti : Bool) : Euro :=
  if corrispettiviDistinti then (beni.map fun (b, a) => applica b a).foldl (· + ·) 0
  else
    let tot := (beni.map (·.1)).foldl (· + ·) 0
    let maxA := beni.foldl (fun (m : Aliquota) (_, a) =>
      if a.1 * m.2 > m.1 * a.2 then a else m) (0, 1)
    applica tot maxA

/-- @fonte tu_registro 27 2
C. 1 does not apply to credits, nor to movables and annuities in an undivided
estate or co-ownership, which on assignment of the estate or quotas take
«le aliquote stabilite per ciascuno di essi». -/
def impostaCessioneEreditaIndivisa (beni : List (Euro × Aliquota)) : Euro :=
  impostaBeniDiversi beni true

/-- @fonte tu_registro 27 3
«Le pertinenze sono in ogni caso soggette alla disciplina prevista per il bene
al cui servizio od ornamento sono destinate.» -/
def aliquotaPertinenza (aliquotaBenePrincipale _aliquotaPropria : Aliquota) : Aliquota := aliquotaBenePrincipale

/-- An asset of a business, for art. 27 c. 4. -/
structure BeneAziendale where
  valore : Euro
  aliquota : Aliquota
  /-- price share allocated to it in the deed or annexes -/
  quotaCorrispettivo : Euro

/-- @fonte tu_registro 27 4
Transfer of a business: each class of assets takes its own rate on the share
of price allocated in the deed (credits: the rate for assignment of credits);
liabilities are allocated to the assets «in proporzione del loro rispettivo
valore»; without allocation, c. 1 applies. -/
def impostaCessioneAzienda (beni : List BeneAziendale) (passivita : Euro) (ripartizioneNellAtto : Bool) : Euro :=
  let totValore := (beni.map (·.valore)).foldl (· + ·) 0
  if ripartizioneNellAtto then
    (beni.map fun b =>
      let quotaPass := if totValore == 0 then 0 else passivita * b.valore / totValore
      applica (b.quotaCorrispettivo + quotaPass) b.aliquota).foldl (· + ·) 0
  else impostaBeniDiversi (beni.map fun b => (b.quotaCorrispettivo, b.aliquota)) false

/-! ## Art. 28 — Accessioni e pertinenze -/

/-- @fonte tu_registro 28 1
In transfers of immovables, accessions, hanging fruit and appurtenances «si
presumono trasferiti all'acquirente», unless expressly excluded or it is
proved by an act with date certain through registration that they belong to,
or were sold to the buyer by, a third party. -/
def accessioniTrasferite (esclusiEspressamente provaConDataCerta : Bool) : Bool :=
  presunzione (!esclusiEspressamente) provaConDataCerta

/-- @fonte tu_registro 28 2
If within three years the appurtenances turn out owned by the buyer of the
immovable, tax at the immovable's rate applies, less any tax paid on their
separate transfer between the same parties. -/
def impostaPertinenzeRecuperate (anniDalTrasferimento : Nat) (valorePertinenze : Euro)
    (aliquotaImmobile : Aliquota) (impostaGiaPagata : Euro) : Euro :=
  if anniDalTrasferimento ≤ 3 then max 0 (applica valorePertinenze aliquotaImmobile - impostaGiaPagata) else 0

/-! ## Art. 29 — Atti in parte onerosi e in parte gratuiti -/

/-- @fonte tu_registro 29 1
Registration tax on the onerous part, «salva l'applicazione dell'imposta sulle
donazioni per la parte a titolo gratuito». Returns (registro base, donazioni base). -/
def ripartizioneOnerosoGratuito (parteOnerosa parteGratuita : Euro) : Euro × Euro :=
  (parteOnerosa, parteGratuita)

/-! ## Art. 30 — Presunzione di liberalità -/

/-- Facts for art. 30. -/
structure FattiLiberalita where
  /-- immovable transfer or transfer of company shareholdings -/
  trasferimentoImmobileOQuote : Bool
  /-- exchange of immovables: presumption only above the lower of the values -/
  permutaImmobili : Bool := false
  valore : Euro
  prezzo : Euro
  /-- lower of the values exchanged (for permute) -/
  minoreValorePermutato : Euro := 0
  /-- spouses, or relatives in direct line (or treated as such for succession tax) -/
  coniugiOLineaRetta : Bool
  /-- total registration and other taxes due for the transfer -/
  impostePerTrasferimento : Euro
  /-- taxes applicable to a free transfer, net of deductions -/
  impostePerGratuito : Euro
  /-- division settlement or public auction sale (c. 3) -/
  conguaglioDivisioneOAsta : Bool := false

/-- 180,759.91 euro, in cents. -/
def sogliaLiberalita : Euro := 18075991

/-- @fonte tu_registro 30 1
Transfers between spouses or direct-line relatives «si presumono donazioni»
when the value (or value-price difference) exceeds 180,759.91 euro and the
taxes due are lower than those on a free transfer; exchanges of immovables
are excluded up to the lower value exchanged. The 180,759.91 euro threshold
is worded for shareholdings («il valore della partecipazione»); it is applied
here to immovable transfers too, as one reading of the sentence.
@parziale the scope of the threshold over immovable transfers is ambiguous -/
def presuntaDonazione (f : FattiLiberalita) : Bool :=
  let rilevante := if f.permutaImmobili then f.valore - f.minoreValorePermutato else f.valore
  f.trasferimentoImmobileOQuote && f.coniugiOLineaRetta && !f.conguaglioDivisioneOAsta
    && (decide (rilevante > sogliaLiberalita) || decide (f.valore - f.prezzo > sogliaLiberalita))
    && decide (f.impostePerTrasferimento < f.impostePerGratuito)

/-- @fonte tu_registro 30 2
Parties must declare whether they are spouses or direct-line relatives;
failing that, the transfer «si considera a titolo gratuito» unless absence of
the relation is proved at registration; it can be proved within one year of
the act, giving a refund of the higher tax. Returns (treated as free, refund
available). When the declaration is made, c. 2 does not deem the transfer
free: the c. 1 test (`presuntaDonazione`) decides, so the result is
`(false, false)` whatever the declared relation. -/
def mancataDichiarazioneRapporto (dichiarato inesistenzaProvataAllaRegistrazione : Bool)
    (giorniDallAttoAllaProva : Option Nat) : Bool × Bool :=
  if dichiarato then (false, false)
  else if inesistenzaProvataAllaRegistrazione then (false, false)
  else match giorniDallAttoAllaProva with
    | some g => (true, decide (g ≤ 365))
    | none => (true, false)

/-- @fonte tu_registro 30 3
«La presunzione non opera per i conguagli pattuiti in sede di divisione e
nelle vendite ai pubblici incanti.» (field `conguaglioDivisioneOAsta`). -/
theorem presunzioneEsclusaConguagli (f : FattiLiberalita) (h : f.conguaglioDivisioneOAsta = true) :
    presuntaDonazione f = false := by
  simp [presuntaDonazione, h]

/-- @fonte tu_registro 30 4
The presumption also covers judicial findings of acquisition by usucapione of
immovables or real rights of enjoyment by a spouse or direct-line relative
from the previous owner, if the c. 1 condition holds. -/
def presuntaDonazioneUsucapione (f : FattiLiberalita) (usucapioneDaConiugeOParente : Bool) : Bool :=
  usucapioneDaConiugeOParente && presuntaDonazione { f with trasferimentoImmobileOQuote := true }

/-! ## Art. 31 — Condizione sospensiva, approvazione, omologazione -/

/-- Kind of condition (art. 31). -/
inductive Condizione
  | sospensiva
  /-- sale with retention of title -/
  | riservaProprieta
  /-- depends on the mere will of the buyer or creditor -/
  | meraVolontaAcquirente
  /-- depends on the mere will of the seller or obligor -/
  | meraVolontaVenditore
  | nessuna
  deriving DecidableEq, Repr

/-- @fonte tu_registro 31 3
Not suspensive: sales with retention of title, and conditions making effects
depend on the mere will of the buyer or creditor. -/
def trattataComeSospensiva : Condizione → Bool
  | .sospensiva | .meraVolontaVenditore => true
  | _ => false

/-- @fonte tu_registro 31 1
«Gli atti sottoposti a condizione sospensiva sono registrati con il pagamento
dell'imposta in misura fissa.» -/
def impostaAllaRegistrazione (c : Condizione) (fissa impostaPiena : Euro) : Euro :=
  if trattataComeSospensiva c then fissa else impostaPiena

/-- @fonte tu_registro 31 2
On fulfilment, or if the act takes effect earlier, «si riscuote la differenza
tra l'imposta, dovuta secondo le norme vigenti al momento della formazione
dell'atto, e quella pagata in sede di registrazione». -/
def differenzaAllAvveramento (impostaAllaFormazione pagata : Euro) : Euro :=
  max 0 (impostaAllaFormazione - pagata)

/-- @fonte tu_registro 31 4
Conditions depending on the mere will of the seller or obligor: «soggetti
all'imposta in misura fissa». -/
theorem volontaVenditoreFissa (f p : Euro) : impostaAllaRegistrazione .meraVolontaVenditore f p = f := rfl

/-- @fonte tu_registro 31 5
Art. 18 acts: tariff tax when approval or executability occurs; if presented
before the art. 18 term, only fixed tax, then the principal tax under the
rules in force at approval, less the fixed tax paid. Returns (paid at
registration, paid at approval). -/
def impostaAttiArt18 (presentatoPrimaDelTermine : Bool) (fissa impostaAllApprovazione : Euro) : Euro × Euro :=
  if presentatoPrimaDelTermine then (fissa, max 0 (impostaAllApprovazione - fissa))
  else (impostaAllApprovazione, 0)

/-! ## Art. 32 — Risoluzione del contratto -/

/-- @fonte tu_registro 32 1
Termination is subject to fixed tax if it depends on an express clause or
condition in the contract or agreed by public act or authenticated deed by
the second non-holiday day after the contract; any price for termination is
taxed at the proportional rate of tariff parte I art. 6 or 10. -/
def impostaRisoluzioneEspressa (fissa : Euro) (corrispettivo : Euro) (aliquotaArt6o10 : Aliquota) : Euro :=
  fissa + applica corrispettivo aliquotaArt6o10

def risoluzioneEspressa (clausolaNelContratto : Bool) (pattoSuccessivo : Option Nat) : Bool :=
  -- pattoSuccessivo = non-holiday days after the contract when the express
  -- clause was agreed by public act or authenticated deed
  clausolaNelContratto || (match pattoSuccessivo with | some g => g ≤ 2 | none => false)

/-- @fonte tu_registro 32 2
Otherwise tax is due on the performances arising from termination, the price
of termination counted as an increase of them. Returns the base. -/
def baseRisoluzioneAltra (prestazioni corrispettivo : Euro) : Euro := prestazioni + corrispettivo

/-! ## Art. 33 — Transazione -/

/-- @fonte tu_registro 33 1
Settlements not transferring property or real rights: tax on the payment
obligations arising, excluding restitution obligations and those
extinguished; if none, fixed tax. -/
def impostaTransazione (obblighiPagamento : Euro) (aliquotaObbligazioni : Aliquota) (fissa : Euro) : Euro :=
  if obblighiPagamento == 0 then fissa else applica obblighiPagamento aliquotaObbligazioni

/-! ## Art. 34 — Ratifica, convalida, conferma -/

/-- @fonte tu_registro 34 1
Ratification, validation and confirmation: fixed tax, save art. 26. -/
def impostaRatificaBase (fissa : Euro) : Euro := fissa

/-- Who bears the price of a ratification. -/
inductive CaricoCorrispettivo | nessuno | acquirente | alienante
  deriving DecidableEq, Repr

/-- @fonte tu_registro 34 2
Price borne by the buyer: the rate of the ratified act; if not paid at once,
the tax for the obligation, if higher. -/
def impostaRatificaAcquirente (corrispettivo : Euro) (aliquotaAtto aliquotaObbligazione : Aliquota)
    (pagatoContestualmente : Bool) : Euro :=
  let a := applica corrispettivo aliquotaAtto
  if pagatoContestualmente then a else max a (applica corrispettivo aliquotaObbligazione)

/-- @fonte tu_registro 34 3
Price borne by the transferor: the tax for assuming the obligation, or for a
receipt, according to whether the sum is promised or paid. -/
def impostaRatificaAlienante (corrispettivo : Euro) (promesso : Bool)
    (aliquotaObbligazione aliquotaQuietanza : Aliquota) : Euro :=
  applica corrispettivo (if promesso then aliquotaObbligazione else aliquotaQuietanza)

/-- @fonte tu_registro 34 4
The c. 3 criterion applies also to a price borne by either party for
ratifying acts that do not transfer ownership. -/
def impostaRatifica (carico : CaricoCorrispettivo) (traslativo : Bool) (fissa corrispettivo : Euro)
    (aliquotaAtto aliquotaObbligazione aliquotaQuietanza : Aliquota) (pagatoContestualmente : Bool) : Euro :=
  match carico with
  | .nessuno => fissa
  | .acquirente =>
      if traslativo then impostaRatificaAcquirente corrispettivo aliquotaAtto aliquotaObbligazione pagatoContestualmente
      else impostaRatificaAlienante corrispettivo (!pagatoContestualmente) aliquotaObbligazione aliquotaQuietanza
  | .alienante => impostaRatificaAlienante corrispettivo (!pagatoContestualmente) aliquotaObbligazione aliquotaQuietanza

/-! ## Art. 35 — Cessione del contratto -/

/-- @fonte tu_registro 35 1
Assignment of a contract: «l'aliquota propria del contratto ceduto», except
the assignment of tariff parte I art. 5. -/
def aliquotaCessioneContratto (aliquotaContratto : Aliquota) (cessioneArt5Tariffa : Bool)
    (aliquotaArt5 : Aliquota) : Aliquota :=
  if cessioneArt5Tariffa then aliquotaArt5 else aliquotaContratto

/-- @fonte tu_registro 35 2
Assignment for a price of a gratuitous contract: the rate of the
corresponding onerous contract. -/
def aliquotaCessioneGratuitoOnerosa (aliquotaOnerosoCorrispondente : Aliquota) : Aliquota :=
  aliquotaOnerosoCorrispondente

/-! ## Art. 36 — Dichiarazione di nomina -/

/-- Facts on a dichiarazione di nomina. -/
structure Nomina where
  nelloStessoAtto : Bool
  facoltaDaLeggeORiserva : Bool
  /-- days from the act to the declaration -/
  giorni : Nat
  /-- by public act, or authenticated deed, or deed filed for registration within the term -/
  formaIdonea : Bool
  conformeAllaRiserva : Bool
  aFavoreAltroPartecipanteGara : Bool

/-- @fonte tu_registro 36 1
Fixed tax if the power comes from law or express reserve and is exercised
«entro tre giorni dalla data dell'atto» in qualifying form; no tax if made in
the same act; otherwise (or non-conforming, or in favour of another bidder)
the tax of the underlying act. -/
def impostaNomina (n : Nomina) (fissa impostaAtto : Euro) : Euro :=
  if !n.conformeAllaRiserva || n.aFavoreAltroPartecipanteGara then impostaAtto
  else if n.nelloStessoAtto then 0
  else if n.facoltaDaLeggeORiserva && n.giorni ≤ 3 && n.formaIdonea then fissa
  else impostaAtto

/-! ## Art. 37 — Mandato irrevocabile e surrogazione -/

/-- @fonte tu_registro 37 1
An irrevocable mandate exempting from accounting takes «l'imposta stabilita
per l'atto per il quale e' stato conferito». -/
def impostaMandato (irrevocabileSenzaRendiconto : Bool) (impostaAtto impostaMandatoOrdinaria : Euro) : Euro :=
  if irrevocabileSenzaRendiconto then impostaAtto else impostaMandatoOrdinaria

/-- @fonte tu_registro 37 2
Subrogation (artt. 1201, 1203 c.c.): the tax for assignment of the
subrogated creditor's right. -/
def impostaSurrogazione (impostaCessioneCredito : Euro) : Euro := impostaCessioneCredito

/-! ## Art. 38 — Divisioni -/

/-- @fonte tu_registro 38 1
A division assigning one co-owner more than their share of the common mass is
a sale «limitatamente alla parte eccedente». In hereditary co-ownership the
mass is the net estate at the date of division, including gifts subject to
collation (which bear no registration tax); in other co-ownerships, the goods
from a previous act taxed as a transfer. Returns the part treated as sale. -/
def parteEccedente (assegnato quotaDiDiritto : Euro) : Euro := max 0 (assegnato - quotaDiDiritto)

def massaComune (ereditaria : Bool) (asseNetto donazioniCollazione beniDaAttoPrecedente : Euro) : Euro :=
  if ereditaria then asseNetto + donazioniCollazione else beniDaAttoPrecedente

/-- @fonte tu_registro 38 2
Settlements «superiori al 5 per cento del valore della quota di diritto» are
taxed at the movables rate up to the value of movables and credits in the
share and at the immovables rate for the excess. -/
def impostaConguaglio (conguaglio quotaDiDiritto mobiliECrediti : Euro)
    (aliquotaMobili aliquotaImmobili : Aliquota) : Euro :=
  if conguaglio * 100 > quotaDiDiritto * 5 then
    let m := min conguaglio mobiliECrediti
    applica m aliquotaMobili + applica (conguaglio - m) aliquotaImmobili
  else 0

/-- @fonte tu_registro 38 3
If the value assessed by the office (TU adempimenti art. 299) of the goods
assigned exceeds the declared one, «la differenza si considera conguaglio». -/
def conguaglioDaAccertamento (accertato dichiarato : Euro) : Euro := max 0 (accertato - dichiarato)

/-- @fonte tu_registro 38 4
Co-ownerships between the same persons from several titles are one if the
last acquisition of quotas derives from succession on death. -/
def unicaComunione (stessiSoggetti ultimoAcquistoPerSuccessione : Bool) : Bool :=
  stessiSoggetti && ultimoAcquistoPerSuccessione

theorem conguaglioSotto5 : impostaConguaglio 4 100 0 (1, 100) (9, 100) = 0 := by decide

/-! ## Art. 39 — Contratti a prezzo indeterminato -/

/-- @fonte tu_registro 39 1
Price fixed later: tax on «valore dichiarato dalla parte che richiede la
registrazione», with adjustment or refund after final determination
(reported under art. 23). Returns (supplement, refund). -/
def conguaglioPrezzo (impostaDichiarata impostaDefinitiva : Euro) : Euro × Euro :=
  (max 0 (impostaDefinitiva - impostaDichiarata), max 0 (impostaDichiarata - impostaDefinitiva))

/-- @fonte tu_registro 39 2
Rent updates under L. 392/1978 and L. 431/1998 have no effect on the year in
which they occur; if tax was paid for the whole duration they matter only for
the base on extension. -/
def aggiornamentoRileva (annualitaInCuiSiVerifica impostaInteraDurata proroga : Bool) : Bool :=
  !annualitaInCuiSiVerifica && (!impostaInteraDurata || proroga)

/-- @fonte tu_registro 39 3
If the price may vary between a minimum and a maximum, the declared value
«non puo' essere inferiore al minimo». -/
def valoreDichiarabile (dichiarato minimo : Euro) : Euro := max dichiarato minimo

/-! ## Art. 40 — Contratti a tempo indeterminato -/

/-- @fonte tu_registro 40 1
Indefinite contracts: tax on the duration declared by the applicant; if the
relation has not ended at that date, a new denuncia (art. 23) taxes the longer
duration. Returns the extra duration to be taxed. -/
def durataIntegrativa (durataDichiarata durataEffettiva : Nat) : Nat := durataEffettiva - durataDichiarata

/-- @fonte tu_registro 40 2
If the duration depends on a person's life, art. 50 applies. -/
def durataSuVita (dipendeDaVita : Bool) : Bool := dipendeDaVita

/-- @fonte tu_registro 40 3
Tacit-renewal contracts: tax on the agreed duration, the further period being
reported (art. 23) and taxed under the rules in force when it became binding. -/
def periodoTassatoProrogaTacita (durataPattuita ulteriorePeriodo : Nat) : Nat × Nat :=
  (durataPattuita, ulteriorePeriodo)

/-- @fonte tu_registro 40 4
Contracts with a right of withdrawal after a set period: tax on that period,
«salvo integrazione per la ulteriore durata». -/
def durataTassataRecesso (periodoMinimo durataEffettiva : Nat) : Nat × Nat :=
  (periodoMinimo, durataEffettiva - periodoMinimo)

/-! ## Art. 41 — Atti dell'autorità giudiziaria -/

/-- @fonte tu_registro 41 1
Civil judgments defining the case even partly, enforceable injunctions,
decrees declaring awards enforceable, and recognitions of foreign judgments
are taxed even if appealed or appealable, with adjustment or refund on a
final judgment (to which judicial conciliation and out-of-court settlement
with the State are equated). Returns (tax now, later adjustment ±). -/
def impostaAttoGiudiziario (impostaSuAtto impostaSuGiudicato : Option Euro) : Euro × Euro :=
  match impostaSuAtto, impostaSuGiudicato with
  | some a, some g => (a, g - a)
  | some a, none => (a, 0)
  | none, _ => (0, 0)

/-- @fonte tu_registro 41 2
The refund is claimed under art. 70 from the office that registered. -/
def termineRimborsoArt41 : Nat := 3   -- years, art. 70 c. 1 (see `decadenzaRimborso`)

/-! ## Art. 42 — Nullità e annullabilità -/

/-- @fonte tu_registro 42 1
Nullity or voidability «non dispensa dall'obbligo di chiedere la
registrazione e di pagare la relativa imposta». -/
def obbligoMalgradoNullita (_nullo : Bool) : Bool := true

/-- @fonte tu_registro 42 2
The tax beyond the fixed amount is refunded when the act is declared void or
annulled, for a cause not attributable to the parties, by final judgment and
cannot be ratified, validated or confirmed. -/
def rimborsoNullita (pagata fissa : Euro) (giudicato nonImputabile nonSanabile : Bool) : Euro :=
  if giudicato && nonImputabile && nonSanabile then max 0 (pagata - fissa) else 0

/-! ## Art. 43 — Atti in caso d'uso -/

/-- @fonte tu_registro 43 1
Case-of-use acts: tax under «le disposizioni vigenti al momento della
richiesta di registrazione». `regole` gives the rules by day. -/
def regoleApplicabili {R : Type} (regole : Giorno → R) (richiesta : Giorno) : R := regole richiesta

end LeanLeggi.Codice.Registro
